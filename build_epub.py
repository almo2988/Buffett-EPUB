#!/usr/bin/env python3
"""Build Warren Buffett's shareholder letters as an EPUB for Kindle: "Buffett Essentials" or "Buffett Complete".

"Buffett Essentials: Selected Letters" (the default) downloads the Owner's Manual (the current edition, plus the January 1999 and
original June 1996 editions, which still have the "Purchase-Accounting
Adjustments" section and passages later cut) and the 1987, 1989, 2006, 2008
and 2014 shareholder letters from berkshirehathaway.com, turns them into
clean chapters and packages them as EPUB 3 (with an NCX for older readers),
with fixed page numbers: pages of about 1,280 characters, as in a printed book.

    pip install -r requirements.txt
    python3 build_epub.py [--edition essentials|complete] [--cache DIR] [--out PATH]

--edition complete builds "Buffett Complete: Shareholder Letters" instead:
every shareholder letter on the site (1977 onwards), with the three editions
of the Owner's Manual as an appendix.

The site serves its HTML pages Brotli-compressed, hence `brotli`. The text is
set in Charis (fonts/), cut down with `fonttools` to the characters the book uses.
Downloads are cached in --cache (default ~/.cache/buffett-epub), never in
the repository. After packaging, every chapter is compared word by word with
its source and anything missing is reported.
"""
import argparse
import difflib
import functools
import hashlib
import html
import inspect
import io
import math
import os
import re
import sys
import time
import uuid
import zipfile
from collections import Counter
from datetime import datetime, timezone

import pdfplumber
import pypdfium2 as pdfium
import pypdfium2.raw as pdfium_c
import requests
from fontTools import subset
from fontTools.ttLib import TTFont
from PIL import Image, ImageDraw, ImageFont

TITLE = 'Buffett Essentials: Selected Letters'
AUTHOR = 'Warren E. Buffett'
SITE = 'https://www.berkshirehathaway.com/'
CHAPTERS = [  # (slug, chapter title, source URL)
    ('ownman', "The Berkshire Hathaway Owner\u2019s Manual", SITE + 'ownman.pdf'),
    # The current manual no longer has the Introduction and the "Purchase-
    # Accounting Adjustments" section of the earlier editions, and the original
    # has passages found in neither later one, so both earlier editions follow.
    ('owners1999', "The Owner\u2019s Manual: January 1999 Edition", SITE + 'owners.html'),
    ('owners1996', "The Owner\u2019s Manual: Original June 1996 Edition", SITE + '1996ar/manual.html'),
    ('1987', '1987 Shareholder Letter', SITE + 'letters/1987.html'),
    ('1989', '1989 Shareholder Letter', SITE + 'letters/1989.html'),
    ('2006', '2006 Shareholder Letter', SITE + 'letters/2006ltr.pdf'),
    ('2008', '2008 Shareholder Letter', SITE + 'letters/2008ltr.pdf'),
    ('2014', '2014 Shareholder Letter', SITE + 'letters/2014ltr.pdf'),
]
COVER = ('BUFFETT', 'ESSENTIALS', 'Selected Letters', 'Owner\u2019s Manual \u00b7 1987 \u00b7 1989 \u00b7 2006 \u00b7 2008 \u00b7 2014')
OUT_NAME = 'Buffett_Essentials.epub'

# The complete edition: every letter in berkshirehathaway.com/letters/letters.html.
# Through 1997 the letters are HTML pages; from 1998 on they are PDFs (1998-2001
# also exist as HTML, but those pages have lost the headings and tables).
FIRST_LETTER, LAST_LETTER = 1977, 2025
LETTER_PDFS = {1998: 'letters/1998pdf.pdf', 1999: 'letters/final1999pdf.pdf', 2000: 'letters/2000pdf.pdf',
               2001: 'letters/2001pdf.pdf', 2002: 'letters/2002pdf.pdf'}
LETTER_TITLES = {2025: '2025 Shareholder Letter (Greg Abel)'}


def letter_chapter(year):
    url = LETTER_PDFS.get(year) or (f'letters/{year}.html' if year < 1998 else f'letters/{year}ltr.pdf')
    return str(year), LETTER_TITLES.get(year, f'{year} Shareholder Letter'), SITE + url


EDITIONS = {
    'essentials': {'title': TITLE, 'chapters': CHAPTERS, 'cover': COVER, 'out': OUT_NAME, 'sections': False},
    'complete': {'title': f'Buffett Complete: Shareholder Letters {FIRST_LETTER}\u2013{LAST_LETTER}',
                 'chapters': [letter_chapter(y) for y in range(FIRST_LETTER, LAST_LETTER + 1)] + CHAPTERS[:3],
                 'cover': ('BUFFETT', 'COMPLETE', 'Shareholder Letters', f'{FIRST_LETTER} \u2013 {LAST_LETTER}'),
                 'out': 'Buffett_Complete.epub', 'sections': True},
}
# With some fifty chapters, the reader's table of contents lists every section
# heading under its letter, and the book opens with a one-page list of the
# letters by decade instead of that long table.
TOC_SECTIONS = False
# A short editor's note at the top of a chapter, set apart from the source text.
EDNOTES = {'owners1999': 'This January 1999 edition of the Owner\u2019s Manual is reproduced from '
                         'berkshirehathaway.com/owners.html. It includes the Introduction and the section '
                         '\u201cPurchase-Accounting Adjustments,\u201d which the current edition '
                         '(first chapter) no longer contains.',
           'owners1996': 'This is the original June 1996 edition of the Owner\u2019s Manual, as reproduced in '
                         'Berkshire\u2019s 1996 Annual Report (berkshirehathaway.com/1996ar/manual.html). A few of '
                         'its passages appear in neither later edition, among them the opening paragraph of '
                         '\u201cOwner-Related Business Principles\u201d and a paragraph on look-through earnings '
                         'in \u201cPurchase-Accounting Adjustments.\u201d'}
EDNOTES['2025'] = ('The 2025 letter is the first written by Gregory E. Abel, who succeeded Warren E. Buffett as '
                   'Chief Executive Officer of Berkshire Hathaway.')
# Headings that also get their own (nested) entry in the table of contents;
# in ESSAYS they open an essay, which starts on a new page.
SUBTOC = {'owners1999': [r'^PURCHASE-ACCOUNTING ADJUSTMENTS$'],
          'owners1996': [r'^PURCHASE-ACCOUNTING ADJUSTMENTS$'],
          '2014': [r'Past, Present and Future', r'Vice Chairman']}
ESSAYS = {'2014'}
# A letter that a page of its own precedes (2023: the tribute to Charlie Munger):
# the letter's letterhead becomes a heading on a new page, in the contents under this name.
LETTER_STARTS = {'2023': 'Letter to the Shareholders'}
# Descriptions (alt text) of the pictures in the PDFs, by (slug, n-th picture of the chapter).
PHOTOS = {('2010', 1): 'Facsimile of a typewritten letter from Ernest Buffett to \u201cFred & Catherine\u201d about the '
                       '$1,000 cash reserve he set aside for them, signed \u201cDad\u201d',
          ('2013', 1): 'Photograph: Warren Buffett, seated, with Berkshire\u2019s home-office staff at their Christmas lunch',
          ('2014', 1): 'Photograph: Warren Buffett, in a red jacket, with Berkshire\u2019s home-office staff',
          ('2015', 1): 'Photograph: Warren Buffett, in a red jacket, with the 25 members of Berkshire\u2019s home-office '
                       'staff at last year\u2019s Christmas lunch',
          ('2015', 2): 'Photograph: this year\u2019s Christmas lunch, with the same 25 people in the same positions'}
MAX_TABLE_CHARS = 50   # wider tables (in characters) become images
MAX_IMAGE_ROWS = 25    # ...unless they are this tall; then an image would be unreadable
CONDENSE = 0.85        # table images are narrowed to this share of their width (larger type on screen)
# Page numbers: the book is laid out on the pages of an imaginary printed
# edition, each holding about PAGE_CHARS characters of running text. What is
# not running text (headings, table rows, pictures) takes the room of lines of
# LINE_CHARS characters. Every chapter, and every essay in one, starts a page.
PAGE_CHARS = 1280
LINE_CHARS = 64

FONT_DIRS = ['/usr/share/fonts', '/usr/local/share/fonts', '/Library/Fonts',
             '/System/Library/Fonts', 'C:/Windows/Fonts', os.path.expanduser('~/.fonts')]
# The text face embedded in the book: Charis 7.000, by SIL, under the SIL Open
# Font License (fonts/OFL.txt). Each style is cut down to the characters the
# book uses when the book is built; the OFL allows a subset embedded in a document
# to keep its name.
TEXT_FONT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fonts')
TEXT_FONTS = ['Charis-Regular.ttf', 'Charis-Bold.ttf', 'Charis-Italic.ttf', 'Charis-BoldItalic.ttf']
TEXT_FONT_FEATURES = ['kern', 'liga', 'mark', 'mkmk', 'ccmp']   # not the oldstyle figures and the like
READER_CHARS = ' \u00a0-\u2010'   # what an e-reader may add: spaces and the hyphen of a word it breaks


# --------------------------------------------------------------------------
# Download
# --------------------------------------------------------------------------

def download(url, dest):
    if os.path.exists(dest) and os.path.getsize(dest) > 0:
        return dest
    try:
        # The site's firewall rejects the default "python-requests" agent string,
        # so identify the script honestly instead.
        r = requests.get(url, timeout=60, headers={'User-Agent': 'buffett-epub-builder/1.0 (personal ebook build)'})
        r.raise_for_status()
    except requests.RequestException as e:
        sys.exit(f'ERROR: could not download {url}: {e}\nStopping (no workarounds attempted).')
    data = r.content
    if url.endswith('.pdf') and not data.startswith(b'%PDF'):
        sys.exit(f'ERROR: {url} did not return a PDF (got {r.headers.get("content-type")}). Stopping.')
    if url.endswith('.html') and b'<body' not in data[:5000].lower():
        sys.exit(f'ERROR: {url} returned unreadable HTML (content-encoding '
                 f'{r.headers.get("content-encoding")!r}; is the brotli package installed?). Stopping.')
    with open(dest, 'wb') as f:
        f.write(data)
    time.sleep(0.5)   # the complete edition fetches some fifty files; do not hammer the site
    return dest


# The pages are Windows-1252: curly quotes, dashes and ellipses are the bytes
# 0x80-0x9f, which Latin-1 would turn into invisible control characters. Two
# characters were typed in code page 437 instead: 0x9b, a cent sign ("assets
# for 80\u00a2"), and 0xab after a digit, a half ("7%-8\u00bd%").
C1 = {c: bytes([c]).decode('cp1252') for c in range(0x80, 0xa0) if c not in (0x81, 0x8d, 0x8f, 0x90, 0x9d)}
C1[0x9b] = '\u00a2'


def decode(raw):
    """The text of an HTML page, one character per byte (the typewriter-style
    pages depend on column positions)."""
    return re.sub(r'(?<=\d)\u00ab', '\u00bd', raw.decode('latin-1').translate(C1))


# --------------------------------------------------------------------------
# Inline text: a list of (text, style) tokens. Style flags: b=bold, i=italic,
# S=superscript, s=subscript, m=small. 'R:<note id>:<n>[:S]' marks a (raised) note reference
# and 'br' a forced line break.
# --------------------------------------------------------------------------

def esc(s):
    return html.escape(s, quote=True)


def restyle(tokens, drop):
    """The tokens without the style flags in drop (line breaks and note
    references, whose styles are not flags, are left as they are)."""
    return [(t, st if st == 'br' or st.startswith('R:') else ''.join(c for c in st if c not in drop))
            for t, st in tokens]


def merge(tokens):
    out = []
    for t, st in tokens:
        if out and out[-1][1] == st and not st.startswith('R:') and st != 'br':
            out[-1] = (out[-1][0] + t, st)
        elif t:
            out.append((t, st))
    return out


def plain(tokens):
    return ''.join(t for t, _ in tokens)


def strip_tokens(tokens):
    tokens = merge(tokens)
    while tokens and not tokens[0][0].strip():
        tokens.pop(0)
    while tokens and not tokens[-1][0].strip():
        tokens.pop()
    if tokens:
        tokens[0] = (tokens[0][0].lstrip(), tokens[0][1])
        tokens[-1] = (tokens[-1][0].rstrip(), tokens[-1][1])
    return tokens


def space_style(a, b):
    """Style for a space between two styled runs: bold/italic/small shared by both."""
    return ''.join(f for f in 'bim' if f in a and f in b)


def styled_html(t, st, marks=()):
    """One token as XHTML, with marks: (offset, html) to put in its text
    (for a note reference or a line break, before it)."""
    if st.startswith('R:') or st == 'br':
        lead = ''.join(h for _, h in marks)
        if st == 'br':
            return lead + '<br/>'
        _, fid, n, *raised = st.split(':')
        mark = f'<sup>{esc(t)}</sup>' if raised else esc(t)
        return lead + f'<a class="nref" epub:type="noteref" id="r-{fid}-{n}" href="#{fid}">{mark}</a>'
    h, cut = '', 0
    for k, mark in marks:
        h, cut = h + esc(t[cut:k]) + mark, k
    h += esc(t[cut:])
    for flag, tag in (('S', 'sup'), ('s', 'sub'), ('m', 'small'), ('i', 'i'), ('b', 'b')):
        if flag in st:
            h = f'<{tag}>{h}</{tag}>'
    return h


def to_html(tokens, marks=()):
    """marks: (offset, html) pairs, html to put at that character of
    plain(tokens): the page-break markers."""
    marks = sorted(marks, key=lambda m: m[0])
    parts, pos = [], 0
    for t, st in merge(tokens):
        mine = [(k - pos, h) for k, h in marks if pos <= k < pos + len(t)]
        parts.append(styled_html(t, st, mine))
        pos += len(t)
    return ''.join(parts + [h for k, h in marks if k >= pos])


VOCAB = Counter()   # words seen in the sources, used to decide line-end hyphens
HYPHEN_LOG = []


def build_vocab(texts):
    for t in texts:
        for line in t.split('\n'):
            line = line.rstrip()
            if line.endswith('-'):
                line = line.rsplit(None, 1)[0] if ' ' in line.strip() else ''
            for w in re.findall(r"[A-Za-z]+(?:-[A-Za-z]+)*", line):
                VOCAB[w.lower()] += 1
                for part in w.split('-'):
                    VOCAB[part.lower()] += 1


def keep_hyphen(left, right):
    """A line ends in 'left-' and the next starts with 'right'. In these sources
    line-end hyphens are nearly always real (giant-company, non-financial), so
    the hyphen is dropped only when the joined word is attested and the
    hyphenated one is not."""
    a = re.search(r'[A-Za-z]+$', left)
    b = re.match(r'[A-Za-z]+', right)
    if not (a and b):
        return True
    hyph, joined = f'{a.group()}-{b.group()}'.lower(), (a.group() + b.group()).lower()
    keep = bool(VOCAB[hyph]) or not VOCAB[joined]
    HYPHEN_LOG.append(f'{a.group()}-{b.group()} -> {"kept" if keep else "joined"}')
    return keep


def join_lines(lines_tokens):
    """Join the token lists of consecutive lines into one paragraph,
    healing line-end hyphenation."""
    out = []
    for lt in lines_tokens:
        lt = strip_tokens(lt)
        if not lt:
            continue
        if out:
            prev = plain(out)
            m = re.search(r'([A-Za-z0-9])-$', prev)
            if m and lt[0][0][:1].isalnum() and not prev.endswith(' -'):
                if not keep_hyphen(prev[:-1], lt[0][0]):
                    t, st = out[-1]
                    out[-1] = (t[:-1], st)
            elif re.search(r'\w[\u2013\u2014]$', prev) and lt[0][0][:1].isalnum():
                pass   # "all\u2013" + "important": a dash used as a hyphen
            else:
                out.append((' ', space_style(out[-1][1], lt[0][1])))
        out.extend(lt)
    return merge(out)


# --------------------------------------------------------------------------
# Blocks shared by both parsers
#   {'t': 'h2'|'p', 'tok': tokens, 'cls': str}
#   {'t': 'li', 'marker': str, 'paras': [tokens, ...]}
#   {'t': 'sep'}   {'t': 'sig', 'date': str, 'lines': [str]}
#   {'t': 'table', ...} (see Table)
# Footnotes: {'marker': '*', 'tok': tokens, 'scope': ...}
# --------------------------------------------------------------------------

UNIT_RE = re.compile(r'\((?:in |dollars in )?\$? ?(?:millions|thousands|billions)\)|\(\d+s omitted\)')
NUM_RE = re.compile(r'^(\$\s?)?\(?\$?\s?[\d,]*\.?\d+\)?%?(\s?\*{1,3}|(\(\w\))+)?$|^N(/A|\.A\.)$|^[\u2014\u2013-]$|^\(\d\)-\(\d\)$|^\(\d\)$')
YEAR_RE = re.compile(r'^(19|20)\d\d\b')


def is_unit(text):
    """A unit caption: "(In $ Millions)", "(000's omitted)" (typed with either apostrophe)."""
    return bool(UNIT_RE.fullmatch(text.strip().lower().replace("'", '').replace('\u2019', '')))


def is_num(text):
    return bool(NUM_RE.match(text.strip().replace(' ', '')))


class Table:
    """A table: header rows of (tokens, first col, last col) cells and body rows
    of per-column token lists. `raw` describes how to draw it as an image."""

    def __init__(self, header, rows, ncols, indents=None):
        self.header, self.rows, self.ncols = header, rows, ncols
        self.indents = indents or [0] * len(rows)
        # right-aligned figure columns; a column of years reads better as text
        self.numeric = [sum(is_num(plain(r[c])) and not YEAR_RE.match(plain(r[c]).strip())
                            for r in rows if plain(r[c]).strip()) >
                        sum(1 for r in rows if plain(r[c]).strip()) / 2 for c in range(ncols)]
        self.raw = None      # for the image: ('pdf', path, page, crop box) or ('text', styled lines)
        self.notes = []      # footnotes that belong to this table
        self.rules = {}      # row -> {column: 1 or 2}: single or double rule below the cell
        self.gaps = set()    # rows set off from the one above by extra space
        self.head_rule = None   # header row the rule goes under, if not the last (typed tables)

    def mark_layout(self, spans, cols, rules):
        """From a PDF table's drawing: the rules below figures (a subtotal or
        total follows; totals are often double-ruled) and the extra space that
        groups rows. spans: (top, base) of each row; cols: column extents."""
        lo, hi = min(a for a, _ in cols) - 12, max(b for _, b in cols) + 12
        found = {}
        for x0, top, x1, bottom in rules:
            y = (top + bottom) / 2
            if bottom - top > 2.5 or x1 - x0 < 8 or x0 < lo or x1 > hi:
                continue                    # boxes, specks, rules beside the table
            above = [i for i, (t, b) in enumerate(spans) if (t + b) / 2 < y]
            if not above or y > spans[above[-1]][1] + 12:
                continue                    # rules under the headings or well below the table
            for c, (a, b) in enumerate(cols):
                if min(x1, b) - max(x0, a) > 0.5 * (b - a):
                    found.setdefault((above[-1], c), []).append(y)
        for (i, c), ys in found.items():
            ys.sort()
            self.rules.setdefault(i, {})[c] = 1 + any(b - a > 0.7 for a, b in zip(ys, ys[1:]))   # (some 1pt apart)
        if len(spans) > 2:
            space = sorted(spans[i][0] - spans[i - 1][1] for i in range(1, len(spans)))
            line = sorted(b - t for t, b in spans)[len(spans) // 2]
            usual = space[len(space) // 2] + 0.3 * line
            # A single rule (a subtotal follows) brings space of its own, so only
            # more than that sets off a group; a double rule closes one anyway.
            self.gaps = {i for i in range(1, len(spans)) if spans[i][0] - spans[i - 1][1] >
                         usual + (0.45 * line if set(self.rules.get(i - 1, {}).values()) == {1} else 0)}

    def text_width(self):
        """Rough width in characters when wrapping text columns but not numbers."""
        total = 0
        for c in range(self.ncols):
            cells = [plain(r[c]).strip() for r in self.rows]
            longest = max((len(x) for x in cells), default=0)
            if self.numeric[c]:
                w = longest
            else:
                words = max((len(w) for x in cells for w in x.split()), default=0)
                w = max(min(longest, 14), words)
            for toks, c0, c1 in (h for row in self.header for h in row):
                if c0 == c1 == c:
                    w = max(w, max((len(x) for x in plain(toks).split()), default=0))
            total += w + 2
        return total - 2

    @property
    def wide(self):
        too_wide = self.text_width() > MAX_TABLE_CHARS
        return too_wide and len(self.rows) <= MAX_IMAGE_ROWS

    def plain_text(self):
        # in a typed table, the stub's heading first: it is read before the
        # headings to its right, however low it stands
        first = (lambda c1: c1 == 0) if getattr(self, 'typed', False) else (lambda c1: True)
        parts = [plain(t) for row in self.header for t, c0, c1 in row if first(c1)] + \
                [plain(t) for row in self.header for t, c0, c1 in row if not first(c1)]
        parts += [' '.join(plain(c) for c in r if plain(c).strip()) for r in self.rows]
        return ' / '.join(p.strip() for p in parts if p.strip())


def build_columns(rows, gap):
    """rows: lists of segments (x0, x1, tokens). Numbers are right-aligned, so
    numeric segments that overlap (within `gap`) form a column; text segments
    either fall inside such a column or fill the slot between two of them.
    Returns (column extents, rows of per-column token lists)."""
    numcols = []
    for a, b in sorted((s[0], s[1]) for r in rows for s in r if is_num(plain(s[2]))):
        if numcols and a <= numcols[-1][1] + gap:
            numcols[-1][1] = max(numcols[-1][1], b)
        else:
            numcols.append([a, b])

    def slot(a, b):
        if not any(min(b, c1) - max(a, c0) > 0 for c0, c1 in numcols):
            return sum(1 for c0, c1 in numcols if c1 <= a)
    texts = {}   # text columns between the figures: slot -> where it starts
    for a, b, _ in (s for r in rows for s in r):
        if slot(a, b) is not None:
            texts[slot(a, b)] = min(texts.get(slot(a, b), a), a)

    def home(seg):
        a, b, toks = seg
        if 0 in texts and a <= texts[0] + 2 and not is_num(plain(toks)):
            return ('t', 0)   # a label typed where the labels start, however far it runs across the figures
        for k, (c0, c1) in enumerate(numcols):
            if min(b, c1) - max(a, c0) > 0:
                if k + 1 in texts and b > texts[k + 1] and not is_num(plain(toks)):
                    return ('t', k + 1)   # a label typed across the figures into the text column after them
                return ('n', k)
        return ('t', slot(a, b))

    keys = {}
    for r in rows:
        for seg in r:
            k = home(seg)
            # (a label that runs across the figures does not widen the label column)
            end = min(seg[1], numcols[0][0] - 1) if k == ('t', 0) and numcols else seg[1]
            lo, hi = keys.get(k, (seg[0], end))
            keys[k] = (min(lo, seg[0]), max(hi, end))
    order = sorted(keys, key=lambda k: (k[1], 0 if k[0] == 't' else 1))
    index = {k: i for i, k in enumerate(order)}
    out = []
    for r in rows:
        cells = [[] for _ in order]
        for seg in sorted(r, key=lambda s: s[0]):
            c = cells[index[home(seg)]]
            if c:
                c.append((' ', ''))
            c.extend(seg[2])
        out.append([merge(c) for c in cells])
    # a figure column spans its figures, not a long label that strays into it
    return [tuple(numcols[k[1]]) if k[0] == 'n' else keys[k] for k in order], out


def header_rows(fragments, colspans):
    """fragments: (x0, x1, top, tokens) of header text; colspans: (x0, x1) of each
    column. Returns header rows of (tokens, c0, c1): the widest headings on top,
    single-column ones at the bottom; stacked fragments are joined."""
    n = len(colspans)
    bounds = []   # each column widened to the middle of the gap next to it
    for c, (a, b) in enumerate(colspans):
        lo = (colspans[c - 1][1] + a) / 2 if c else -1e9
        hi = (b + colspans[c + 1][0]) / 2 if c + 1 < n else 1e9
        bounds.append((lo, hi))

    def hits(x0, x1):
        h = [c for c, (lo, hi) in enumerate(bounds) if min(x1, hi) - max(x0, lo) > 0.25 * min(x1 - x0, hi - lo)]
        return h or [min(range(n), key=lambda c: abs((x0 + x1) / 2 - sum(colspans[c]) / 2))]
    # fragments per line, not counting the stub (first) column
    per_line = Counter(f[2] for f in fragments if hits(f[0], f[1]) != [0])
    top_line = min((f[2] for f in fragments), default=None)
    tops = sorted(set(f[2] for f in fragments))   # a top line set apart by extra space
    apart = len(tops) >= 3 and tops[1] - tops[0] > 1.2 * (tops[2] - tops[1])
    stub_head = any(hits(f[0], f[1]) == [0] for f in fragments)
    groups = {}
    for x0, x1, top, toks in sorted(fragments, key=lambda f: (f[2], f[0])):
        hit = hits(x0, x1)
        if len(hit) > 1 and hit[0] == 0 and stub_head and (x0 + x1) / 2 > colspans[0][1] \
                and x0 > colspans[0][0] + 6 and sum(f[2] == top for f in fragments) > 1:
            hit = hit[1:]   # a column heading centred over the figures only reaches into the stub (which has its own)
        lone = sum(f[2] == top for f in fragments) == 1
        if lone and top == top_line and hit == [0] and len(set(f[2] for f in fragments)) > 1:
            hit = list(range(n))   # a caption above the column headings
        elif per_line[top] == 1 and hit != [0] and (len(hit) > 1 or x0 < bounds[hit[0]][0] or x1 > bounds[hit[0]][1]
                                                     or is_unit(plain(toks))
                                                     or (apart and top == top_line)):
            # a heading alone over the figures that does not fit one column (or is
            # set apart above the other headings) spans
            # the widest group of columns it is centred over; so does a unit
            # caption like "(in millions)", even when it fits under one heading
            mid = (x0 + x1) / 2
            for a, b in sorted(((a, b) for a in range(n) for b in range(a + 1, n)), key=lambda g: g[0] - g[1]):
                g0, g1 = colspans[a][0], colspans[b][1]
                if (a <= hit[0] and hit[-1] <= b and abs(mid - (g0 + g1) / 2) <= 0.1 * (g1 - g0) + 1
                        and x1 - x0 <= 1.2 * (g1 - g0)):
                    hit = list(range(a, b + 1))
                    break
        groups.setdefault((hit[0], hit[-1]), []).append(toks)
    levels = {}   # span width -> non-overlapping spans
    for (c0, c1), toks in sorted(groups.items()):
        lv = levels.setdefault(c1 - c0, [])
        if lv and c0 <= lv[-1][1]:
            lv[-1] = (lv[-1][0], max(c1, lv[-1][1]), lv[-1][2] + toks)
        else:
            lv.append((c0, c1, list(toks)))
    rows = []
    for width in sorted(levels, reverse=True):
        if width == 0:   # one cell per column
            have = {c0: join_frag(toks) for c0, _, toks in levels[0]}
            rows.append([(have.get(c, []), c, c) for c in range(n)])
            continue
        row, c = [], 0
        for c0, c1, toks in levels[width]:
            if c0 > c:
                row.append(([], c, c0 - 1))
            row.append((join_frag(toks), c0, c1))
            c = c1 + 1
        if c < n:
            row.append(([], c, n - 1))
        rows.append(row)
    return rows


def join_frag(tok_lists):
    out = []
    for t in tok_lists:
        t = strip_tokens(t)
        if out and t:
            out.append((' ', space_style(out[-1][1], t[0][1])))
        out.extend(t)
    return merge(out)


# --------------------------------------------------------------------------
# 1987 / 1989: HTML pages whose letter is one big <PRE> block
# --------------------------------------------------------------------------

def pre_styled_lines(pre):
    """Split <PRE> content into lines of (char, style) pairs. <U> is 'u'
    (pre_blocks reads it as italics, the typewriter underlining of titles,
    except in tables); <FONT SIZE=-1> becomes small."""
    lines, cur, st = [], [], set()
    for part in re.split(r'(<[^>]*>)', pre):
        if part.startswith('<'):
            m = re.match(r'<\s*(/?)\s*([A-Za-z]+)', part)
            flag = m and {'B': 'b', 'I': 'i', 'U': 'u', 'FONT': 'm'}.get(m.group(2).upper())
            if flag:
                (st.discard if m.group(1) else st.add)(flag)
            continue
        for ch in html.unescape(part):
            if ch == '\n':
                lines.append(cur)
                cur = []
            elif ch == '\t':
                cur.extend([(' ', '')] * (8 - len(cur) % 8))
            elif ch != '\r':
                cur.append((ch, ''.join(sorted(st))))
    lines.append(cur)
    return lines


def ltext(line):
    return ''.join(c for c, _ in line).rstrip()


def chars_tokens(chars):
    """(char, style) pairs -> tokens, collapsing runs of spaces."""
    toks, pending, prev = [], False, ''
    for ch, st in chars:
        if ch == ' ':
            pending = bool(toks)
            continue
        if pending:
            toks.append((' ', space_style(prev, st)))
            pending = False
        toks.append((ch, st))
        prev = st
    return merge(toks)


def pre_bullet(line):
    m = re.match(r'(\s*)o(\s+)\S', ltext(line))
    return m if m and 'b' in line[len(m.group(1))][1] else None


def pre_numbered(line):
    """A numbered or lettered item's marker: (1), (a), 1. or 1)."""
    return re.match(r'\s*(\(\d{1,2}\)|\([a-z]\)|\d{1,2}[.)])\s+\S', ltext(line))


def pre_marker(line):
    """(lead of the marker, column of the item's text, marker) of a list item's first line, else None."""
    b, n = pre_bullet(line), pre_numbered(line)
    if b:
        return len(b.group(1)), b.end() - 1, '•'
    if n:
        return n.start(1), n.end() - 1, n.group(1)
    return None


def lead_of(line):
    t = ltext(line)
    return len(t) - len(t.lstrip())


PRE_DATE = re.compile(r'(January|February|March|April|May|June|July|August|September|October|'
                      r'November|December) \d{1,2}, ?\d{4}')


def pre_note_columns(chunk):
    """Notes typed in two columns ("(1) ...    (3) ..." / "(2) ...    (4) ..."):
    the lines of the left column, then those of the right one; else None."""
    m = re.match(r'\s*\(\d\) .*?\S {3,}(?=\(\d\) )', ltext(chunk[0]))
    if not m or not pre_numbered(chunk[0]) or any(ltext(ln)[m.end() - 1:m.end()].strip() for ln in chunk):
        return None
    return [ln[:m.end()] for ln in chunk if ltext(ln[:m.end()]).strip()] + \
           [ln[m.end():] for ln in chunk if ltext(ln[m.end():]).strip()]


def pre_heading(chunk):
    """A section heading: a chunk of its own at the margin, in bold (it may
    wrap) or a single short line underlined (italics) or, in 1977, untyped."""
    texts = [ltext(ln) for ln in chunk]
    styles = {st for ln in chunk for c, st in ln if c.strip()}
    if any(t.startswith(' ') for t in texts):
        return False
    if all('b' in st for st in styles):
        return len(chunk) == 1 or len(chunk) == 2 and not texts[0].rstrip().endswith(('.', ':'))
    t = texts[0].strip()
    return (len(chunk) == 1 and (styles == {'i'} or styles == {''}) and len(t) <= 60
            and re.match(r'[A-Z0-9]', t) and not t.startswith('Source:') and not PRE_DATE.fullmatch(t)
            and (not re.search(r'[.,;:]$', t) or bool(ABBREV_RE.search(t[:-1]))))


def pre_tabular(line):
    t = ltext(line)
    if pre_bullet(line) or t.lstrip().startswith('Source:'):
        return False
    return bool(re.search(r'\.{4,}|-{4,}|={4,}', t) or re.search(r'\S {3,}\S', t.strip()))


def pre_blocks(pre):
    """Typewriter-style text (the inside of a <PRE>) -> blocks and footnotes."""
    blocks, notes = [], []
    chunks, cur = [], []
    typed = {}   # line as read (underlining as italics) -> as typed, for tables
    for raw in pre_styled_lines(pre):
        ln = [(ch, ''.join(sorted(set(st.replace('u', 'i'))))) for ch, st in raw]
        typed[id(ln)] = raw
        if ltext(ln).strip():
            cur.append(ln)
        elif cur:
            chunks.append(cur)
            cur = []
    if cur:
        chunks.append(cur)

    def tabular(chunk):
        return sum(map(pre_tabular, chunk)) >= max(1, len(chunk) / 2) or \
            any(re.fullmatch(r'\s*[-=][-= ]{3,}', ltext(ln)) for ln in chunk)

    def notes_below(chunk):
        """Notes right below a table, "(1) ...", "(a) ...", each for a mark
        typed in it ("$388(1)", "434,550 (a) Affiliated ...", a heading's
        "Ownership(1)"), some in its rows of figures, as list items."""
        if not (blocks and blocks[-1]['t'] == 'table' and pre_numbered(chunk[0])):
            return None
        lines = [ltext(ln) for ln in blocks[-1]['src_lines']]
        marks = {m for t in lines for m in re.findall(r'\(\w\)', t)}
        in_rows = {m for t in lines if re.search(r'\d', re.sub(r'\(\w\)', '', t)) for m in re.findall(r'\(\w\)', t)}
        items = pre_paragraphs(pre_note_columns(chunk) or chunk)
        if all(b['t'] == 'li' and b['marker'] in marks for b in items) and any(b['marker'] in in_rows for b in items):
            return items

    k = 0
    while k < len(chunks):
        chunk = chunks[k]
        k += 1
        texts = [ltext(ln) for ln in chunk]
        first = texts[0].strip()
        if all(re.fullmatch(r'\s*(\*\s*){3,}', t) for t in texts):
            blocks.append({'t': 'sep'})
        elif any(re.search(r'Warren E\. Buffett|Chairman of the Board', t) for t in texts) and \
                lead_of(chunk[0]) >= 20:
            # The name and title are typed at the right, the date (if any) at
            # the left, sometimes on the same line; the chunk ends at a line
            # that is neither.
            col = min(lead_of(ln) for ln in chunk if lead_of(ln) >= 20)
            n = 0
            while n < len(texts) and (lead_of(chunk[n]) >= col - 2 or PRE_DATE.fullmatch(texts[n][:col].strip())):
                n += 1
            if n < len(chunk):
                chunks.insert(k, chunk[n:])
            left = [t[:col].strip() for t in texts[:n] if t[:col].strip()]
            right = [t[col:].strip() for t in texts[:n] if t[col:].strip()]
            blocks.append({'t': 'sig', 'date': ' '.join(left), 'lines': right})
        elif len(chunk) == 1 and PRE_DATE.fullmatch(first):
            if blocks and blocks[-1]['t'] == 'sig' and not blocks[-1]['date']:
                blocks[-1]['date'] = first   # the date typed below the signature
            else:   # the date at the top of the letter, typed at the right
                blocks.append({'t': 'sig', 'date': '', 'lines': [first]} if lead_of(chunk[0]) >= 20 else
                              {'t': 'p', 'cls': 'noindent', 'tok': strip_tokens(chars_tokens(chunk[0]))})
        elif first.startswith('*'):
            tok = join_lines([chars_tokens(ln) for ln in chunk])
            m = re.match(r'(\*+)\s*', plain(tok))
            scope = blocks[-1] if blocks and blocks[-1]['t'] == 'table' else None
            notes.append({'marker': m.group(1), 'tok': strip_tokens(cut_prefix(tok, m.end())), 'scope': scope})
        elif notes_below(chunk):
            notes += [{'marker': b['marker'], 'tok': join_frag(b['paras']), 'scope': blocks[-1]}
                      for b in notes_below(chunk)]
        elif pre_note_columns(chunk):
            blocks.extend(pre_paragraphs(pre_note_columns(chunk)))
        elif tabular(chunk) or (k < len(chunks) and tabular(chunks[k]) and all(lead_of(ln) >= 12 for ln in chunk)):
            # (a heading set apart from the table below it by a blank line is part of it)
            if len(chunk) > 1 and first and texts[-1].strip().startswith('Source:'):
                chunks.insert(k, chunk[-1:])   # a source line typed right below the table
                chunk = chunk[:-1]
            if blocks and blocks[-1]['t'] == 'table' and blocks[-1].get('src_lines'):
                blocks[-1]['src_lines'] += [[]] + chunk
            else:
                blocks.append({'t': 'table', 'src_lines': list(chunk)})
        elif pre_heading(chunk):
            tok = strip_tokens(chars_tokens([c for ln in chunk for c in ln + [(' ', '')]]))
            if plain(tok).endswith(':'):
                blocks.append({'t': 'p', 'cls': 'noindent', 'tok': tok})
            else:
                blocks.append({'t': 'h2', 'tok': restyle(tok, 'bi')})
        elif blocks and blocks[-1]['t'] == 'li' and not pre_marker(chunk[0]) and \
                min(map(lead_of, chunk)) >= blocks[-1]['hang']:
            # a further paragraph of a list item, typed at its hanging indent
            blocks[-1]['paras'].append(join_lines([chars_tokens(ln) for ln in chunk]))
        else:
            blocks.extend(pre_paragraphs(chunk))

    for b in blocks:
        b.pop('hang', None)
        if b['t'] == 'table':
            b.update(t='table', table=pre_table([typed.get(id(ln), ln) for ln in b.pop('src_lines')]))
    # a "Source: ..." line right below a table is a table caption, not body text
    for i, b in enumerate(blocks):
        if b['t'] == 'p' and i and blocks[i - 1]['t'] == 'table' and plain(b['tok']).startswith('Source:'):
            b['cls'] = 'tsrc'
    return blocks, notes


def cut_prefix(tokens, n):
    """Drop the first n characters of a token list."""
    out = []
    for t, st in tokens:
        if n >= len(t):
            n -= len(t)
            continue
        out.append((t[n:], st))
        n = 0
    return out


def head_of(tokens, n):
    """The first n characters of a token list."""
    out = []
    for t, st in tokens:
        if n > 0:
            out.append((t[:n], st))
        n -= len(t)
    return out


def pre_paragraphs(chunk):
    """A chunk of typed prose -> paragraphs and list items. A paragraph starts
    where a line is indented further than the one before it (a first-line
    indent); a block indented as a whole runs on. A list item starts at its
    marker: an indented one anywhere, a flush-left one at the top of the chunk
    or below a sibling (an item's lines may wrap to the margin, so a marker
    there is otherwise inline: "...in two ways: (1) its ..."); its other
    lines, at its hanging indent or not, run on."""
    paras = []   # [lines, pre_marker of the first line]
    for k, ln in enumerate(chunk):
        mk, lead = pre_marker(ln), lead_of(ln)
        item = paras[-1][1] if paras else None
        if not paras:
            new = True
        elif item:
            new = bool(mk) and item[0] - 1 <= lead < item[1]
        else:
            new = bool(mk) and lead > 0 or lead > lead_of(chunk[k - 1])
        if new:
            paras.append([[ln], mk])
        else:
            paras[-1][0].append(ln)
    out = []
    for para, mk in paras:
        if mk:
            tok = join_lines([chars_tokens(para[0][mk[1]:])] + [chars_tokens(l) for l in para[1:]])
            out.append({'t': 'li', 'marker': mk[2], 'paras': [tok], 'hang': mk[1]})
        else:
            tok = join_lines([chars_tokens(l) for l in para])
            out.append({'t': 'p', 'cls': '' if lead_of(para[0]) else 'noindent', 'tok': tok})
    return out


# --------------------------------------------------------------------------
# HTML pages, read in document order: typed text (each <PRE>) goes to
# pre_blocks, markup (<P>, <OL>, <TABLE>...) is read here. Most letters of
# 1977-1997 are one big <PRE> under a centred letterhead; 1990 and the Owner's
# Manual are markup with a few typed tables or a typed signature; 1983, 1986
# and 1997 mix the two.
# --------------------------------------------------------------------------

TAG_RE = re.compile(r'<\s*(/?)\s*([A-Za-z]+)')
STYLES = {'B': 'b', 'STRONG': 'b', 'I': 'i', 'EM': 'i', 'U': 'u', 'SUP': 'S', 'SUB': 's'}
LEADER_RE = re.compile(r'(\s*[.…]){2,}\s*$')   # dot leaders (or Word's ellipses) after a label


def page_parts(page):
    """The page as a list of tags and text, without what a browser does not
    show: scripts, the head, titles (1983 has a second one mid-page), comments
    and markers like <! 1. >. Nothing else is skipped: 1983 goes on after
    </HTML>."""
    page = re.sub(r'(?is)<script.*?</script>|<head>.*?</head>|<title>.*?</title>|<!--.*?-->|<![^>]*>', '', page)
    return re.split(r'(<[^>]*>)', page)


def font_size(tag, size):
    m = re.search(r'(?i)\bsize\s*=\s*"?([+-]?\d)', tag)
    if not m:
        return size
    return 3 + int(m.group(1)) if m.group(1)[0] in '+-' else int(m.group(1))


def set_style(part, state):
    """Apply a style tag (bold, italic, underline, super/subscript, font size)
    to the open styles; False for any other tag."""
    m = TAG_RE.match(part)
    tag = m and m.group(2).upper()
    if tag in STYLES:
        (state['st'].discard if m.group(1) else state['st'].add)(STYLES[tag])
    elif tag == 'FONT':
        if m.group(1):
            del state['fonts'][-1:]
        else:
            state['fonts'].append(font_size(part, state['fonts'][-1] if state['fonts'] else 3))
    return tag in STYLES or tag == 'FONT'


def body_size(parts):
    """The font size most of the page's markup is set in; smaller is small print
    (1983 and 1986 set their appendices in SIZE=2 and the notes smaller)."""
    sizes, state, typed = Counter(), {'st': set(), 'fonts': []}, False
    for part in parts:
        if not part.startswith('<'):
            if not typed:
                sizes[state['fonts'][-1] if state['fonts'] else 3] += len(html.unescape(part).split())
        elif not set_style(part, state) and re.match(r'(?i)<\s*/?\s*pre\b', part):
            typed = '/' not in part[:3]
    return max(sizes, key=sizes.get) if sizes else 3


def copy_state(s):
    return {k: type(v)(v) if isinstance(v, (set, list, dict)) else v for k, v in s.items()}


def html_units(parts, state):
    """Split markup into units: 'p' and 'li' (a paragraph or list item, with
    the list item it belongs to, its <DIR> depth and its lines of (char,
    style) pairs; None stands for a <BR>), 'typed' (the inside of a <PRE>) and
    'table' (a <TABLE> of figures). `state` carries the open styles, lists and
    centring from one stretch of the page to the next."""
    units, S = [], state

    def style():
        small = S['fonts'] and S['fonts'][-1] < S['base']
        return ''.join(sorted(S['st'] | ({'m'} if small else set())))

    def new(kind='p', center=False):
        units.append({'kind': kind, 'center': center or S['center'] > 0, 'item': S['item'],
                      'dir': S['dirs'], 'lines': [[]]})

    def upto(i, tag):   # index of the tag that closes the element opened before parts[i]
        depth = 1
        for k in range(i, len(parts)):
            m = TAG_RE.match(parts[k]) if parts[k].startswith('<') else None
            if m and m.group(2).upper() == tag:
                depth += -1 if m.group(1) else 1
                if not depth:
                    return k
        return len(parts)
    new()
    i = 0
    while i < len(parts):
        part = parts[i]
        i += 1
        if not part.startswith('<'):
            for ch in html.unescape(part):
                # does the text start right after the tag with &nbsp; or a tab (as
                # Word and Netscape write an indent), or on a new line (typed by hand)?
                units[-1].setdefault('hard', ch in '\t\xa0')
                if ch == '\n':
                    units[-1]['lines'].append([])
                elif ch != '\r':
                    units[-1]['lines'][-1].append((' ' if ch in '\t\xa0' else ch, style()))
                    if S['note'] and ch.strip():
                        units[-1]['note'], S['note'] = S['note'], None
            continue
        m = TAG_RE.match(part)
        if not m or set_style(part, S):
            continue
        close, tag = m.group(1), m.group(2).upper()
        if tag == 'BR':
            units[-1]['lines'] += [None, []]
        elif tag == 'A':
            href = re.search(r'(?i)href\s*=\s*"?#([^"\s>]+)', part)
            name = re.search(r'(?i)name\s*=\s*"?([^"\s>]+)', part)
            if href:   # a link to a note on the page: remember its marker, e.g. "(1)"
                j = upto(i, 'A')
                S['refs'][href.group(1)] = html.unescape(''.join(p for p in parts[i:j] if not p.startswith('<'))).strip()
            elif name and name.group(1) in S['refs']:
                S['note'] = S['refs'][name.group(1)]   # what follows is that note
        elif tag == 'PRE' and not close:
            j = upto(i, 'PRE')
            opened = ''.join(f'<{t}>' for t, f in (('B', 'b'), ('I', 'i'), ('U', 'u')) if f in S['st'])
            units.append({'kind': 'typed', 'pre': opened + ''.join(parts[i:j]), 'note': S['note']})
            S['note'] = None
            for p in parts[i:j]:
                if p.startswith('<'):
                    set_style(p, S)
            i = j + 1
            new()
        elif tag == 'TABLE' and not close:
            j = upto(i, 'TABLE')
            T = copy_state(S)
            t = html_table(parts[i:j], T)
            if t:
                units.append({'kind': 'table', 'table': t})
                S.update(T)
                i = j + 1
            new()   # a table that only lays out text is read cell by cell
        elif tag == 'OL':
            start = re.search(r'(?i)start\s*=\s*"?(\d+)', part)
            if close or start or not S['fresh']:   # <OL START=2><OL><LI> (1983) numbers the item 2
                S['count'] = int(start.group(1)) - 1 if start else 0
            S['item'], S['fresh'] = 0, not close
            new()
        elif tag == 'LI' and not close:
            S['count'] += 1
            S['item'], S['fresh'] = S['count'], False
            new('li')
        elif tag == 'P' and not close:
            new('p', bool(re.search(r'(?i)align\s*=\s*"?center', part)))
        elif tag == 'CENTER':
            S['center'] = max(0, S['center'] + (-1 if close else 1))
            new()
        elif tag in ('DIR', 'BLOCKQUOTE'):
            S['dirs'] = max(0, S['dirs'] + (-1 if close else 1))
            new()
        elif tag in ('P', 'HR', 'TD', 'TH', 'TR', 'TABLE', 'DIV', 'PRE'):
            new()
    return [u for u in units if u['kind'] in ('typed', 'table') or
            any(ln and any(c.strip() for c, _ in ln) for ln in u['lines'])]


def unit_tokens(lines):
    """A unit's lines -> tokens: lines are joined (healing line-end hyphens),
    a <BR> becomes a forced line break."""
    runs, cur = [], []
    for ln in lines:
        if ln is None:
            runs.append(cur)
            cur = []
        else:
            cur.append(chars_tokens(ln))
    runs.append(cur)
    tok = []
    for run in runs:
        joined = join_lines(run)
        if joined:
            if tok:
                tok.append(('\n', 'br'))
            tok += joined
    return strip_tokens(tok)


def unit_pieces(lines):
    """A unit's lines, split where <BR><BR> leaves a blank line: 1990 and 1997
    end a <P> that way and go on with the next paragraph, a heading or a
    bullet before its </P>. A single <BR> stays a line break."""
    pieces, cur, run = [], [], []
    for ln in lines + [None]:
        if ln is not None:
            run.append(ln)
            continue
        if any(ltext(l).strip() for l in run):
            cur += ([None] if cur else []) + run
        elif cur:
            pieces.append(cur)
            cur = []
        run = []
    return pieces + ([cur] if cur else [])


def note_tokens(tok):
    """A note's text without its own marker ('*', '1.', '(1)')."""
    m = re.match(r'\s*(\*+|\(?\d{1,2}[.)])\s*', plain(tok))
    return strip_tokens(cut_prefix(tok, m.end())) if m else tok


def table_notes(tok, table):
    """The notes below a table, one a line, each with its own marker."""
    notes, cur = [], []
    for t, st in tok + [('\n', 'br')]:
        if st != 'br':
            cur.append((t, st.replace('m', '')))
            continue
        line, cur = strip_tokens(cur), []
        m = re.match(r'(\*+|\(\d\))\s*', plain(line))
        notes.append({'marker': m.group(1), 'tok': strip_tokens(cut_prefix(line, m.end())), 'scope': table})
    return notes


def parse_html(raw):
    """An HTML page -> blocks and footnotes: its typed text and its markup, in
    the order they come."""
    parts = page_parts(decode(raw))
    state = {'st': set(), 'fonts': [], 'base': body_size(parts), 'center': 0, 'dirs': 0,
             'item': 0, 'count': 0, 'fresh': False, 'refs': {}, 'note': None}
    blocks, notes, html_tables, prev = [], [], [], None
    units = html_units(parts, state)
    # where paragraphs are indented that way (1983, 1986, 1990, 1997), one
    # that is not is set flush
    hard = any(u.get('hard') for u in units if u['kind'] == 'p')
    for u in units:
        kind, last = u['kind'], prev
        prev = u
        if kind == 'table':
            html_tables.append(u['table'])
            blocks.append({'t': 'table', 'table': u['table']})
            continue
        if kind == 'typed':
            typed, tnotes = pre_blocks(u['pre'])
            if u['note']:   # the text a link on the page points to (1997)
                tok = join_frag([b['tok'] if 'tok' in b else [(b['marker'] + ' ', '')] + b['paras'][0]
                                 for b in typed if b['t'] in ('p', 'li')])
                notes.append({'marker': u['note'], 'tok': note_tokens(tok), 'scope': None})
            elif not (last and last['kind'] == 'table' and table_tail(last['table'], u['pre'])):
                blocks += typed
            notes += tnotes
            continue
        for n, lines in enumerate(unit_pieces(u['lines'])):
            # <U> underlines a title or a phrase; it reads as italics
            tok = merge([(t, ''.join(sorted(set(st.replace('u', 'i'))))) for t, st in unit_tokens(lines)])
            text = plain(tok)
            # a note or a list item split by a blank line goes on: it is one note,
            # one item, not several with the same mark
            if n and u.get('note'):
                notes[-1]['tok'] = notes[-1]['tok'] + [('\n', 'br')] + tok
                continue
            if n and u['kind'] == 'li' and blocks and blocks[-1]['t'] == 'li':
                blocks[-1]['paras'].append(tok)
                continue
            first = ltext(next(ln for ln in lines if ln and ltext(ln).strip()))
            lead = len(first) - len(first.lstrip())
            bullet = re.match(r'o\s+', text) if 'b' in tok[0][1] else None
            numbered = re.match(r'(\(\d{1,2}\))\s+', text) if lead else None
            if u.get('note'):
                notes.append({'marker': u['note'], 'tok': note_tokens(tok), 'scope': None})
            elif re.fullmatch(r'(\*\s*){3,}', text):
                blocks.append({'t': 'sep'})
            elif u['center']:
                blocks.append({'t': 'p', 'cls': 'center', 'tok': tok})
            elif blocks and blocks[-1]['t'] == 'table' and \
                    all(re.match(r'\*+|\(\d\)\s', x) for x in text.split('\n')):
                notes += table_notes(tok, blocks[-1])   # "* Represents...", "(1) From..."
            elif text.startswith('*') and 'm' in tok[0][1]:   # small print (the copyright note)
                m = re.match(r'(\*+)\s*', text)
                tok = [(t, st.replace('m', '')) for t, st in cut_prefix(tok, m.end())]
                notes.append({'marker': m.group(1), 'tok': strip_tokens(tok), 'scope': None})
            elif text.isupper() and re.search(r'[A-Z]{3}', text) and len(text) <= 60 and not text.endswith('.'):
                blocks.append({'t': 'h2', 'tok': restyle(tok, 'b')})
            elif u['kind'] == 'li':
                blocks.append({'t': 'li', 'marker': f'{u["item"]}.', 'paras': [tok]})
            elif u['item'] and blocks and blocks[-1]['t'] == 'li':   # commentary on a principle
                blocks[-1]['paras'].append(tok)
            elif 'Warren E. Buffett' in text and all(len(x) <= 40 for x in text.split('\n')):
                date = ''
                if blocks and blocks[-1]['t'] == 'p' and DATE_RE.match(plain(blocks[-1]['tok'])):
                    date = plain(blocks.pop()['tok'])
                blocks.append({'t': 'sig', 'date': date, 'lines': text.split('\n')})
            elif all('b' in st for t, st in tok if t.strip()) and '\n' not in text and len(text) <= 100 \
                    and not text.endswith('.'):   # a line in bold: a heading, or the salutation
                if text.endswith(':'):
                    blocks.append({'t': 'p', 'cls': 'noindent', 'tok': tok})
                else:
                    blocks.append({'t': 'h2', 'tok': restyle(tok, 'b')})
            elif bullet or numbered:   # 1990 types its bullets as a bold "o"
                tok = strip_tokens(cut_prefix(tok, (bullet or numbered).end()))
                blocks.append({'t': 'li', 'marker': numbered.group(1) if numbered else BULLET, 'paras': [tok]})
            elif text.startswith('Source:') and blocks and blocks[-1]['t'] == 'table':
                blocks.append({'t': 'p', 'cls': 'tsrc', 'tok': tok})   # a table's caption, as in pre_blocks
            else:
                blocks.append({'t': 'p', 'cls': 'noindent' if hard and not lead else '', 'tok': tok})
    for t in html_tables:
        t.raw = ('text', typeset(t))
    return blocks, notes


# --------------------------------------------------------------------------
# HTML tables (1986, 1990): Word's markup, with spacer columns, figures that
# span sub-columns, note markers in cells of their own and <U> for the rule
# under a figure
# --------------------------------------------------------------------------

def html_table(parts, state):
    """A <TABLE> of figures -> Table; None for a table that only lays text
    out (a date beside a signature, a note beside a title)."""
    rows = []
    for part in parts:
        m = TAG_RE.match(part) if part.startswith('<') else None
        tag = m and not m.group(1) and m.group(2).upper()
        if tag == 'TR' or (tag in ('TD', 'TH') and not rows):
            rows.append([])
        if tag in ('TD', 'TH'):
            span = [int(a.group(1)) if a else 1 for a in
                    (re.search(rf'(?i){k}\s*=\s*"?(\d+)', part) for k in ('colspan', 'rowspan'))]
            rows[-1].append({'span': span, 'parts': []})
        elif tag == 'TABLE':
            return None   # a table inside a table: read it as text
        elif rows and rows[-1]:
            rows[-1][-1]['parts'].append(part)
    grid, taken = [], set()
    for r, row in enumerate(rows):
        c = 0
        for cell in row:
            while (r, c) in taken:
                c += 1
            (w, h), dirs = cell['span'], state['dirs']
            units = html_units(cell['parts'], state)
            if any(u['kind'] != 'p' and u['kind'] != 'li' for u in units):
                return None
            chars = [x for u in units for ln in u['lines'] if ln for x in ln]
            tok = join_frag([unit_tokens(u['lines']) for u in units])
            text = plain(tok).strip()
            typed_rule = text.startswith('__')   # "______" or "____595": a rule typed with underscores
            if typed_rule:
                tok, chars = strip_tokens([(t.replace('_', ''), st) for t, st in tok]), []
                text = plain(tok)
            under = typed_rule or bool(text) and all('u' in st for ch, st in chars if ch.strip())
            tok = merge([(t, st.replace('u', '')) for t, st in tok])
            grid.append({'r': r, 'bottom': r + h - 1, 'c0': c, 'c1': c + w - 1, 'tok': tok, 'text': text,
                         'under': under, 'indent': max([u['dir'] for u in units] + [dirs]) - dirs})
            taken |= {(rr, cc) for rr in range(r, r + h) for cc in range(c, c + w)}
            c += w
    marker = re.compile(r'\(\d\)|\*{1,3}')
    figure = lambda x: x['text'] and is_num(x['text']) and not marker.fullmatch(x['text'])
    # a row of years ("1986  1985") heads the columns; it is not a row of figures
    years = lambda r: all(re.fullmatch(r'(19|20)\d\d(\(\d\))?\*?', x['text']) for x in grid if x['r'] == r and x['text'])
    figure_rows = sorted({x['r'] for x in grid if figure(x) and not years(x['r'])})
    if len(figure_rows) < 2:
        return None
    top = figure_rows[0]
    # a column of the table for each right edge that body text ends at; a cell
    # belongs to the first column that ends inside or after it
    keys = sorted({x['c1'] for x in grid if x['r'] >= top and (x['text'] or x['under'])})
    # labels alone above the first figures ("Assets") are rows, not headings
    while top and all(x['c1'] <= keys[0] for x in grid if x['r'] == top - 1 and x['text']):
        top -= 1
    body = [x for x in grid if x['r'] >= top and (x['text'] or x['under'])]
    col = lambda x: next((k for k, e in enumerate(keys) if e >= x['c0']), len(keys) - 1)
    # a column of note markers "(1)" goes with the figures to its left
    merged = {k for k in range(1, len(keys)) if all(marker.fullmatch(x['text']) for x in body if col(x) == k)}
    nrow = {r: i for i, r in enumerate(sorted({x['r'] for x in body if x['text']}))}
    index, n = {}, 0
    for k in range(len(keys)):
        index[k] = n - 1 if k in merged else n
        n += k not in merged
    cells = [[[] for _ in range(n)] for _ in nrow]
    indents, rules = [0] * len(nrow), {}
    for x in sorted(body, key=lambda x: (x['r'], x['c0'])):
        if x['r'] not in nrow:   # a row with no text
            continue
        r, c = nrow[x['r']], index[col(x)]
        tok = x['tok']
        if c == 0:
            tok = strip_tokens(merge([(LEADER_RE.sub('', t) if k == len(tok) - 1 else t, st)
                                      for k, (t, st) in enumerate(tok)]))
            indents[r] = min(3, x['indent'])
        if x['under'] and (figure(x) or not x['text']):
            rules.setdefault(r, {})[c] = 1
        elif x['under']:
            tok = [(t, st + 'i') for t, st in tok]
        cells[r][c] = join_frag([cells[r][c], tok]) if cells[r][c] and col(x) not in merged else cells[r][c] + tok
    # headings: above the first row of figures; those over one column are
    # stacked in it, those over several get a row of their own
    singles, header = {}, []
    for x in sorted((x for x in grid if x['r'] < top and x['text']), key=lambda x: (x['bottom'], x['c0'])):
        cs = sorted({index[k] for k, e in enumerate(keys) if x['c0'] <= e <= x['c1']}) or [index[col(x)]]
        if len(cs) == 1:
            singles.setdefault(cs[0], []).append((x['r'], x['tok']))
            continue
        if cs[0] and sum(y['r'] == x['r'] and bool(y['text']) for y in grid) == 1:
            cs = list(range(1, n))   # a caption alone on its line, e.g. "(000s Omitted)": over all the figures
        if header and header[-1][0] == x['r'] and header[-1][1][-1][2] < cs[0]:
            header[-1][1].append((x['tok'], cs[0], cs[-1]))
        else:
            header.append((x['r'], [(x['tok'], cs[0], cs[-1])]))
    if singles:
        header.append((min(r for v in singles.values() for r, _ in v),
                       [(join_frag([t for _, t in singles.get(c, [])]), c, c) for c in range(n)]))
    header = [row for _, row in sorted(header, key=lambda h: h[0])]
    for row in header:   # fill the gaps between spanning headings
        full, c = [], 0
        for toks, a, b in row:
            if a > c:
                full.append(([], c, a - 1))
            full.append((toks, a, b))
            c = b + 1
        if c < n:
            full.append(([], c, n - 1))
        row[:] = full
    # Word's export can set a label a row below its figures (1986: "Gross
    # Profit" under $327,769): a label alone, below a row of figures with no
    # label and no rule, goes with them
    for r in range(len(cells) - 1, 0, -1):
        row, above = cells[r], cells[r - 1]
        label = plain(row[0]).strip()
        if label and not label.endswith(':') and not any(plain(c).strip() for c in row[1:]) and \
                not plain(above[0]).strip() and r - 1 not in rules and r not in rules:
            above[0], indents[r - 1] = row[0], indents[r]
            del cells[r], indents[r]
            rules = {k - (k > r): v for k, v in rules.items()}
    t = Table(header, cells, n, indents)
    t.rules = rules
    # figures with a note marker beside them ("4,979(1)") are still figures
    bare = [[plain([x for x in c if 'S' not in x[1]]).strip() for c in row] for row in cells]
    t.numeric = [sum(is_num(r[c]) and not YEAR_RE.match(r[c]) for r in bare if r[c]) >
                 sum(1 for r in bare if r[c]) / 2 for c in range(n)]
    return t


def table_tail(t, pre):
    """Typed lines right below an HTML table that carry on its figures (1986:
    "Net Income ... $40,231 $28,605" over a double rule) become its last rows;
    the figures go under those of the last row with as many. False if the
    lines are anything else."""
    lines = [ltext(ln) for ln in pre_styled_lines(pre) if ltext(ln).strip()]
    if not lines or len(lines) > 4:
        return False
    rows, rules = [], {}
    for text in lines:
        if re.fullmatch(r'\s*[-=]+(\s+[-=]+)*', text):
            rules[len(t.rows) + len(rows) - 1] = 2 if '=' in text else 1
            continue
        segs = [s for s in re.split(r'\s{2,}', re.sub(r'(?<!\d)\.{2,}', ' ', text).strip()) if s]
        nums = [s for s in segs if is_num(s)]
        if not nums or segs[len(segs) - len(nums):] != nums:
            return False
        for prev in reversed(t.rows + [r for r, _ in rows]):
            cols = [c for c in range(1, t.ncols) if is_num(plain(prev[c]))]
            if len(cols) == len(nums):
                break
        else:
            return False
        row = [[] for _ in range(t.ncols)]
        row[0] = [(' '.join(segs[:len(segs) - len(nums)]), '')] if len(segs) > len(nums) else []
        for c, x in zip(cols, nums):
            row[c] = [(x, '')]
        rows.append((row, cols))
    if not rows and not t.rows:
        return False
    for row, _ in rows:
        t.rows.append(row)
        t.indents.append(0)
    for r, kind in rules.items():
        cols = [c for c in range(1, t.ncols) if is_num(plain(t.rows[r][c]))]
        t.rules.setdefault(r, {}).update({c: kind for c in cols})
    return True


def typeset(t):
    """An HTML table laid out as typed text, for drawing it as an image: labels
    on the left, figures right-aligned, headings over their columns and a line
    of - or = under ruled figures."""
    def chars(toks):
        return [(ch, st) for x, st in strip_tokens(toks) for ch in x if st != 'br']
    def split(cs):   # a figure and the note marker that hangs to its right
        k = len(cs)
        while k and 'S' in cs[k - 1][1]:
            k -= 1
        return cs[:k], cs[k:]
    body = [[chars(c) for c in r] for r in t.rows]
    hang = [max(len(split(r[c])[1]) for r in body) if t.numeric[c] and body else 0 for c in range(t.ncols)]
    width = [max([len(split(r[c])[0]) + hang[c] + (2 * t.indents[k] if c == 0 else 0) for k, r in enumerate(body)] + [1])
             for c in range(t.ncols)]
    for row in t.header:   # a heading over one column is wrapped to it; no word is broken
        for toks, a, b in row:
            if a == b:
                width[a] = max([width[a]] + [len(w) for w in plain(toks).split()])
    x0 = [sum(width[:c]) + 3 * c for c in range(t.ncols)]
    total = x0[-1] + width[-1]
    lines = []

    def put(line, x, cs):
        line.extend([(' ', '')] * (x + len(cs) - len(line)))
        line[x:x + len(cs)] = cs
    for row in t.header:
        stacks = []
        for toks, a, b in row:
            span = x0[b] + width[b] - x0[a]
            words, out = plain(toks).split(), []
            for w in words:   # wrap, then centre each line over the span
                if out and len(out[-1]) + 1 + len(w) <= span:
                    out[-1] += ' ' + w
                else:
                    out.append(w)
            stacks.append([(x0[a] + max(0, (span - len(s)) // 2), [(ch, 'i') for ch in s]) for s in out])
        height = max([len(s) for s in stacks] + [0])
        for k in range(height):
            line = []
            for s in stacks:
                if k >= height - len(s):
                    put(line, *s[k - height + len(s)])
            lines.append(line)
    for r, row in enumerate(body):
        line = []
        for c, cs in enumerate(row):
            if cs:
                put(line, x0[c] + 2 * t.indents[r] if c == 0 else
                    x0[c] + width[c] - hang[c] - len(split(cs)[0]) if t.numeric[c] else x0[c], cs)
        lines.append(line)
        if t.rules.get(r):
            line = []
            for c, kind in t.rules[r].items():
                put(line, x0[c], [('-=' [kind - 1], '')] * width[c])
            lines.append(line)
    return [ln + [(' ', '')] * (total - len(ln)) for ln in lines]


def pre_table(lines):
    texts = [ltext(ln) for ln in lines]
    rule = [bool(re.fullmatch(r'\s*[-=][-= ]*', t)) for t in texts]
    # headings are set off in italics or underlined ('u')
    italic = [bool(t.strip()) and all('i' in st or 'u' in st for c, st in ln if c.strip())
              for t, ln in zip(texts, lines)]
    # dot leaders, after a space or straight after the label ("1967.........."),
    # or spaced (". . . ."), with a dot typed before them ("Company. ......")
    # unless it ends an abbreviation ("Inc.", "Pfd.")
    # or just two dots after the label, before the figures ("investees..   661")
    clean = [re.sub(r'(?<= )\.{2,}|\.{3,}|\.(?: \.){2,}|(?<=\w)\.(?= \.{2,})|(?<=\w)\.\.(?=\s{2,}\S)',
                    lambda m: '.' + ' ' * (len(m.group()) - 1) if m.group() in ('.', '..')
                    and re.search(r'\b[A-Za-z]{1,4}$', t[:m.start()]) else ' ' * len(m.group()), t) for t in texts]

    def segments(k):
        segs = []
        # a share count typed one space before the company name (and its note
        # letter: "434,550 (a) Affiliated ...") is a cell of its own
        for m in re.finditer(r'\d{1,3}(?:,\d{3})+(?= (?:\([a-z]\) +)?[A-Z])|\S+(?: \S+)*', clean[k]):
            chars = [(ch, st) for i, (ch, st) in enumerate(lines[k]) if m.start() <= i < m.end()]
            toks = strip_tokens(chars_tokens(chars))
            # a note mark after a figure, "29.7(2)", hangs out of the figure's column
            mark = re.search(r'\d((?:\(\w\))+)$', plain(toks))
            segs.append((m.start(), m.end() - (len(mark.group(1)) if mark and is_num(plain(toks)) else 0), toks))
        return tidy_segments(segs)

    def figures(k):   # a row of figures, not a row of years or column numbers heading the columns
        cells = [plain(s[2]).strip() for s in segments(k)]
        return not italic[k] and any(is_num(c) and re.search(r'\d', c) and not re.fullmatch(r'\(\d\)', c)
                                     for c in cells) and \
            not all(re.fullmatch(r'(19|20)\d\d(\(\d\))?\*?', c) for c in cells)
    # The header is what stands above the first row of figures and is set off as
    # a heading: in italics (the typed underlining), or by a rule or a blank line
    # below it; a unit caption ("(000s omitted)") under the rule is part of it.
    top = next((k for k in range(len(lines)) if figures(k)), len(lines))
    first_data = max([k + 1 for k in range(top) if italic[k] or rule[k] or not texts[k].strip()
                      or is_unit(texts[k])], default=0)
    if not first_data and top < len(lines):
        # nothing is set off: the header is what stands above the first line with
        # dot leaders or a figure in thousands
        first_data = next((k for k in range(top + 1) if re.search(r'\.{3,}|\d,\d{3}', texts[k])), top)

    # Underlining is a rule: under a heading, it is the rule below the
    # headings; under a figure, the rule below that figure (a subtotal
    # follows). Elsewhere it marks a title, in italics.
    def body(seg):
        a, b, toks = seg
        under = is_num(plain(toks)) and all('u' in st for x, st in toks if x.strip())
        return a, b, [(x, ''.join(sorted(set(st.replace('u', '' if under else 'i'))))) for x, st in toks], under
    rows = [k for k in range(first_data, len(lines)) if texts[k].strip() and not rule[k]]
    data = [[body(s) for s in segments(k)] for k in rows]
    frags = stacked([(a, b, k, [(x, st.replace('u', '')) for x, st in toks])
                     for k in range(first_data) if not rule[k] for a, b, toks in segments(k)],
                    [k for k in range(first_data) if rule[k]])
    # a heading typed at the table's left margin heads the first column, however
    # far it runs ("No. of Shares" over right-aligned share counts)
    margin = min((s[0] for r in data for s in r), default=0)
    frags = [(a, a + 1 if a <= margin + 2 else b, k, toks) for a, b, k, toks in frags]
    # Rules divide the headings into bands, each laid out on its own: what is
    # typed under a rule (the lower half of a heading, "Berkshire Share" under
    # "Net Earnings / After Tax"; a unit caption "(000s omitted)"; a column's
    # formula "(1)+(2)-(3)") is not joined to what stands above it. A band typed
    # on one line, or whose headings do not overlap, is a single row. A unit
    # caption typed alone below the headings, without a rule, is a row of its own.
    rule_lines = [r for r in range(first_data) if rule[r] and any(f[2] < r for f in frags)]
    band = lambda f: sum(r < f[2] for r in rule_lines)
    last = max((f[2] for f in frags), default=0)
    units = [f for f in frags if f[2] == last and sum(g[2] == last for g in frags) == 1
             and any(g[2] < last for g in frags) and is_unit(plain(f[3]))] if len({band(f) for f in frags}) == 1 else []
    t = assemble_table([[s[:3] for s in r] for r in data], [f for f in frags if f not in units],
                       gap=0, indent_unit=2, text_only=True)
    if units:
        t.head_rule = len(t.header) - 1
        t.header += header_rows(units, t.extents)
    elif len({band(f) for f in frags}) > 1:
        t.header = []
        for n in sorted({band(f) for f in frags}):
            t.header += one_row(header_rows([f for f in frags if band(f) == n], t.extents), t.ncols)
            if n < len(rule_lines):
                t.head_rule = len(t.header) - 1   # the rule under the headings: the last one
        if t.head_rule == len(t.header) - 1:
            t.head_rule = None
    # A line of dashes (or of equals signs, often under a total) under figures
    # is a rule below them: a subtotal or total follows.
    row_of = {rows[i]: r for r, src in enumerate(t.lines) for i in src}

    def ruled(r, a, b, kind):
        for c, (c0, c1) in enumerate(t.extents):
            if min(b, c1) - max(a, c0) > 0.5 * min(b - a, c1 - c0):
                t.rules.setdefault(r, {})[c] = max(kind, t.rules.get(r, {}).get(c, 0))
    for k in range(first_data, len(lines)):
        above = [j for j in rows if j < k and j in row_of]   # rows with cells (not a line of leaders only)
        if rule[k] and above:
            for m in re.finditer(r'[-=]+', texts[k]):
                ruled(row_of[above[-1]], m.start(), m.end(), 2 if '=' in m.group() else 1)
    for k, segs in zip(rows, data):
        for a, b, _, under in segs:
            if under:
                ruled(row_of[k], a, b, 1)
    # a year with a word on it ("1981 (Rev.)", "1983 (Estimated)") stays on one
    # line, as the plain years beside it do; so does a rate with a fraction ("9 1/4%")
    for r in t.rows:
        for c in range(t.ncols):
            if re.fullmatch(r'(19|20)\d\d \([\w.]+\)' if c == 0 else r'\d+ \d/\d%', plain(r[c]).strip()):
                r[c] = [(x.replace(' ', ' '), st) for x, st in r[c]]
    # a column of figures where one phrase stands in for some ("profit", "less
    # than zero") is aligned as figures; so are rates with a fraction ("9 1/4%")
    # and, beside the labels, years ("Year of Purchase")
    for c in range(t.ncols):
        cells = [plain(r[c]).strip() for r in t.rows if plain(r[c]).strip()]
        nums = [x for x in cells if is_num(x) and not YEAR_RE.match(x) or re.fullmatch(r'\d+\s\d/\d%', x)]
        if len(set(cells) - set(nums)) == 1 and len(nums) >= 2 or cells and len(nums) == len(cells):
            t.numeric[c] = True
        elif c and len(cells) >= 2 and all(re.fullmatch(r'(19|20)\d\d', x) for x in cells):
            t.numeric[c] = True
    # image source: the table exactly as typed, minus common indentation
    keep = list(lines)
    while keep and not ltext(keep[-1]).strip():
        keep.pop()
    lead = min(len(ltext(l)) - len(ltext(l).lstrip()) for l in keep if ltext(l).strip())
    t.raw = ('text', [[(ch, st.replace('u', 'i')) for ch, st in l[lead:]] for l in keep])
    t.typed = True   # see table_html and plain_text
    return t


def one_row(rows, n):
    """Header rows whose headings do not overlap, as a single row: they were
    typed on one line."""
    cells = sorted((c0, c1, toks) for row in rows for toks, c0, c1 in row if plain(toks).strip())
    if any(a[1] >= b[0] for a, b in zip(cells, cells[1:])):
        return rows
    row, c = [], 0
    for c0, c1, toks in cells:
        row += [([], k, k) for k in range(c, c0)] + [(toks, c0, c1)]
        c = c1 + 1
    return [row + [([], k, k) for k in range(c, n)]]


def stacked(frags, rules=()):
    """Join a typed column heading that runs over several lines ("No. of" /
    "Shares", "after Policy-" / "holder Dividends") into one fragment: a
    fragment and the nearest one below that overlaps it (short of a rule
    line), and nothing else, when one of them lies within the other (a date
    over one of two columns, "12/31/89" over "Market", heads both). A column
    number may stand a line above its heading: "(2)" / - / "Average Float"."""
    out = sorted(frags, key=lambda f: (f[2], f[0]))
    over = lambda f, g: min(f[1], g[1]) > max(f[0], g[0])
    within = lambda f, g: f[0] >= g[0] - 1 and f[1] <= g[1] + 1
    k = 0
    while k < len(out):
        a0, a1, line, toks = out[k]
        nxt = min((g[2] for g in out if g[2] > line and over(out[k], g)), default=None)
        if nxt is not None and any(line < r < nxt for r in rules):
            nxt = None
        below = [g for g in out if g[2] == nxt and over(out[k], g)]
        if len(below) == 1 and [f for f in out if f[2] == line and over(f, below[0])] == [out[k]] and \
                (within(out[k], below[0]) or within(below[0], out[k])):
            g = below[0]
            out[out.index(g)] = (g[0], g[1], g[2], join_lines([toks, g[3]]))   # placed by its last line
            del out[k]
        else:
            k += 1
    return out


def text_columns(rows):
    """Columns of a typed table without figures: the runs of character
    positions that some row's text covers."""
    cols = []
    for a, b in sorted((s[0], s[1]) for r in rows for s in r):
        if cols and a <= cols[-1][1] + 1:
            cols[-1][1] = max(cols[-1][1], b)
        else:
            cols.append([a, b])
    cells = [[join_frag([s[2] for s in r if min(s[1], b) > max(s[0], a)]) for a, b in cols] for r in rows]
    return [tuple(c) for c in cols], cells


def tidy_segments(segs):
    """A lone '$' belongs to the number after it; a lone '*'/'**' to the cell before it."""
    out = []
    for s in segs:
        txt = plain(s[2]).strip()
        if out and plain(out[-1][2]).strip() == '$':
            p = out.pop()
            s = (p[0], s[1], [('$', '')] + strip_tokens(s[2]))
        elif out and re.fullmatch(r'\*{1,3}', txt):
            p = out.pop()
            s = (p[0], s[1], p[2] + [(' ' + txt, '')])
        out.append(s)
    return out


def assemble_table(seg_rows, header_frags, gap, indent_unit, pos=None, rules=None, text_only=False):
    """Turn rows of (x0, x1, tokens) segments into a Table. A label-only line
    that does not end in ':' is the first half of a wrapped label. With the
    (top, base) of each line and the page's rules, PDF tables also get their
    subtotal/total rules and row grouping. text_only: a table without any
    figures is split into columns by the gaps between its text (typed tables)."""
    if text_only and not any(is_num(plain(s[2])) for r in seg_rows for s in r):
        cols, cells = text_columns([r for r in seg_rows if r])
        t = Table(header_rows(header_frags, cols), cells, len(cols))
        t.extents, t.lines = cols, [[k] for k, r in enumerate(seg_rows) if r]
        return t
    rows, leads, spans, src, carry = [], [], [], [], None   # src: the seg_rows each row is made of
    pos = pos or [(0, 0)] * len(seg_rows)
    for k, segs in enumerate(seg_rows):
        if not segs:
            continue
        lead, span, made = segs[0][0], pos[k], [k]
        if carry:
            if not is_num(plain(segs[0][2])):
                segs = [(segs[0][0], segs[0][1], join_frag([carry[1][0][2], segs[0][2]]))] + segs[1:]
                lead, span, made = carry[0], (carry[2][0], span[1]), carry[3] + made
            else:
                rows.append(carry[1])
                leads.append(carry[0])
                spans.append(carry[2])
                src.append(carry[3])
            carry = None
        numeric = any(is_num(plain(s[2])) for s in segs)
        if (not numeric and len(segs) == 1 and k < len(seg_rows) - 1
                and not plain(segs[0][2]).rstrip().endswith(':')):
            carry = (lead, segs, span, made)
            continue
        rows.append(segs)
        leads.append(lead)
        spans.append(span)
        src.append(made)
    if carry:
        rows.append(carry[1])
        leads.append(carry[0])
        spans.append(carry[2])
        src.append(carry[3])
    cols, cells = build_columns(rows, gap)
    text_leads = [l for r, l in zip(rows, leads) if not is_num(plain(r[0][2]))]
    base = min(text_leads, default=0)
    indents = [min(3, round((l - base) / indent_unit)) if not is_num(plain(r[0][2])) else 0
               for r, l in zip(rows, leads)]
    t = Table(header_rows(header_frags, cols), cells, len(cols), indents)
    t.extents, t.lines = cols, src
    if rules is not None:
        t.mark_layout(spans, cols, rules)
    return t


# --------------------------------------------------------------------------
# PDFs: Owner's Manual, 2006, 2008, 2014
# --------------------------------------------------------------------------

BULLET = '•'
MARKER_RE = re.compile(r'^(\*{1,3}|∗|†|‡)')   # ∗: the asterisk operator of the Symbol font
NUMNOTE_RE = re.compile(r'^\(\d\)')            # numbered notes, under tables only
SEP_RE = re.compile(r'^(\*\s*){3,}$')
LISTMARK_RE = re.compile(r'^\(?(\d{1,2}|[ivx]{1,5})[.)]$|^\([a-h]\)$')
DATE_RE = re.compile(r'^(January|February|March|April|May|June|July|August|September|October|'
                     r'November|December) (\d{1,2}, )?\d{4}$')
LETTERHEAD_RE = re.compile(r'^BERKSHIRE HATHAWAY INC\.?$')
FRACTIONS = {'1/2': '½', '1/4': '¼', '3/4': '¾', '1/3': '⅓', '2/3': '⅔', '1/8': '⅛'}
ABBREV_RE = re.compile(r'\b(Inc|Co|Corp|Cos|Ltd|Bros|Mfg|Jr|Sr)$')


# Characters that come through as the wrong code point, by font. Text in the
# Symbol font is read by its byte (0xBE, the horizontal line these letters use
# as a dash, reads as '¾') or as a private-use character, and its asterisk
# operator '∗' (2001-2) stands for an asterisk; IIISpecialChar draws
# its '‹' and 'Š' as bullets; a TimesNewRoman subset in 2001-2 has its own dashes.
GLYPHS = {'Symbol': {'∗': '*', '¾': '—', '\uf8e7': '—', '⎯': '—', '·': BULLET, 'â': '®', 'ã': '©', 'ä': '™'},
          'IIISpecialChar': {'‹': BULLET, 'Š': BULLET},
          'TimesNewRoman': {'\ue83a': '–', '―': '—'}}
MARK_WIDTHS = {'®': 0.79, '©': 0.79, '™': 0.89}   # in ems, as the Symbol font sets them
HEAVY_FONTS = ('FranklinGothic-Roman',)   # the 2023 tribute's emphasis, in a text of FranklinGotMdITC
WORD_GAP = 0.08   # a gap wider than this, in ems, separates two words


def font_name(fontname):
    return re.sub(r'^[A-Z]{6}\+', '', fontname)   # without the subset tag "ABCDEF+"


def pdf_glyphs(page):
    """Correct, in place, the page's characters that its fonts misreport."""
    for c in page.chars:
        font = font_name(c['fontname'])
        fix = next((m for f, m in GLYPHS.items() if font.startswith(f)), {})
        c['text'] = fix.get(c['text'], c['text']).replace('(cid:129)', BULLET)
        if c['x1'] - c['x0'] < 0.01 and c['text'] in MARK_WIDTHS:   # a mark the PDF gives no width:
            c['x1'] = c['x0'] + MARK_WIDTHS[c['text']] * c['size']      # its room is no word gap ("NetJets®)")
    return page


def pdf_word(w):
    font = font_name(w['fontname'])
    text = w['text'].replace('\u00a0', ' ')
    st = ('b' if 'Bold' in font or font in HEAVY_FONTS else '') + ('i' if re.search(r'Italic|Oblique|BoldIt', font) else '')
    return dict(text=text, x0=w['x0'], x1=w['x1'], top=w['top'], bottom=w['bottom'], size=w['size'], st=st)


def page_lines(page, body):
    """Words grouped into lines by baseline; small raised or lowered words
    become super/subscripts of the line they sit on."""
    words = [pdf_word(w) for w in pdf_glyphs(page).extract_words(x_tolerance_ratio=WORD_GAP, y_tolerance=2,
                                                                 extra_attrs=['fontname', 'size'])]
    words = [w for w in words if w['text'].strip()]
    for k in range(len(words) - 1, 0, -1):   # dot leaders stay on their word ("Corp.......")
        a, b = words[k - 1], words[k]
        if re.fullmatch(r'\.{3,}', b['text']) and a['st'] == b['st'] and abs(a['bottom'] - b['bottom']) < 0.5 and 0 <= b['x0'] - a['x1'] <= 1.5:
            words[k - 1] = dict(a, text=a['text'] + b['text'], x1=b['x1'])
            del words[k]
    lines = []
    for w in sorted((w for w in words if w['size'] >= 0.8 * body), key=lambda w: w['bottom']):
        if lines and w['bottom'] - lines[-1]['base'] <= 3.0:
            lines[-1]['words'].append(w)
        else:
            lines.append({'base': w['bottom'], 'words': [w]})
    for L in lines:   # the baseline most of the line's text sits on
        L['base'] = Counter(round(w['bottom'], 1) for w in L['words'] for _ in w['text']).most_common(1)[0][0]
    for w in (w for w in words if w['size'] < 0.8 * body):
        near = [L for L in lines if L['base'] - 1.2 * body <= w['bottom'] <= L['base'] + 0.5 * body]
        if not near:
            lines.append({'base': w['bottom'], 'words': [w]})
            continue
        L = min(near, key=lambda L: abs(L['base'] - w['bottom']))
        if w['text'] != BULLET:
            if w['bottom'] < L['base'] - 1.5:
                w['st'] += 'S'
            elif w['bottom'] > L['base'] + 0.8:
                w['st'] += 's'
        L['words'].append(w)
    for L in lines:
        L['words'].sort(key=lambda w: w['x0'])
        main = [w for w in L['words'] if not set('Ss') & set(w['st'])] or L['words']
        main = [w for w in main if w['size'] >= 0.8 * body] or main   # (tiny print runs inline)
        L['x0'], L['x1'] = L['words'][0]['x0'], L['words'][-1]['x1']
        L['top'] = min(w['top'] for w in main)
        L['size'] = Counter(round(w['size'], 1) for w in main for _ in w['text']).most_common(1)[0][0]
        L['text'] = ' '.join(w['text'] for w in L['words'])
    return sorted(lines, key=lambda L: L['base'])


def words_tokens(words):
    """Words of one line -> tokens. A space is inserted wherever the PDF leaves
    a gap; fractions set as a raised numerator, a slash and a denominator
    (1⁄2, or ¹/₈ with a plain slash) become single characters."""
    ws, k = [], 0
    while k < len(words):
        w = words[k]
        if (k + 2 < len(words) and words[k + 1]['text'] in '⁄/' and 'S' in w['st']
                and w['text'].isdigit() and words[k + 2]['text'].isdigit()):
            frac = f"{w['text']}/{words[k + 2]['text']}"
            w = dict(w, text=FRACTIONS.get(frac, frac.replace('/', '⁄')), x1=words[k + 2]['x1'],
                     st=w['st'].replace('S', ''), glue=bool(ws) and ws[-1]['text'][-1].isdigit() and w['x0'] - ws[-1]['x1'] < 3)
            k += 2
        ws.append(w)
        k += 1
    toks, prev = [], None
    ref = max(w['size'] for w in ws) if ws else 0
    for w in ws:   # words of tiny print among normal ones are small
        if w['size'] < 0.8 * ref and not set('Ss') & set(w['st']) and re.search(r'[A-Za-z]{2}', w['text']):
            w = dict(w, st=w['st'] + 'm')
        if prev is not None and w['x0'] - prev['x1'] > WORD_GAP * max(w['size'], prev['size']) and not w.get('glue'):
            toks.append((' ', space_style(prev['st'], w['st'])))
        toks.append((w['text'], w['st']))
        prev = w
    return merge(toks)


def has_leaders(line):
    run = best = 0
    for w in line['words']:
        if re.fullmatch(r'\.+', w['text']):
            run += len(w['text'])
            best = max(best, run)
        else:
            run = 0
        if re.search(r'\.{5,}$', w['text']):
            best = max(best, 5)
    return best >= 4


def pdf_segments(line, gap=9.0):
    """Split a table line into cells at wide gaps and at dot leaders."""
    segs, cur = [], []
    leaders = has_leaders(line)

    def flush():
        if cur:
            segs.append((cur[0]['x0'], cur[-1]['x1'], words_tokens(cur)))
            cur.clear()
    for w in line['words']:
        if re.fullmatch(r'\.+', w['text']) and leaders:
            flush()
            continue
        m = re.match(r'(.*?[^.])\.{3,}$', w['text'])
        if m:   # "Primary......" -> "Primary", but keep the period of "Inc."
            text = m.group(1) + ('.' if ABBREV_RE.search(m.group(1)) else '')
            w = dict(w, text=text, x1=w['x0'] + (w['x1'] - w['x0']) * len(text) / len(w['text']))
        if cur and (w['x0'] - cur[-1]['x1'] > gap or leaders and w['x0'] - cur[-1]['x1'] > 5 and len(cur) == 1
                    and is_num(cur[0]['text']) and not is_num(w['text'])):
            flush()   # (a row of a leadered table can start with a figure: "25,533,082 AbbVie Inc.")
        cur.append(w)
        if m:
            flush()
    flush()
    return tidy_segments(segs)


def is_row(line):
    if has_leaders(line):
        return True
    segs = pdf_segments(line)
    rest = [plain(s[2]) for s in segs[1:]]
    return len(segs) >= 2 and any(map(is_num, rest)) and all(is_num(t) or len(t.split()) <= 5 for t in rest)


def headerish(line, L, R):
    """Could this line be part of a table heading?"""
    t = line['text'].strip()
    if len(pdf_segments(line)) >= 2:
        return True
    if t.endswith(':') or len(t.split()) > 8 or all('b' in w['st'] for w in line['words']):
        return False
    if all('i' in w['st'] for w in line['words']):
        return True
    return line['x1'] - line['x0'] < 0.45 * (R - L) and line['x0'] > L + 45


def starts_item(chunk, k, R=None):
    """Is line k of the chunk the start of a bulleted or numbered item? Not
    when the line above starts at the same place and runs to the right margin
    (R): that is a running paragraph whose line happens to start with '(2)'."""
    ws = chunk[k]['words']
    if ws[0]['text'] == BULLET:
        return len(ws) > 1   # (a bullet alone on its line is left as it stands)
    if len(ws) < 2 or not LISTMARK_RE.match(ws[0]['text']):
        return False
    if R and k > 0 and abs(chunk[k - 1]['x0'] - chunk[k]['x0']) < 2 and chunk[k - 1]['x1'] >= R - 3:
        return False
    hanging = k + 1 < len(chunk) and abs(chunk[k + 1]['x0'] - ws[1]['x0']) < 3
    return ws[1]['x0'] - ws[0]['x1'] >= 4 or hanging


def doc_layout(pages, body):
    """Left margin (document-wide), right margin (per page) and the vertical
    gap that separates paragraphs."""
    rights = []
    for lines in pages:
        xs = Counter(round(L['x1']) for L in lines if abs(L['size'] - body) < 0.6
                     and len(L['words']) >= 8 and not has_leaders(L))
        rights.append(xs.most_common(1)[0][0] if xs else None)
    default_r = Counter(r for r in rights if r).most_common(1)[0][0]
    rights = [r or default_r for r in rights]
    full = Counter(round(L['x0']) for lines, r in zip(pages, rights) for L in lines
                   if L['x1'] >= r - 3 and abs(L['size'] - body) < 0.6)
    left = min(x for x, n in full.items() if n >= 0.1 * sum(full.values()))
    gaps = Counter(round((b['top'] - a['base']) * 2) / 2 for lines in pages for a, b in zip(lines, lines[1:])
                   if abs(a['size'] - body) < 0.6 and abs(b['size'] - body) < 0.6 and b['top'] > a['base'])
    return left, rights, gaps.most_common(1)[0][0] + 2.0


def strip_furniture(pages, heights):
    """Drop page numbers and running headers/footers."""
    for lines, h in zip(pages, heights):
        lines[:] = [L for L in lines if not (re.fullmatch(r'\d{1,3}', L['text'].strip())
                                             and (L['top'] > 0.85 * h or L['base'] < 0.08 * h))]
    for pos in (0, -1):
        keyed = Counter(re.sub(r'\d+', '#', lines[pos]['text']) for lines in pages if lines)
        for lines in pages:
            if lines and len(pages) >= 4 and keyed[re.sub(r'\d+', '#', lines[pos]['text'])] >= 3:
                lines.pop(pos)


def chunks_of(lines, thr):
    """Split a page into runs of lines without a paragraph-sized gap between
    them; a '* * *' separator is always a chunk of its own."""
    chunks = []
    for L in lines:
        sep = SEP_RE.match(L['text'])
        if (chunks and not sep and not SEP_RE.match(chunks[-1][-1]['text'])
                and L['top'] - chunks[-1][-1]['base'] <= thr and abs(L['size'] - chunks[-1][-1]['size']) < 0.6):
            chunks[-1].append(L)
        else:
            chunks.append([L])
    return chunks


def page_items(chunks, L, R, rules=()):
    """Classify a page's chunks and group table headings, rows and notes."""
    kinds = []
    for c in chunks:
        rows = [is_row(l) for l in c]
        if all(SEP_RE.match(l['text']) for l in c):
            kinds.append('sep')
        elif MARKER_RE.match(c[0]['text']):
            kinds.append('note')
        elif sum(rows) >= 2 and 2 * sum(rows) >= len(c) or \
                sum(rows) >= 1 and all(r or headerish(l, L, R) for r, l in zip(rows, c)) or text_grid(c):
            kinds.append('table')
        else:
            kinds.append('text')
    if len(chunks) >= 2 and kinds[-1] == 'text' and any(
            chunks[-2][-1]['base'] < t and b < chunks[-1][0]['top'] and b - t < 2
            and 60 <= x1 - x0 < 0.5 * (R - L) and abs(x0 - L) < 15 for x0, t, x1, b in rules):
        kinds[-1] = 'note'   # below the short rule that sets off footnotes, even without a marker
    chunks = list(chunks)
    for i in range(len(chunks) - 2, -1, -1):
        # a sentence introducing a table ("...by decade:") can share its chunk
        # with the table's column headings
        c, k = chunks[i], len(chunks[i])
        while k > 1 and headerish(c[k - 1], L, R) and not is_row(c[k - 1]):
            k -= 1
        if kinds[i] == 'text' and kinds[i + 1] == 'table' and k < len(c) and c[k - 1]['text'].rstrip().endswith(':'):
            chunks[i:i + 1] = [c[:k], c[k:]]
            kinds[i:i + 1] = ['text', 'text']
    for i in range(len(chunks) - 2, -1, -1):
        if (kinds[i] in ('text', 'table') and kinds[i + 1] in ('table', 'thead')
                and all(headerish(l, L, R) and not (kinds[i] == 'table' and data_row(l)) for l in chunks[i])
                and chunks[i + 1][0]['top'] - chunks[i][-1]['base'] < 30):
            kinds[i] = 'thead'
    items, i = [], 0
    while i < len(chunks):
        if kinds[i] not in ('thead', 'table'):
            items.append((kinds[i], chunks[i]))
            i += 1
            continue
        head, rows, notes = [], [], []
        while i < len(chunks) and kinds[i] == 'thead':
            head += chunks[i]
            i += 1
        while i < len(chunks) and kinds[i] == 'table' and (not rows or chunks[i][0]['top'] - rows[-1]['base'] < 30):
            rows += chunks[i]
            i += 1
        if rows and i < len(chunks) and kinds[i] == 'text' and len(chunks[i]) == 1:
            # a last row set off by space, with words after its figure ("22,762 (yearend)")
            l, segs, last = chunks[i][0], pdf_segments(chunks[i][0]), pdf_segments(rows[-1])
            if (l['top'] - rows[-1]['base'] < 30 and abs(l['x0'] - rows[-1]['x0']) < 3
                    and len(segs) == len(last) >= 2 and is_num(plain(segs[0][2]))):
                rows.append(l)
                i += 1
        while i < len(chunks) and kinds[i] == 'note' and chunks[i][0]['top'] - (notes or rows or head)[-1]['base'] < 30:
            notes += chunks[i]
            i += 1
        cited = ' '.join(l['text'] for l in head + rows)
        while (i < len(chunks) and kinds[i] == 'text' and chunks[i][0]['top'] - (notes or rows or head)[-1]['base'] < 30
               and NUMNOTE_RE.match(chunks[i][0]['text'])
               and NUMNOTE_RE.match(chunks[i][0]['text']).group() in cited):
            notes += chunks[i]   # numbered notes "(1) Includes ..." to marks in the table
            i += 1
        lines = head + rows
        intro = []   # a sentence introducing the table can share its chunk
        while lines and not is_row(lines[0]) and not headerish(lines[0], L, R):
            intro.append(lines.pop(0))
        if intro:
            items.append(('text', intro))
        tail = []    # so can notes ("* Includes ...") right below it
        while lines and MARKER_RE.match(lines[-1]['text']) and not SEP_RE.match(lines[-1]['text']):
            tail.insert(0, lines.pop())
        while lines and tail and not MARKER_RE.match(tail[0]['text']):
            tail.insert(0, lines.pop())   # a note's own continuation lines
        notes = tail + notes
        while (notes and i < len(chunks) and kinds[i] == 'text' and chunks[i][0]['top'] - notes[-1]['base'] < 25
               and all(abs(l['x0'] - notes[-1]['x0']) < 2 for l in chunks[i])
               and not all('b' in w['st'] for w in chunks[i][0]['words'])
               and re.search(r'[.!?][)”"]?$', chunks[i][-1]['text'].strip())):
            notes += chunks[i]   # a note's further paragraph, its first line set as the note's are
            i += 1
        if any(map(is_row, lines)) or text_grid(rows):
            items.append(('table', lines, notes))
        elif lines:
            items.append(('text', lines))
    return items


def data_row(l):
    """Leaders or real figures; '(1)', years and italic captions are headings."""
    if has_leaders(l):
        return True
    if all('i' in w['st'] or 'b' in w['st'] for w in l['words']):
        return False
    return any(is_num(t) and not re.fullmatch(r'\(\d\)(-\(\d\))?|(19|20)\d\d\*{0,3}', t)
               for t in (plain(s[2]).strip() for s in pdf_segments(l)))


def text_grid(lines):
    """Three or more lines split into the same columns of words, each column
    aligned on one edge: a table without figures (companies and their CEOs)."""
    segs = [pdf_segments(l) for l in lines]
    if len(segs) < 3 or len(segs[0]) < 2 or any(len(s) != len(segs[0]) for s in segs):
        return False
    if all(re.fullmatch(BULLET + r'|' + LISTMARK_RE.pattern, plain(s[0][2]).strip()) for s in segs):
        return False   # a tight list of one-line items, bullet or number set apart from the text
    return all(min(max(s[j][e] for s in segs) - min(s[j][e] for s in segs) for e in (0, 1)) <= 6
               for j in range(len(segs[0])))


def pdf_table(lines, rules=()):
    styled = lambda l: all('i' in w['st'] or 'b' in w['st'] for w in l['words'])
    first = next((k for k, l in enumerate(lines) if data_row(l)), None)
    if first is None:   # no figures: the heading is the italic or bold lines on top
        first = next((k for k, l in enumerate(lines) if not styled(l)), 0)
    head, rows = lines[:first], lines[first:]
    frags = [(a, b, l['top'], toks) for l in head for a, b, toks in pdf_segments(l, gap=8)]
    pos = [(l['top'], l['base']) for l in rows]
    if not any(map(is_row, rows)) and text_grid(rows):
        # columns of words: one cell per segment (build_columns places text by figures)
        segs = [pdf_segments(l) for l in rows]
        cols = [(min(s[j][0] for s in segs), max(s[j][1] for s in segs)) for j in range(len(segs[0]))]
        t = Table(header_rows(frags, cols), [[s[2] for s in r] for r in segs], len(cols))
        t.mark_layout(pos, cols, list(rules))
        return t
    return assemble_table([pdf_segments(l) for l in rows], frags, gap=2, indent_unit=6,
                          pos=pos, rules=list(rules))


def join_split_tables(blocks, notes):
    """A table continued on the next page under its title and column headings
    repeated (h2, table, [note], h2, table) becomes one table under one title."""
    k = 0
    while k < len(blocks):
        b = blocks[k]
        if b['t'] == 'h2' and k + 1 < len(blocks) and blocks[k + 1]['t'] == 'table':
            t1 = blocks[k + 1]['table']
            for j in range(k + 2, min(k + 5, len(blocks) - 1)):
                h, nb = blocks[j], blocks[j + 1]
                if h['t'] == 'h2' and nb['t'] == 'table':
                    t2 = nb['table']
                    if (plain(h['tok']) == plain(b['tok']) and t2.ncols == t1.ncols
                            and [[plain(c[0]) for c in r] for r in t2.header] == [[plain(c[0]) for c in r] for r in t1.header]
                            and not t1.wide and not t2.wide):
                        off = len(t1.rows)
                        t1.rules.update({r + off: v for r, v in t2.rules.items()})
                        t1.gaps |= {r + off for r in t2.gaps}
                        t1.rows += t2.rows
                        t1.indents += t2.indents
                        t1.numeric = [a or b for a, b in zip(t1.numeric, t2.numeric)]
                        if t1.wide:   # now an image: drawn from both parts, not cropped from the first page
                            t1.raw = ('text', typeset(t1))
                        blocks[k + 1]['pages'] |= nb['pages']
                        # the repeated title and headings, for the completeness check
                        blocks[k + 1]['dropped'] = blocks[k + 1].get('dropped', '') + ' ' + plain(h['tok']) + \
                            ' ' + ' '.join(plain(c[0]) for r in t2.header for c in r)
                        for n in notes:
                            if n['scope'] is nb:
                                n['scope'] = blocks[k + 1]
                        del blocks[j:j + 2]   # a note between the two parts now follows the table
                    break
                if h['t'] != 'p':
                    break
        k += 1
    return blocks


def table_ink(tlines, rules):
    """The x extents of a table's words, without dot leaders, and of its
    vertical rules: what an image of it may not lose."""
    ink = []
    for l in tlines:
        for w in l['words']:
            m = re.match(r'(.*?[^.])\.{3,}$', w['text'])
            if m:
                ink.append((w['x0'], w['x0'] + (w['x1'] - w['x0']) * len(m.group(1)) / len(w['text'])))
            elif not re.fullmatch(r'\.+', w['text']) or not has_leaders(l):
                ink.append((w['x0'], w['x1']))
    top, bot = min(l['top'] for l in tlines), max(l['base'] for l in tlines)
    ink += [(x0, x1) for x0, t, x1, b in rules if x1 - x0 < 2.5 and b > top and t < bot]
    return ink


def crop_box(tlines, page, rules, height):
    """Where a table sits on its page: its text and ruling lines, but never
    the text just above or below it (an introducing sentence, its notes)."""
    x0, x1 = min(l['x0'] for l in tlines), max(l['x1'] for l in tlines)
    top, bot = min(l['top'] for l in tlines), max(l['base'] for l in tlines)
    for gx0, gtop, gx1, gbot in rules:
        if top - 8 <= gtop and gbot <= bot + 8 and gx1 > x0 and gx0 < x1:
            x0, top, x1, bot = min(x0, gx0), min(top, gtop), max(x1, gx1), max(bot, gbot)
    inside = set(map(id, tlines))
    above = max((l['base'] for l in page if id(l) not in inside and l['base'] <= tlines[0]['top'] + 1), default=0)
    below = min((l['top'] for l in page if id(l) not in inside and l['top'] >= tlines[-1]['base'] - 1),
                default=height)
    return x0 - 6, max(top - 5, above + 0.5), x1 + 6, min(bot + 5, below - 0.5)


def note_items(lines, scope, R):
    left, right, cx = [], [], None
    for l in lines:   # numbered notes set in two columns: the left column first
        ws = l['words']
        k = next((k for k in range(1, len(ws)) if NUMNOTE_RE.fullmatch(ws[k]['text'])
                  and ws[k]['x0'] - ws[k - 1]['x1'] > 9), None)
        if not (k and NUMNOTE_RE.fullmatch(ws[0]['text'])):
            k = None
            if cx is not None:   # a note's next line, in one column or both
                k = next((k for k in range(len(ws)) if ws[k]['x0'] >= cx - 3
                          and (k == 0 or ws[k]['x0'] - ws[k - 1]['x1'] > 9)), None)
        if k == 0:
            right.append(l)
            continue
        if k:
            cx = ws[k]['x0'] if cx is None else cx
            right.append(dict(l, words=ws[k:], x0=ws[k]['x0']))
            l = dict(l, words=ws[:k], x1=ws[k - 1]['x1'])
        left.append(l)
    notes = []
    for l in left + right:
        m = MARKER_RE.match(l['words'][0]['text']) or NUMNOTE_RE.fullmatch(l['words'][0]['text'])
        if m:
            w0 = l['words'][0]
            rest = w0['text'][len(m.group()):]
            words = ([dict(w0, text=rest)] if rest else []) + l['words'][1:]
            notes.append({'marker': m.group(), 'scope': scope, 'lines': [dict(l, words=words)]})
        elif notes:
            notes[-1]['lines'].append(l)
        else:   # a note without a marker
            notes.append({'marker': '', 'scope': scope, 'lines': [l]})
    for n in notes:   # keep the note's own line breaks where a line stops short
        tok, run = [], []
        for k, l in enumerate(n['lines']):
            run.append(words_tokens(l['words']))
            if k + 1 < len(n['lines']) and l['x1'] < R - 60:
                tok += join_lines(run) + [('\n', 'br')]
                run = []
        n['tok'] = strip_tokens(tok + join_lines(run))
        del n['lines']
    return notes


def pdf_photos(path):
    """Per page, (top, index) of each embedded image big enough to be a
    photograph (rules and specks are drawn otherwise or are tiny)."""
    out = []
    doc = pdfium.PdfDocument(path)
    for pno in range(len(doc)):
        page = doc[pno]
        h, found = page.get_height(), []
        for k, obj in enumerate(page.get_objects(filter=[pdfium_c.FPDF_PAGEOBJ_IMAGE])):
            x0, y0, x1, y1 = obj.get_bounds()
            if x1 - x0 >= 36 and y1 - y0 >= 36:   # at least half an inch each way
                found.append((h - y1, k))
        out.append(found)
        page.close()
    doc.close()
    return out


def photo_bytes(path, pno, k):
    """An embedded photograph at its own resolution, as an RGB JPEG: print
    PDFs carry CMYK JPEGs, which many e-readers cannot show."""
    doc = pdfium.PdfDocument(path)
    page = doc[pno]
    obj = list(page.get_objects(filter=[pdfium_c.FPDF_PAGEOBJ_IMAGE]))[k]
    img = obj.get_bitmap(render=False).to_pil().convert('RGB')
    page.close()
    doc.close()
    buf = io.BytesIO()
    img.save(buf, 'JPEG', quality=90, optimize=True)
    return buf.getvalue()


def parse_pdf(path):
    with pdfplumber.open(path) as pdf:
        body = Counter(round(c['size'], 1) for p in pdf.pages for c in p.chars).most_common(1)[0][0]
        pages = [page_lines(p, body) for p in pdf.pages]
        heights = [p.height for p in pdf.pages]
        rules = [[(o['x0'], o['top'], o['x1'], o['bottom']) for o in p.lines + p.rects] for p in pdf.pages]
    strip_furniture(pages, heights)
    L, rights, thr = doc_layout(pages, body)
    pics = pdf_photos(path)
    blocks, notes, footers = [], [], []

    def text_block(chunk, pno, R):
        """A chunk of prose lines -> paragraphs, list items, headings, signatures."""
        t = ' '.join(l['text'] for l in chunk).strip()
        center = (L + R) / 2
        one = len(chunk) == 1
        x0, x1 = min(l['x0'] for l in chunk), max(l['x1'] for l in chunk)
        centered = abs((x0 + x1) / 2 - center) < 20 and x1 - x0 < 0.8 * (R - L)
        bold = all('b' in w['st'] or not re.search(r'\w', w['text']) for l in chunk for w in l['words'])
        caps = t.upper() == t and re.search(r'[A-Z]{3}', t)
        small = 'small' if chunk[0]['size'] < body - 0.4 else ''
        if one and LETTERHEAD_RE.match(t):
            return [{'t': 'p', 'cls': 'center', 'lines': chunk, 'pages': {pno}}]
        italic = all('i' in w['st'] or not re.search(r'\w', w['text']) for l in chunk for w in l['words'])
        heading = one and len(t) <= 80 and not t.endswith(':') and not t.endswith('.')
        # italic at the margin: a sub-heading under a bold one; bold italic ranks
        # between the two (2025: "Equity Investments" above "Pilot")
        if heading and italic and x0 < L + 5 and not small:
            return [{'t': 'h2', 'level': 3 if bold else 4, 'cls': '', 'lines': chunk, 'pages': {pno}}]
        if heading and (bold or caps or chunk[0]['size'] >= 1.4 * body):   # (or set in display type)
            return [{'t': 'h2', 'cls': 'center' if centered and x0 > L + 20 else '', 'lines': chunk, 'pages': {pno}}]
        right = L + 0.4 * (R - L)

        def sig_line(l):
            segs = pdf_segments(l, 30)
            first = plain(segs[0][2]).strip()
            return l['x0'] > right or (DATE_RE.match(first) and (len(segs) == 1 or segs[1][0] > right))
        if len(chunk) <= 4 and all(map(sig_line, chunk)) and any(l['x1'] > right + 40 for l in chunk) and \
                not (centered and t.startswith('(')):   # a centred '(End of commercial)' is no signature
            date, names = [], []
            for l in chunk:
                segs = pdf_segments(l, 30)
                if l['x0'] <= right:
                    date.append(plain(segs[0][2]))
                    segs = segs[1:]
                names += [plain(s[2]) for s in segs]
            return [{'t': 'sig', 'date': ' '.join(date), 'lines': names}]
        # the date at the left, the name further right and the title under the name
        segs = pdf_segments(chunk[0], 30)
        if (len(chunk) <= 4 and len(segs) == 2 and DATE_RE.match(plain(segs[0][2]).strip())
                and segs[1][0] > L + 0.3 * (R - L) and all(abs(l['x0'] - segs[1][0]) < 3 for l in chunk[1:])):
            return [{'t': 'sig', 'date': plain(segs[0][2]), 'lines': [plain(segs[1][2])] + [l['text'] for l in chunk[1:]]}]
        # or name, title and date in short lines at the left margin
        if 2 <= len(chunk) <= 4 and DATE_RE.match(chunk[-1]['text']) and \
                all(l['x1'] - l['x0'] < 0.4 * (R - L) and l['text'][:1].isupper() for l in chunk):
            return [{'t': 'sig', 'date': '', 'lines': [l['text'] for l in chunk]}]
        # (a short line that starts at the paragraph indent is a paragraph, even if
        # it happens to end where a centred line would)
        if centered and len(chunk) <= 3 and x0 > L + 50:
            return [{'t': 'p', 'cls': 'center', 'lines': chunk, 'pages': {pno}, 'br': True}]
        out = []
        paras = [[0]]
        for k in range(1, len(chunk)):
            prev, l = chunk[k - 1], chunk[k]
            hangs = len(prev['words']) > 1 and prev['words'][0]['text'].endswith(':') and \
                abs(l['x0'] - prev['words'][1]['x0']) < 3   # "Broker: Yes, ..." and a line under "Yes"
            if starts_item(chunk, k, R) or (l['x0'] > prev['x0'] + 12 and prev['x1'] < R - 25
                                         and not starts_item(chunk, k - 1, R) and not hangs) or (
                    l['text'].startswith('—') and prev['x1'] < R - 25) or (   # a quotation's attribution
                    k >= 2 and l['x0'] > L + 8 and abs(l['x0'] - prev['x0']) < 2 and abs(chunk[k - 2]['x0'] - prev['x0']) < 2
                    and prev['x1'] < R - 25 and chunk[k - 2]['x1'] >= R - 3):   # block-indented paragraphs
                paras.append([k])
            else:
                paras[-1].append(k)
        for idx in paras:
            ls = [chunk[k] for k in idx]
            if starts_item(chunk, idx[0], R):
                first = ls[0]
                mark = first['words'][0]['text']
                ls = [dict(first, words=first['words'][1:], x0=first['words'][1]['x0'])] + ls[1:]
                out.append({'t': 'li', 'marker': mark, 'paras': [ls], 'indent': ls[0]['x0'], 'pages': {pno},
                            'mx': first['x0'], 'R': R})
                continue
            lt = ls[0]['text'].strip()
            if len(ls) == 1 and len(paras) > 1 and len(lt) <= 80 and not lt.endswith(('.', ':')) and \
                    all('b' in w['st'] or not re.search(r'\w', w['text']) for w in ls[0]['words']):
                mid = (ls[0]['x0'] + ls[0]['x1']) / 2   # a bold title under a bold note
                out.append({'t': 'h2', 'cls': 'center' if abs(mid - center) < 20 and ls[0]['x0'] > L + 20 else '',
                            'lines': ls, 'pages': {pno}})
                continue
            hanging = len(ls) > 1 and ls[0]['words'][0]['text'].endswith(':') and ls[1]['x0'] > ls[0]['x0'] + 12
            indented = ls[0]['x0'] > (ls[1]['x0'] if len(ls) > 1 and not hanging else L) + 8
            out.append({'t': 'p', 'cls': ' '.join(c for c in ('' if indented else 'noindent', small) if c),
                        'lines': ls, 'pages': {pno}, 'x0': min(l['x0'] for l in ls[1:] or ls)})
            # A quotation is set off by indenting every line, or is followed by
            # an attribution ("— 1967 Annual Report"). Verse keeps its lines.
            xs = [l['x0'] for l in ls]
            if not small and (len(ls) >= 2 and min(xs) >= L + 20 and max(xs) - min(xs) < 3 or
                              ls[0]['text'].startswith('—') and len(out) > 1 and 'quote' in out[-2]['cls']):
                out[-1]['cls'] = 'quote'
            elif not small and len(paras) > 1 and idx is not paras[-1] and \
                    chunk[paras[paras.index(idx) + 1][0]]['text'].startswith('—') and min(xs) >= L + 20:
                out[-1]['cls'] = 'quote'
            ends = [l['x1'] for l in ls[:-1]]
            if out[-1]['cls'] == 'quote' and len(ls) >= 3 and sum(x > max(ends) - 3 for x in ends) <= 1:
                out[-1]['br'] = True
        return out

    for pno, lines in enumerate(pages):
        R = rights[pno]
        items = page_items(chunks_of(lines, thr), L, R, rules[pno])
        # photographs go where they are on the page: before the first item below them
        flow = sorted([(min(l['top'] for l in it[1]), 1, n) for n, it in enumerate(items)] +
                      [(top, 0, k) for top, k in pics[pno]])
        for _, is_item, n in flow:
            if not is_item:
                blocks.append({'t': 'img', 'src': (path, pno, n), 'page': pno})
                continue
            item = items[n]
            kind = item[0]
            if kind == 'sep':
                blocks.append({'t': 'sep'})
            elif kind == 'note' and not MARKER_RE.match(item[1][0]['text']):
                # a note without a marker, under the footnote rule: placed below
                footers.append({'t': 'p', 'cls': 'tnote', 'lines': item[1], 'pages': {pno}})
            elif kind == 'note':
                notes += note_items(item[1], ('page', pno), R)
            elif kind == 'table':
                _, tlines, tnotes = item
                b = {'t': 'table', 'table': pdf_table(tlines, rules[pno]), 'pages': {pno}}
                b['table'].raw = ('pdf', path, pno, crop_box(tlines, lines, rules[pno], heights[pno]),
                                  table_ink(tlines, rules[pno]))
                blocks.append(b)
                notes += note_items(tnotes, b, R)
            else:
                new = text_block(item[1], pno, R)
                # (a photograph does not interrupt a paragraph)
                last = next((b for b in reversed(blocks) if b['t'] != 'img'), None)
                for b in new:
                    # a paragraph cut by the page break continues on this page
                    if (n == 0 and b is new[0] and b['t'] == 'p' and last and last['t'] in ('p', 'li')
                            and last.get('open') and ('noindent' in b['cls'] or b['cls'] == 'quote')):
                        target = last['lines'] if last['t'] == 'p' else last['paras'][-1]
                        target += b['lines']
                        last['pages'].add(pno)
                        continue
                    # an indented paragraph right after a list item belongs to that item;
                    # indented well beyond the item's text, it is a quotation
                    x0 = min(b.get('x0', 0), b['lines'][0]['x0']) if b['t'] == 'p' else 0
                    item = next((m for m in reversed(blocks) if m['t'] == 'li'), None)
                    x0 += item['R'] - R if item else 0   # (a page can sit a little left or right)
                    # ...also after a centred line or a '* * *' inside the item, when the
                    # text then resumes at the item's (indented) margin
                    k = len(blocks)
                    while k > 1 and (blocks[k - 1]['t'] == 'sep' or
                                     blocks[k - 1]['t'] == 'p' and blocks[k - 1].get('cls') == 'center'):
                        k -= 1
                    if (b['t'] == 'p' and k < len(blocks) and blocks[k - 1]['t'] == 'li'
                            and blocks[k - 1]['indent'] > L + 12 and x0 >= blocks[k - 1]['indent'] - 4):
                        for m in blocks[k:]:
                            blocks[k - 1]['paras'].append(m.get('lines', []))
                            kind = 'seps' if m['t'] == 'sep' else 'centers'
                            blocks[k - 1].setdefault(kind, set()).add(len(blocks[k - 1]['paras']) - 1)
                        del blocks[k:]
                    # (not a one-line paragraph that introduces what follows: "Now to some good news:",
                    # or that a table follows directly: "Below we show the record of ...")
                    intro = b['t'] == 'p' and len(b['lines']) == 1 and (b['lines'][0]['text'].rstrip().endswith(':') or (
                        b is new[-1] and n + 1 < len(items) and items[n + 1][0] == 'table'))
                    if b['t'] == 'p' and blocks and blocks[-1]['t'] == 'li' and x0 >= blocks[-1]['indent'] - 4 \
                            and not intro:
                        blocks[-1]['paras'].append(b['lines'])
                        if x0 >= blocks[-1]['indent'] + 20:
                            blocks[-1].setdefault('quotes', set()).add(len(blocks[-1]['paras']) - 1)
                        blocks[-1]['pages'].add(pno)
                        continue
                    # a one-line paragraph set like the quotation above it, or its
                    # attribution, continues it
                    if (b['t'] == 'p' and len(b['lines']) == 1 and blocks and blocks[-1]['t'] == 'p'
                            and blocks[-1]['cls'] == 'quote' and (abs(x0 - blocks[-1]['x0']) < 2 or
                                                                  b['lines'][0]['text'].startswith('—'))):
                        b['cls'] = 'quote'
                    if b['t'] == 'p' and b['cls'] == 'quote' and blocks and blocks[-1]['t'] == 'table':
                        b['cls'] = 'noindent'   # an indented note under a table is no quotation
                        b.pop('br', None)
                    if b['t'] == 'sig' and blocks and blocks[-1]['t'] == 'p' and not b['date'] and \
                            len(blocks[-1]['lines']) == 1 and DATE_RE.match(blocks[-1]['lines'][0]['text']):
                        b['date'] = blocks.pop()['lines'][0]['text']
                    if b['t'] == 'sig' and blocks and blocks[-1]['t'] == 'sig':   # "Sincerely," + name
                        blocks[-1]['lines'] += b['lines']
                        continue
                    blocks.append(b)
        # Does the page end in the middle of a paragraph? Only then is its last
        # line justified, i.e. flush with the right margin.
        for b in blocks:
            b.pop('open', None)
        text = [b for b in blocks if b['t'] != 'img']
        if text and text[-1]['t'] in ('p', 'li'):
            ls = text[-1]['lines'] if text[-1]['t'] == 'p' else text[-1]['paras'][-1]
            last_line, said = ls[-1], ' '.join(l['text'] for l in ls)
            # (some pages set their last line a few points short: then it must
            # also end mid-sentence, or inside an open parenthesis)
            text[-1]['open'] = last_line['x1'] >= R - 1.0 or last_line['text'].endswith('-') or (
                last_line['x1'] >= R - 6 and (not re.search(r'[.!?:;]\W*$', last_line['text'])
                                              or said.count('(') > said.count(')')))

    for f in footers:   # after the paragraph on its page that points to it ("listed below"), or the page's last
        pno = min(f['pages'])
        on = [k for k, b in enumerate(blocks) if pno in b.get('pages', ())]
        said = lambda b: ' '.join(l['text'] for ls in ([b['lines']] if b['t'] == 'p' else b.get('paras', [])) for l in ls)
        at = next((k for k in on if blocks[k]['t'] in ('p', 'li') and re.search(r'\bbelow\b', said(blocks[k]))), on[-1] if on else len(blocks) - 1)
        blocks.insert(at + 1, f)
    if not any(b.get('level') == 3 for b in blocks):   # italic alone is the next level down
        for b in blocks:
            if b.get('level') == 4:
                b['level'] = 3
    stack = []   # nesting of list items, from the marker positions
    for b in blocks:
        if b['t'] != 'li':
            stack = []
            continue
        while stack and stack[-1] > b['mx'] + 8:
            stack.pop()
        if not stack or b['mx'] > stack[-1] + 8:
            stack.append(b['mx'])
        b['level'] = len(stack) - 1
    for b in blocks:   # lines -> tokens
        b.pop('open', None)
        if b['t'] in ('p', 'h2'):
            if b.pop('br', False):
                tok = []
                for l in b.pop('lines'):
                    if tok:
                        tok.append(('\n', 'br'))
                    tok += strip_tokens(words_tokens(l['words']))
                b['tok'] = tok
            else:
                b['tok'] = join_lines([words_tokens(l['words']) for l in b.pop('lines')])
            if b['t'] == 'h2':
                b['tok'] = restyle(b['tok'], 'b')
        elif b['t'] == 'li':
            b['paras'] = [join_lines([words_tokens(l['words']) for l in ls]) for ls in b['paras']]
    return join_split_tables(blocks, notes), notes


# --------------------------------------------------------------------------
# Footnotes: link each note to its marker(s) in the text
# --------------------------------------------------------------------------

def link_marker(tokens, marker, fid, refs, lead=False):
    """Turn occurrences of `marker` attached to text into note references
    (lead: also one that begins the text, "(a) Affiliated ..." in a table)."""
    out, found = [], 0
    pat = re.compile(r'(?<![*\s])\s?' + re.escape(marker) + r'(?!\*)')
    for t, st in tokens:
        if st.startswith('R:') or st == 'br':
            out.append((t, st))
            continue
        pos = 0
        for m in pat.finditer(t):
            if m.start() == 0 and not out and not lead:
                continue
            refs.append(fid)
            out.append((t[pos:m.start() + len(m.group()) - len(marker)], st))
            out.append((marker, f'R:{fid}:{len(refs)}' + (':S' if 'S' in st else '')))   # (raised in the source)
            pos = m.end()
            found += 1
        out.append((t[pos:], st))
    return merge(out), found


def link_notes(slug, blocks, notes):
    def fields(b):
        if b['t'] in ('p', 'h2'):
            yield b, 'tok'
        elif b['t'] == 'li':
            for i in range(len(b['paras'])):
                yield b['paras'], i
        elif b['t'] == 'table':
            t = b['table']
            for row in t.rows:
                for i in range(len(row)):
                    yield row, i
            for row in t.header:
                for i, (toks, c0, c1) in enumerate(row):
                    yield row, (i, c0, c1)

    def apply(b, marker, fid, refs, once, lead=False):
        n = 0
        for holder, key in fields(b):
            if isinstance(key, tuple):
                i, c0, c1 = key
                new, k = link_marker(holder[i][0], marker, fid, refs)
                holder[i] = (new, c0, c1)
            else:
                new, k = link_marker(holder[key], marker, fid, refs, lead)
                holder[key] = new
            n += k
            if once and n:
                break
        return n

    # table notes first, so page notes do not grab a table's asterisks
    order = sorted(range(len(notes)), key=lambda k: not isinstance(notes[k]['scope'], dict))
    for k in order:
        n = notes[k]
        n['id'] = f'n-{slug}-{k + 1}'
        n['refs'] = []
        scope = n['scope']
        if isinstance(scope, dict):
            scope['table'].notes.append(n)
            if not scope['table'].wide:   # image tables get their links below the image
                apply(scope, n['marker'], n['id'], n['refs'], once=False, lead=True)
            continue
        if not n['marker']:   # nothing in the text to link it from
            continue
        cands = [b for b in blocks if b['t'] in ('p', 'h2', 'li', 'table')
                 and not (b['t'] == 'table' and b['table'].wide)
                 and (scope is None or scope[1] in b.get('pages', ()))]
        for b in cands:
            if apply(b, n['marker'], n['id'], n['refs'], once=True):
                break
        else:
            print(f'  warning: no reference found for note {n["marker"]} {plain(n["tok"])[:50]!r}')


# --------------------------------------------------------------------------
# Images: wide tables and the cover
# --------------------------------------------------------------------------

@functools.lru_cache(maxsize=None)
def find_font(*names):
    for d in FONT_DIRS:
        for root, _, files in os.walk(d):
            for n in names:
                if n in files:
                    return os.path.join(root, n)
    return None


def font(names, size):
    path = find_font(*names)
    return ImageFont.truetype(path, size) if path else ImageFont.load_default(size=size)


def book_chars(docs):
    """Every character the reader sees in these XHTML documents, and those an
    e-reader may add."""
    chars = set(READER_CHARS)
    for doc in docs:
        chars.update(html.unescape(re.sub(r'<[^>]*>', '', doc)))
    return ''.join(sorted(c for c in chars if c >= ' '))


def text_fonts(chars):
    """The four styles of the text face, cut down to these characters: {file name: TTF bytes}."""
    opts = subset.Options()
    opts.layout_features = TEXT_FONT_FEATURES
    opts.name_IDs = [0, 1, 2, 3, 4, 5, 6, 13, 14]   # the names, the copyright and the licence
    opts.notdef_outline = True
    opts.hinting = False   # no use on an e-reader's screen, and a third of the size
    opts.drop_tables += ['Silt']   # SIL's own table, of no use to a renderer
    fonts = {}
    for name in TEXT_FONTS:
        path = os.path.join(TEXT_FONT_DIR, name)
        if not os.path.exists(path):
            sys.exit(f'ERROR: {path} is missing: the fonts come with the repository (fonts/)')
        face = TTFont(path, recalcTimestamp=False)
        if not fonts:
            missing = [c for c in chars if ord(c) not in face.getBestCmap()]
            if missing:
                print(f'  warning: the text face has no {" ".join(missing)!r}; readers will show a fallback font')
        subsetter = subset.Subsetter(opts)
        subsetter.populate(text=chars)
        subsetter.subset(face)
        buf = io.BytesIO()
        face.save(buf)
        fonts[name] = buf.getvalue()
    return fonts


def png_bytes(img):
    buf = io.BytesIO()
    img.save(buf, 'PNG', optimize=True)
    return buf.getvalue()


def squeeze(used, gap):
    """Indexes of the columns to keep: every used one, and at most `gap` of
    each run of unused ones."""
    keep, run = [], 0
    for c, u in enumerate(used):
        run = 0 if u else run + 1
        if run <= gap:
            keep.append(c)
    return keep


def table_image(t):
    """Render a wide table: PDF tables are cropped from the page itself, the
    typewritten tables of 1987/1989 are redrawn in a monospaced font."""
    # The image is scaled to the screen's width, so every bit of width saved
    # makes the type larger: wide empty stretches between the columns (and the
    # dot leaders running through them) are cut down to a narrow gap.
    if t.raw[0] == 'pdf':
        _, path, pno, (x0, top, x1, bot), ink = t.raw
        scale = 3.0
        doc = pdfium.PdfDocument(path)
        page = doc[pno]
        img = page.render(scale=scale).to_pil().convert('L')
        page.close()
        doc.close()
        img = img.crop((int(x0 * scale), int(top * scale), int(x1 * scale) + 1, int(bot * scale) + 1))
        used = [any(a - 1.5 <= x0 + (c + 0.5) / scale <= b + 1.5 for a, b in ink) for c in range(img.width)]
        keep = squeeze(used, int(10 * scale))
        out, k = Image.new('L', (len(keep), img.height), 255), 0
        runs = []   # paste the kept columns run by run
        for c in keep:
            if runs and runs[-1][1] == c:
                runs[-1][1] = c + 1
            else:
                runs.append([c, c + 1])
        for a, b in runs:
            out.paste(img.crop((a, 0, b, img.height)), (k, 0))
            k += b - a
        return out.resize((round(out.width * CONDENSE), out.height), Image.LANCZOS)
    lines = t.raw[1]
    rule = [bool(re.fullmatch(r'\s*[-=][-= ]*', ltext(l))) for l in lines]
    soft = [set() for _ in lines]   # columns that are blank or a dot leader
    for k, l in enumerate(lines):
        text = ltext(l)
        soft[k] = {i for i, ch in enumerate(text) if ch == ' ' or rule[k]}
        for m in re.finditer(r'(?:\.\s?){3,}', text):
            soft[k] |= set(range(m.start(), m.end()))
    width = max(len(ltext(l)) for l in lines)
    used = [any(c < len(l) and c not in s for l, s in zip(lines, soft)) for c in range(width)]
    keep = squeeze(used, 3)
    lines = [[l[c] if c < len(l) else (' ', '') for c in keep] for l in lines]
    size, pad = 30, 12
    faces = {'': font(['LiberationMono-Regular.ttf', 'DejaVuSansMono.ttf', 'FreeMono.ttf'], size),
             'i': font(['LiberationMono-Italic.ttf', 'DejaVuSansMono-Oblique.ttf', 'FreeMonoOblique.ttf'], size),
             'b': font(['LiberationMono-Bold.ttf', 'DejaVuSansMono-Bold.ttf', 'FreeMonoBold.ttf'], size)}
    adv = faces[''].getlength('M')
    width = max(len(ltext(l)) for l in lines)
    img = Image.new('L', (int(2 * pad + width * adv), int(2 * pad + len(lines) * size * 1.3)), 255)
    draw = ImageDraw.Draw(img)
    for row, line in enumerate(lines):
        for col, (ch, st) in enumerate(line):
            if ch.strip():
                face = faces['b' if 'b' in st else 'i' if 'i' in st else '']
                draw.text((pad + col * adv, pad + row * size * 1.3), ch, font=face, fill=0)
    return img.resize((round(img.width * CONDENSE), img.height), Image.LANCZOS)


def cover_image():
    W, H = 1600, 2560
    img = Image.new('L', (W, H), 250)
    draw = ImageDraw.Draw(img)
    serif = ['LiberationSerif-Regular.ttf', 'DejaVuSerif.ttf', 'FreeSerif.ttf']
    serif_b = ['LiberationSerif-Bold.ttf', 'DejaVuSerif-Bold.ttf', 'FreeSerifBold.ttf']
    serif_i = ['LiberationSerif-Italic.ttf', 'DejaVuSerif-Italic.ttf', 'FreeSerifItalic.ttf']

    def centred(text, y, f, fill=20):
        w = draw.textlength(text, font=f)
        draw.text(((W - w) / 2, y), text, font=f, fill=fill)
    top, second, subtitle, foot = COVER
    centred(top, 640, font(serif_b, 190))
    centred(second, 860, font(serif_b, 190))
    draw.line((W / 2 - 260, 1150, W / 2 + 260, 1150), fill=60, width=4)
    centred(subtitle, 1210, font(serif_i, 110))
    centred(AUTHOR, 1900, font(serif, 100))
    centred(foot, 2080, font(serif, 52), 90)
    return img


# --------------------------------------------------------------------------
# Page numbers: a page-break marker goes where each page of the imaginary
# printed edition (PAGE_CHARS) begins, and the page list in the navigation
# lets a reader show "Page 57 of 341", the same on every screen.
# --------------------------------------------------------------------------

class Pager:
    """The pages of one chapter, numbered from `first`. Each method takes the
    next piece of the chapter and returns the page-break markers that go in
    it. The number of pages a chapter takes does not depend on `first`."""

    def __init__(self, first):
        self.next, self.used = first, None   # used: characters' worth of the page filled so far
        self.pages = []                      # the numbers of the pages begun

    def new_page(self):
        n = self.next
        self.next += 1
        self.used = 0.0
        self.pages.append(n)
        return f'<span epub:type="pagebreak" role="doc-pagebreak" id="page{n}" aria-label="{n}"></span>'

    def block(self, lines, keep=0.0):
        """Something `lines` lines tall that is not split across pages (a
        heading, a table row, a picture), and `keep` lines that must follow it
        on the same page: its marker if it starts a page, else ''."""
        cost = lines * LINE_CHARS
        full = self.used is None or self.used and self.used + cost + keep * LINE_CHARS > PAGE_CHARS
        mark = self.new_page() if full else ''
        self.used += min(cost, PAGE_CHARS)
        return mark

    def text(self, text, size=1.0):
        """Running text in type `size` times the body's: (offset, marker) of
        each page that begins in it, always at the start of a word."""
        marks, end = [], 0
        for w in re.finditer(r'\S+', text):
            cost = (w.end() - end) * size * size   # smaller type: more of it on a page
            if self.used is None or self.used and self.used + cost > PAGE_CHARS:
                marks.append((w.start(), self.new_page()))
            self.used += cost
            end = w.end()
        return marks

    def heading(self, text, size=1.12):
        """A heading, kept with the first two lines of what follows it."""
        return self.block(size * max(1, math.ceil(len(text) * size / LINE_CHARS)) + 2, keep=2)


# --------------------------------------------------------------------------
# XHTML
# --------------------------------------------------------------------------

CSS = """
@font-face { font-family: "Charis"; font-weight: normal; font-style: normal; src: url(fonts/Charis-Regular.ttf); }
@font-face { font-family: "Charis"; font-weight: bold; font-style: normal; src: url(fonts/Charis-Bold.ttf); }
@font-face { font-family: "Charis"; font-weight: normal; font-style: italic; src: url(fonts/Charis-Italic.ttf); }
@font-face { font-family: "Charis"; font-weight: bold; font-style: italic; src: url(fonts/Charis-BoldItalic.ttf); }
body { margin: 0; padding: 0; font-family: "Charis", serif; }
h1 { font-size: 1.5em; text-align: center; margin: 1.5em 0 1.2em 0; page-break-before: always; }
h2 { font-size: 1.12em; margin: 1.4em 0 0.6em 0; page-break-after: avoid; }
h2.center, h2.essay { text-align: center; }
h3 { font-size: 1em; margin: 1.2em 0 0.5em 0; page-break-after: avoid; }
h4 { font-size: 1em; font-weight: normal; margin: 1em 0 0.4em 0; page-break-after: avoid; }
h2.essay { font-size: 1.3em; margin-top: 2.5em; page-break-before: always; }
p { margin: 0 0 0.5em 0; text-indent: 1.3em; }
p.noindent, p.center, p.tsrc, p.tnote, p.sep, .sig p, .li p, .notes p, nav p { text-indent: 0; }
p.center { text-align: center; }
p.small, p.tsrc, p.tnote { font-size: 0.88em; }
p.sep { text-align: center; margin: 1em 0; }
p.ednote { text-indent: 0; font-style: italic; font-size: 0.88em; margin: 0 1.5em 1.5em 1.5em; }
.li { margin: 0 0 0.5em 2em; }
.li.lv1 { margin-left: 4em; }
.li p.first { text-indent: -2em; }
.li p.first span.mk { display: inline-block; width: 2em; text-indent: 0; }
.li p.quote { margin-left: 2em; }
blockquote { margin: 0.8em 1.5em; }
blockquote p { text-indent: 0; }
.sig { margin: 1.5em 0 1em 0; }
.sig p.name { text-align: right; margin: 0; }
table.data { border-collapse: collapse; margin: 0.8em auto 1em auto; font-size: 0.85em; }
table.data th, table.data td { padding: 0.1em 0.45em; vertical-align: bottom; }
table.data th { font-weight: normal; text-align: center; }
table.data th.last { border-bottom: 1px solid #777; }
table.data th.stub { text-align: left; }
table.data td.num { text-align: right; }
table.data td.nw { white-space: nowrap; }
table.data td.ind1 { padding-left: 1.2em; }
table.data td.ind2 { padding-left: 2em; }
table.data td.ind3 { padding-left: 2.8em; }
table.data td.rule1 { border-bottom: 1px solid #555; }
table.data td.rule2 { border-bottom: 3px double #555; }
table.data tr.gap td { padding-top: 0.7em; }
table.data span.hang { display: inline-block; width: 0; white-space: nowrap; text-align: left; }
div.tableimg { text-align: center; margin: 0.8em 0; }
div.tableimg img { max-width: 100%; }
div.photo { text-align: center; margin: 1.2em 0; page-break-inside: avoid; }
div.photo img { max-width: 100%; }
a.nref { text-decoration: none; }
.notes { margin-top: 2em; border-top: 1px solid #777; padding-top: 0.5em; }
.notes h2 { font-size: 1em; margin-top: 0.5em; }
.notes p { font-size: 0.9em; margin-bottom: 0.6em; }
div.cover { text-align: center; margin: 0; padding: 0; }
div.cover img { height: 97%; max-width: 100%; }
nav ol { list-style-type: none; margin-left: 0; padding-left: 0; }
nav ol ol { margin-left: 1.5em; }
nav li { margin: 0.4em 0; }
.contents h2 { text-align: center; margin-top: 1.6em; }
.contents p { text-indent: 0; margin: 0.6em 0; }
.contents p.decade { line-height: 2.1; word-spacing: 0.7em; margin: 0.3em 0; }
"""


def xhtml(title, body, css='style.css'):
    return ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
            '<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" '
            'xml:lang="en" lang="en">\n<head>\n<meta charset="utf-8"/>\n'
            f'<title>{esc(title)}</title>\n<link rel="stylesheet" type="text/css" href="{css}"/>\n'
            f'</head>\n<body>\n{body}\n</body>\n</html>\n')


MARK_TAIL = re.compile(r'\d(\s?(?:\(\w\)|\*{1,3})+)$')   # the note mark(s) after a figure


def table_html(t, marks=None):
    """marks: the page-break marker of each body row, by row number, and of
    the headings (-1); it goes in the row's first cell."""
    marks = marks or {}
    # In a typed table (t.typed) a figure's note mark hangs to the right of its
    # column, so that the digits line up: the column is padded by the widest
    # mark, and each mark is set in a box of no width.
    hang = {c: max((len(m.group(1)) for r in t.rows for m in [MARK_TAIL.search(plain(r[c]))] if m), default=0)
            for c in range(t.ncols) if getattr(t, 'typed', False) and t.numeric[c]}
    out = ['<table class="data">']
    # the rule goes under the column headings, so above a unit caption typed below them
    ruled = len(t.header) - 1 if t.head_rule is None else t.head_rule
    if t.head_rule is None and ruled and all(is_unit(plain(x)) for x, _, _ in t.header[-1] if plain(x).strip()):
        ruled -= 1
    if t.header:
        out.append('<thead>')
        for k, row in enumerate(t.header):
            cells = []
            for toks, c0, c1 in row:
                span = f' colspan="{c1 - c0 + 1}"' if c1 > c0 else ''
                cls = (['stub'] if c0 == 0 and c1 == 0 and not t.numeric[0] else []) + \
                      (['last'] if k == ruled and plain(toks).strip() else [])   # rule under headings only
                cls = f' class="{" ".join(cls)}"' if cls else ''
                if hang.get(c1):   # centred over the figures, not their marks
                    cls += f' style="padding-right: {0.45 + 0.4 * hang[c1]:.2f}em"'
                lead = marks.get(-1, '') if k == 0 and not cells else ''
                cells.append(f'<th{span}{cls}>{lead}{to_html(toks)}</th>')
            out.append('<tr>' + ''.join(cells) + '</tr>')
        out.append('</thead>')
    out.append('<tbody>')
    for r, (row, ind) in enumerate(zip(t.rows, t.indents)):
        cells = []
        for c, toks in enumerate(row):
            rule = t.rules.get(r, {}).get(c)
            cls = (['num'] if t.numeric[c] else []) + (['nw'] if is_num(plain(toks)) else []) + \
                  ([f'ind{ind}'] if c == 0 and ind else []) + ([f'rule{rule}'] if rule else [])
            attr = f' class="{" ".join(cls)}"' if cls else ''
            if is_num(plain(toks)):   # "$   965" is aligned type; in a cell it is "$965"
                toks = merge([(re.sub(r'^\$\s+', '$', x) if k == 0 else x, st) for k, (x, st) in enumerate(toks)])
            mark = []
            if hang.get(c):
                attr += f' style="padding-right: {0.45 + 0.4 * hang[c]:.2f}em"'
                m = MARK_TAIL.search(plain(toks))
                if m:
                    mark, toks = cut_prefix(toks, m.start(1)), head_of(toks, m.start(1))
            lead = marks.get(r, '') if c == 0 else ''
            cells.append(f'<td{attr}>{lead}{to_html(toks)}' +
                         (f'<span class="hang">{to_html(mark)}</span>' if mark else '') + '</td>')
        out.append(('<tr class="gap">' if r in t.gaps else '<tr>') + ''.join(cells) + '</tr>')
    out.append('</tbody>\n</table>')
    return '\n'.join(out)


SMALL_WORDS = {'a', 'an', 'and', 'as', 'at', 'but', 'by', 'for', 'from', 'in', 'into', 'of', 'on', 'or',
               'the', 'to', 'vs', 'with'}


def title_case(text):
    """An all-capitals heading in title case, for the contents: "THE MANAGING OF
    BERKSHIRE" -> "The Managing of Berkshire" (str.title() would give "Of")."""
    def word(m):
        w = m.group().lower()
        return w if m.start() and w in SMALL_WORDS else w[:1].upper() + w[1:]
    return re.sub(r"[A-Za-z][A-Za-z'\u2019]*", word, text)


def chapter_html(ch, images, first=1):
    """Render one chapter, its pages numbered from `first`; wide tables are
    added to `images` as PNGs. Returns the XHTML, the headings for the
    contents as (id, label) and the numbers of the chapter's pages."""
    slug, pager, sub = ch['slug'], Pager(first), []
    mark = pager.new_page()
    title_lines = max(1, math.ceil(len(ch['title']) * 1.5 / LINE_CHARS))
    pager.used += LINE_CHARS * (1.5 * title_lines + 4)   # the title, in large type, and the space around it
    parts = [f'<section epub:type="chapter" id="c-{slug}">', f'<h1>{mark}{esc(ch["title"])}</h1>']
    if slug in EDNOTES:
        parts.append(f'<p class="ednote">{to_html([(EDNOTES[slug], "")], pager.text(EDNOTES[slug], 0.88))}</p>')
    for k, b in enumerate(ch['blocks']):
        t = b['t']
        if t == 'p' and b.get('cls') == 'quote':   # consecutive ones make one quotation
            quote = [x.get('cls') == 'quote' for x in ch['blocks'][max(k - 1, 0):k + 2]]
            marks = pager.text(plain(b['tok']))
            parts.append(('<blockquote>' if k == 0 or not quote[0] else '') + f'<p>{to_html(b["tok"], marks)}</p>' +
                         ('</blockquote>' if not quote[-1] or k + 1 == len(ch['blocks']) else ''))
        elif t == 'p':
            cls = f' class="{b["cls"]}"' if b.get('cls') else ''
            small = b.get('cls') in ('small', 'tsrc', 'tnote')
            marks = pager.text(plain(b['tok']), 0.88 if small else 1)
            parts.append(f'<p{cls}>{to_html(b["tok"], marks)}</p>')
        elif t == 'h2':
            hid = f'h-{slug}-{k}'
            text = plain(b['tok'])
            cls = b.get('cls', '')
            listed = any(re.search(p, text) for p in SUBTOC.get(slug, []))
            h = f'h{b.get("level", 2)}'   # h3: a sub-heading, not in the contents
            if listed or TOC_SECTIONS and h == 'h2':
                sub.append((hid, b.get('toc') or (title_case(text) if text.isupper() else text)))
            if listed and slug in ESSAYS:
                cls = 'essay'
            if cls == 'essay':   # an essay starts a page (h2.essay in the CSS)
                mark = pager.new_page() + pager.heading(text, 1.3)
            else:
                mark = pager.heading(text, 1.12 if h == 'h2' else 1)
            cls = f' class="{cls}"' if cls else ''
            parts.append(f'<{h} id="{hid}"{cls}>{mark}{to_html(b["tok"])}</{h}>')
        elif t == 'li':
            def para(i, p):   # a quotation, a centred line or '* * *' inside the item
                cls = next((c for c in ('quote', 'center', 'sep') if i in b.get(c + 's', ())), '')
                if cls == 'sep':
                    return f'<p class="sep">{pager.block(2)}*\u2003*\u2003*</p>'
                body = to_html(p, pager.text(plain(p)))
                return f'<p class="{cls}">{body}</p>' if cls else f'<p>{body}</p>'
            first_para = to_html(b['paras'][0], pager.text(plain(b['paras'][0])))
            paras = [f'<p class="first"><span class="mk">{esc(b["marker"])} </span>{first_para}</p>']
            paras += [para(i, p) for i, p in enumerate(b['paras'][1:], 1)]
            parts.append(f'<div class="li lv{min(b.get("level", 0), 1)}">' + ''.join(paras) + '</div>')
        elif t == 'sep':
            parts.append(f'<p class="sep">{pager.block(2)}*\u2003*\u2003*</p>')
        elif t == 'img':
            nth = sum(n.startswith(slug + '-photo') for n in images) + 1
            name = f'{slug}-photo{nth}.jpg'
            images[name] = photo_bytes(*b['src'])
            alt = PHOTOS.get((slug, nth), 'Photograph')
            half_page = PAGE_CHARS / LINE_CHARS / 2
            parts.append(f'<div class="photo">{pager.block(half_page)}'
                         f'<img src="../images/{name}" alt="{esc(alt)}"/></div>')
        elif t == 'sig':
            lines = '<br/>'.join(esc(x) for x in b['lines'])
            date = f'<p class="date">{esc(b["date"])}</p>' if b['date'] else ''
            mark = pager.block(len(b['lines']) + bool(b['date']) + 1.5)
            parts.append(f'<div class="sig">{mark}{date}<p class="name">{lines}</p></div>')
        elif t == 'table':
            tb = b['table']
            if tb.wide:
                name = f'{slug}-table{sum(n.startswith(slug + "-table") for n in images) + 1}.png'
                images[name] = png_bytes(table_image(tb))
                mark = pager.block(min(PAGE_CHARS / LINE_CHARS, 0.8 * (len(tb.header) + len(tb.rows)) + 2))
                parts.append(f'<div class="tableimg">{mark}<img src="../images/{name}" '
                             f'alt="{esc("Table: " + tb.plain_text())}"/></div>')
            else:   # a row is not split; the headings stay with the first two rows
                marks = {-1: pager.block(0.85 * len(tb.header) + 1, keep=2)} if tb.header else {}
                for r, row in enumerate(tb.rows):
                    width = len(' '.join(plain(c).strip() for c in row)) * 0.85 / LINE_CHARS
                    marks[r] = pager.block(0.85 * max(1, math.ceil(width)) + 0.7 * (r in tb.gaps) +
                                           (not tb.header and r == 0))
                pager.used += LINE_CHARS   # the space below the table
                parts.append(table_html(tb, marks))
            for n in tb.notes:   # a table's own notes stay right below it, as in the source
                marks = pager.text(plain(n['tok']), 0.88)
                parts.append(f'<p class="tnote" id="{n["id"]}">{esc(n["marker"])} {to_html(n["tok"], marks)}</p>')
    notes = [n for n in ch['notes'] if not isinstance(n['scope'], dict)]
    if notes:
        parts.append(f'<section class="notes">\n<h2>{pager.block(4, keep=2)}Notes</h2>')
        for n in notes:
            back = f'<a href="#r-{n["id"]}-1">{esc(n["marker"])}</a>' if n['refs'] else esc(n['marker'])
            parts.append(f'<p id="{n["id"]}">{back} {to_html(n["tok"], pager.text(plain(n["tok"]), 0.9))}</p>')
        parts.append('</section>')
    parts.append('</section>')
    return xhtml(ch['title'], '\n'.join(parts), '../style.css'), sub, pager.pages


# --------------------------------------------------------------------------
# EPUB packaging
# --------------------------------------------------------------------------

def write_epub(chapters, out_path):
    """Package the chapters. A chapter's 'skip' is the number of pages, in the
    full book, of the chapters left out (--only) right before it, so that its
    pages have the same numbers as in the full book."""
    images, docs, toc, pages, counts, first = {}, [], [], [], [], 1
    for i, ch in enumerate(chapters, 1):
        href = f'text/ch{i}.xhtml'
        first += ch.get('skip', 0)
        body, sub, numbers = chapter_html(ch, images, first)
        first += len(numbers)
        docs.append((href, body))
        toc.append((href, ch['title'], sub))
        pages += [(f'{href}#page{n}', n) for n in numbers]
        counts.append(len(numbers))
    book_id = 'urn:uuid:' + str(uuid.uuid5(uuid.NAMESPACE_URL, SITE + '#' + TITLE))
    modified = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')

    items = []
    for href, title, sub in toc:
        inner = ''.join(f'<li><a href="{href}#{hid}">{esc(t)}</a></li>' for hid, t in sub)
        items.append(f'<li><a href="{href}">{esc(title)}</a>' + (f'<ol>{inner}</ol>' if inner else '') + '</li>')
    nav = xhtml('Contents', '<nav epub:type="toc" id="toc">\n<h1>Contents</h1>\n<ol>\n' + '\n'.join(items) +
                '\n</ol>\n</nav>\n<nav epub:type="page-list" id="page-list" hidden="hidden">\n<ol>\n' +
                '\n'.join(f'<li><a href="{src}">{n}</a></li>' for src, n in pages) + '\n</ol>\n</nav>\n'
                '<nav epub:type="landmarks" hidden="hidden">\n<ol>\n'
                '<li><a epub:type="cover" href="cover.xhtml">Cover</a></li>\n'
                '<li><a epub:type="toc" href="nav.xhtml#toc">Contents</a></li>\n'
                f'<li><a epub:type="bodymatter" href="{docs[0][0]}">Start</a></li>\n</ol>\n</nav>')
    contents = None
    if TOC_SECTIONS:   # the page the reader sees: letters by decade, then the rest
        decades, rest = {}, []
        for ch, (href, title, _) in zip(chapters, toc):
            if re.fullmatch(r'(19|20)\d\d', ch['slug']):
                decades.setdefault(ch['slug'][:3] + '0s', []).append(f'<a href="{href}">{ch["slug"]}</a>')
            else:
                rest.append(f'<p><a href="{href}">{esc(title)}</a></p>')
        rows = ''.join(f'<p class="decade">{" ".join(links)}</p>\n' for links in decades.values())
        contents = xhtml('Contents', '<section class="contents" epub:type="toc">\n<h1>Contents</h1>\n'
                         '<h2>Shareholder Letters</h2>\n' + rows +
                         ('<h2>Appendix</h2>\n' + '\n'.join(rest) + '\n' if rest else '') + '</section>')
        nav = nav.replace('<a epub:type="toc" href="nav.xhtml#toc">', '<a epub:type="toc" href="contents.xhtml">')
    # The NCX numbers its entries and its pages together, in reading order.
    where = {}
    for d, (href, body) in enumerate(docs):
        where[href] = (d, -1)
        where.update({f'{href}#{m.group(1)}': (d, m.start()) for m in re.finditer(r'\sid="([^"]+)"', body)})
    targets = {href for href, _, _ in toc} | {f'{href}#{hid}' for href, _, sub in toc for hid, _ in sub}
    order = {src: k for k, src in enumerate(sorted(targets | {src for src, _ in pages}, key=where.get), 1)}
    points = []
    for href, title, sub in toc:
        kids = ''.join(f'<navPoint id="np{order[href + "#" + hid]}" playOrder="{order[href + "#" + hid]}">'
                       f'<navLabel><text>{esc(t)}</text></navLabel><content src="{href}#{hid}"/></navPoint>'
                       for hid, t in sub)
        points.append(f'<navPoint id="np{order[href]}" playOrder="{order[href]}"><navLabel><text>'
                      f'{esc(title)}</text></navLabel><content src="{href}"/>{kids}</navPoint>')
    ncx = ('<?xml version="1.0" encoding="utf-8"?>\n<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1">\n'
           f'<head><meta name="dtb:uid" content="{book_id}"/><meta name="dtb:depth" content="2"/>'
           f'<meta name="dtb:totalPageCount" content="{len(pages)}"/>'
           f'<meta name="dtb:maxPageNumber" content="{pages[-1][1] if pages else 0}"/></head>\n'
           f'<docTitle><text>{esc(TITLE)}</text></docTitle>\n<navMap>\n' + '\n'.join(points) + '\n</navMap>\n'
           '<pageList><navLabel><text>Pages</text></navLabel>\n' +
           '\n'.join(f'<pageTarget id="pt{n}" type="normal" value="{n}" playOrder="{order[src]}"><navLabel>'
                     f'<text>{n}</text></navLabel><content src="{src}"/></pageTarget>' for src, n in pages) +
           '\n</pageList>\n</ncx>\n')
    cover = xhtml('Cover', f'<div class="cover"><img src="images/cover.png" alt="{esc(TITLE)} by {esc(AUTHOR)}"/></div>')
    fonts = text_fonts(book_chars([nav, contents or '', cover] + [body for _, body in docs]))

    manifest = ['<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>',
                '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>',
                '<item id="css" href="style.css" media-type="text/css"/>',
                '<item id="cover-image" href="images/cover.png" media-type="image/png" properties="cover-image"/>',
                '<item id="cover" href="cover.xhtml" media-type="application/xhtml+xml"/>']
    manifest += [f'<item id="ch{i}" href="{href}" media-type="application/xhtml+xml"/>'
                 for i, (href, _) in enumerate(docs, 1)]
    manifest += [f'<item id="img{i}" href="images/{name}" media-type="image/'
                 f'{"jpeg" if name.endswith(".jpg") else "png"}"/>' for i, name in enumerate(images, 1)]
    manifest += [f'<item id="font{i}" href="fonts/{name}" media-type="font/ttf"/>' for i, name in enumerate(fonts, 1)]
    manifest.append('<item id="font-licence" href="fonts/OFL.txt" media-type="text/plain"/>')
    spine = ['<itemref idref="cover" linear="yes"/>', '<itemref idref="nav"/>']
    if contents:
        manifest.append('<item id="contents" href="contents.xhtml" media-type="application/xhtml+xml"/>')
        spine[1] = '<itemref idref="contents"/>'
    spine += [f'<itemref idref="ch{i}"/>' for i in range(1, len(docs) + 1)]
    opf = ('<?xml version="1.0" encoding="utf-8"?>\n'
           '<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid" xml:lang="en">\n'
           '<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">\n'
           f'<dc:identifier id="bookid">{book_id}</dc:identifier>\n'
           f'<dc:title>{esc(TITLE)}</dc:title>\n'
           f'<dc:creator id="author">{esc(AUTHOR)}</dc:creator>\n'
           '<meta refines="#author" property="role" scheme="marc:relators">aut</meta>\n'
           '<meta refines="#author" property="file-as">Buffett, Warren E.</meta>\n'
           '<dc:language>en</dc:language>\n'
           f'<dc:source>{SITE}</dc:source>\n'
           f'<meta property="dcterms:modified">{modified}</meta>\n'
           '<meta name="cover" content="cover-image"/>\n'
           '</metadata>\n<manifest>\n' + '\n'.join(manifest) + '\n</manifest>\n'
           '<spine toc="ncx">\n' + '\n'.join(spine) + '\n</spine>\n'
           '<guide>\n<reference type="cover" title="Cover" href="cover.xhtml"/>\n'
           f'<reference type="toc" title="Contents" href="{"contents" if contents else "nav"}.xhtml"/>\n'
           f'<reference type="text" title="Start" href="{docs[0][0]}"/>\n</guide>\n</package>\n')
    container = ('<?xml version="1.0" encoding="utf-8"?>\n'
                 '<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">\n'
                 '<rootfiles><rootfile full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/>'
                 '</rootfiles>\n</container>\n')

    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with zipfile.ZipFile(out_path, 'w') as z:
        z.writestr(zipfile.ZipInfo('mimetype'), 'application/epub+zip', compress_type=zipfile.ZIP_STORED)
        files = [('META-INF/container.xml', container), ('OEBPS/content.opf', opf), ('OEBPS/toc.ncx', ncx),
                 ('OEBPS/nav.xhtml', nav), ('OEBPS/style.css', CSS.lstrip()), ('OEBPS/cover.xhtml', cover),
                 ('OEBPS/images/cover.png', png_bytes(cover_image()))]
        if contents:
            files.append(('OEBPS/contents.xhtml', contents))
        files += [('OEBPS/' + href, body) for href, body in docs]
        files += [('OEBPS/images/' + name, data) for name, data in images.items()]
        files += [('OEBPS/fonts/' + name, data) for name, data in fonts.items()]
        with open(os.path.join(TEXT_FONT_DIR, 'OFL.txt'), 'rb') as f:
            files.append(('OEBPS/fonts/OFL.txt', f.read()))
        for name, data in files:
            z.writestr(name, data, compress_type=zipfile.ZIP_DEFLATED)
    return docs, images, counts


# --------------------------------------------------------------------------
# Completeness check: every word of each source must appear in its chapter
# --------------------------------------------------------------------------

def source_text(path):
    if path.endswith('.html'):
        page = decode(open(path, 'rb').read())
        page = re.sub(r'(?is)<script.*?</script>|<!--.*?-->|<title>.*?</title>', ' ', page)
        return html.unescape(re.sub(r'<[^>]+>', ' ', page))
    pages = []
    with pdfplumber.open(path) as pdf:   # all words except page numbers
        for p in pdf.pages:
            ws = pdf_glyphs(p).extract_words(x_tolerance_ratio=WORD_GAP)
            pages.append(' '.join(w['text'] for w in ws if not (
                w['text'].isdigit() and w['top'] > 0.85 * p.height
                and not any(v is not w and abs(v['bottom'] - w['bottom']) < 3 for v in ws))))
    return '\n'.join(pages)


def code_fingerprint(*funcs):
    """A hash of these functions and of everything in this script they use, in
    turn: the functions they call and the constants they read (WORD_GAP, the
    GLYPHS font maps, the C1 table, ...), so a change to any of them shows."""
    parts, seen, todo = [], set(), list(funcs)
    while todo:
        f = todo.pop()
        if f.__name__ in seen:
            continue
        seen.add(f.__name__)
        parts.append(inspect.getsource(f))
        codes = [f.__code__] if inspect.isfunction(f) else []
        while codes:   # the function's code and the code nested in it (lambdas, generators)
            code = codes.pop()
            codes += [c for c in code.co_consts if inspect.iscode(c)]
            for name in code.co_names:
                v = globals().get(name)
                if callable(v):   # a cached function: its code (its repr has an address)
                    v = inspect.unwrap(v)
                if name in seen or v is None or inspect.ismodule(v):
                    continue
                if inspect.isfunction(v) or inspect.isclass(v):
                    if v.__module__ == __name__:   # not imported ones
                        todo.append(v)
                    continue
                seen.add(name)
                parts.append(f'{name} = {sorted(v)!r}' if isinstance(v, (set, frozenset)) else f'{name} = {v!r}')
    return hashlib.sha1('\n'.join(sorted(parts)).encode()).hexdigest()[:10]


def cached_source_text(path):
    """source_text(path), kept next to the download: reading fifty sources takes
    a minute. The file name carries a fingerprint of source_text and of all it
    depends on, so a change to any of that is not masked by an old result."""
    stamp = code_fingerprint(source_text)
    txt = f'{path}.{stamp}.txt'
    if os.path.exists(txt) and os.path.getmtime(txt) >= os.path.getmtime(path):
        with open(txt, encoding='utf-8') as f:
            return f.read()
    text = source_text(path)
    with open(txt, 'w', encoding='utf-8') as f:
        f.write(text)
    return text


def tokens_of(text):
    for frac, ch in FRACTIONS.items():
        text = text.replace(ch, ' ' + frac + ' ')
    return re.findall(r'[a-z0-9]+', text.lower())


def chapter_text(doc):
    """Visible text of a chapter, with each image's alt text where the image is."""
    doc = re.sub(r'(?s)<head>.*?</head>', ' ', doc)
    doc = re.sub(r'<img [^>]*alt="([^"]*)"[^>]*/>', lambda m: ' ' + m.group(1) + ' ', doc)
    doc = re.sub(r'</?(sup|sub|small|i|b|a|span)\b[^>]*>', '', doc)   # inline tags: no word break
    return html.unescape(re.sub(r'<[^>]+>', ' ', doc))


def source_photos(path):
    """How many pictures the source shows (counted independently of the
    converter: pdfplumber for PDFs, <IMG> tags for HTML pages)."""
    if path.endswith('.html'):
        return len(re.findall(rb'(?i)<img\b', open(path, 'rb').read()))
    with pdfplumber.open(path) as pdf:
        return sum(im['x1'] - im['x0'] >= 36 and im['bottom'] - im['top'] >= 36
                   for p in pdf.pages for im in p.images)


def check(chapters, docs, sources, paths):
    """Diff each chapter's words against its source. Text that only moved
    (footnotes to the chapter end, stacked table headings) is not a gap.
    Every picture of the source must be in the chapter too."""
    print('\nCompleteness check (source words and pictures missing from the EPUB):')
    ok = True
    for ch, (_, doc) in zip(chapters, docs):
        src = tokens_of(sources[ch['slug']])
        out = tokens_of(chapter_text(doc))
        ops = difflib.SequenceMatcher(None, src, out, autojunk=False).get_opcodes()
        o_join = ' ' + ' '.join(out) + ' '
        added = [(j, out[j]) for op, i1, i2, j1, j2 in ops if op in ('insert', 'replace') for j in range(j1, j2)]
        runs = []   # (source words not in the chapter at that point, where the chapter is)
        for op, i1, i2, j1, j2 in ops:
            run = src[i1:i2]
            if op == 'equal' or not run or ''.join(run) == ''.join(out[j1:j2]):
                continue                       # identical, or the same letters split differently
            if set(run) == {'o'}:
                continue                       # a list bullet typed as the letter o; the chapter has a real bullet
            runs.append((run, j1))

        def lost(run, j1):   # not elsewhere in the chapter (footnotes, stacked table headings)
            return ' ' + ' '.join(run) + ' ' not in o_join and \
                Counter(run) - Counter(w for j, w in added if abs(j - j1) < 150)
        # Words left out on purpose (the title and headings repeated over a table's
        # second page) excuse the end of a run that would otherwise be missing, each
        # word once in the whole chapter, and first the run they account for best.
        dropped = Counter(tokens_of(' '.join(b.get('dropped', '') for b in ch['blocks'])))

        def tail(run):
            left, n = dropped.copy(), 0
            while n < len(run) and left[run[-1 - n]] > 0:
                left[run[-1 - n]] -= 1
                n += 1
            return n
        for k in sorted((k for k, r in enumerate(runs) if lost(*r)), key=lambda k: -tail(runs[k][0])):
            run, j1 = runs[k]
            while run and dropped[run[-1]] > 0:
                dropped[run[-1]] -= 1
                run = run[:-1]
            runs[k] = (run, j1)
        missing, moved = [], 0
        for run, j1 in runs:
            if run and lost(run, j1):
                missing.append(f'({len(run)} words) ' + ' '.join(run) if len(run) > 20 else ' '.join(run))
            else:
                moved += len(run)
        photos, shown = source_photos(paths[ch['slug']]), doc.count('<div class="photo">')
        if shown < photos:
            missing.append(f'{photos - shown} of {photos} photograph(s)')
        print(f'  {ch["title"]}: {len(src)} source words, {moved} moved, {photos} photograph(s), '
              f'{"OK" if not missing else f"{len(missing)} gap(s)"}')
        for m in missing:
            ok = False
            print(f'      missing: {m[:150]}')
    return ok


def convert(slug, title, path):
    """A chapter from its downloaded source."""
    if path.endswith('.pdf'):
        blocks, notes = parse_pdf(path)
    else:
        blocks, notes = parse_html(open(path, 'rb').read())
    if slug in LETTER_STARTS:
        b = next(b for b in blocks if b['t'] == 'p' and LETTERHEAD_RE.match(plain(b['tok']).strip()))
        b.update(t='h2', cls='essay', toc=LETTER_STARTS[slug], tok=restyle(b['tok'], 'b'))
    link_notes(slug, blocks, notes)
    return {'slug': slug, 'title': title, 'blocks': blocks, 'notes': notes}


def page_count_file(path, stamp):
    """Where the number of pages of the chapter from `path` is kept, for a build
    with --only to number its pages as the full book does. `stamp` is a
    fingerprint of the converter and of the edition's hyphenation vocabulary."""
    return f'{path}.{stamp}.pages'


def page_count(slug, title, path, stamp):
    """The number of pages of a chapter left out with --only: kept from an
    earlier build, or else counted by converting the chapter."""
    name = page_count_file(path, stamp)
    if os.path.exists(name) and os.path.getmtime(name) >= os.path.getmtime(path):
        with open(name) as f:
            return int(f.read())
    print(f'Counting the pages of {title} ...')
    logged = len(HYPHEN_LOG)
    _, _, numbers = chapter_html(convert(slug, title, path), {})
    del HYPHEN_LOG[logged:]   # the summary is of the chapters built
    with open(name, 'w') as f:
        f.write(str(len(numbers)))
    return len(numbers)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--cache', default=os.path.expanduser('~/.cache/buffett-epub'),
                    help='where downloaded sources are kept (outside the repository)')
    ap.add_argument('--edition', choices=sorted(EDITIONS), default='essentials',
                    help='essentials: the selected letters; complete: every letter since 1977')
    ap.add_argument('--out', help='where to write the EPUB (default: output/ next to the script)')
    ap.add_argument('--only', metavar='SLUGS', help='build just these chapters, e.g. 1983,1986 '
                    '(for working on the converter; the book is written to output/partial.epub)')
    ap.add_argument('--dump', metavar='DIR', help='also write each chapter as DIR/<slug>.xhtml, '
                    'to compare the converter\u2019s output before and after a change')
    args = ap.parse_args()
    global TITLE, CHAPTERS, COVER, TOC_SECTIONS
    edition = EDITIONS[args.edition]
    TITLE, CHAPTERS, COVER, TOC_SECTIONS = edition['title'], edition['chapters'], edition['cover'], edition['sections']
    only = set(args.only.split(',')) if args.only else None
    if only and only - {c[0] for c in CHAPTERS}:
        sys.exit(f'ERROR: --only: no such chapter(s) in this edition: {", ".join(sorted(only - {c[0] for c in CHAPTERS}))}')
    if only:   # a different book from the full one, with an identifier of its own
        TITLE += ' (partial: ' + ', '.join(c[0] for c in CHAPTERS if c[0] in only) + ')'
    if not args.out:
        args.out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output',
                                'partial.epub' if only else edition['out'])
    os.makedirs(args.cache, exist_ok=True)
    paths, sources = {}, {}
    for slug, title, url in CHAPTERS:   # all of them, even with --only: the hyphenation
        paths[slug] = download(url, os.path.join(args.cache, slug + os.path.splitext(url)[1]))
        sources[slug] = cached_source_text(paths[slug])   # vocabulary comes from the whole edition
    build_vocab(sources.values())
    # Taken before any chapter is converted (HYPHEN_LOG is empty), so the same in every build of the edition.
    stamp = code_fingerprint(convert, chapter_html)

    last = max(k for k, c in enumerate(CHAPTERS) if not only or c[0] in only)
    chapters, skip = [], 0
    for slug, title, url in CHAPTERS[:last + 1]:
        if only and slug not in only:   # its pages still count, as in the full book
            skip += page_count(slug, title, paths[slug], stamp)
            continue
        print(f'Converting {title} ...')
        chapters.append(convert(slug, title, paths[slug]) | {'skip': skip})
        skip = 0
    docs, images, counts = write_epub(chapters, args.out)
    for ch, n in zip(chapters, counts):
        with open(page_count_file(paths[ch['slug']], stamp), 'w') as f:
            f.write(str(n))
    if args.dump:
        os.makedirs(args.dump, exist_ok=True)
        for ch, (_, doc) in zip(chapters, docs):
            with open(os.path.join(args.dump, ch['slug'] + '.xhtml'), 'w', encoding='utf-8') as f:
                f.write(doc)
    tables = [b['table'] for ch in chapters for b in ch['blocks'] if b['t'] == 'table']
    print(f'Wrote {args.out}: {len(chapters)} chapters, {sum(counts)} pages, {sum(not t.wide for t in tables)} HTML tables, '
          f'{sum("-table" in n for n in images)} tables as images, '
          f'{sum("-photo" in n for n in images)} photograph(s), {sum(len(ch["notes"]) for ch in chapters)} footnotes')
    joined = [h for h in HYPHEN_LOG if h.endswith('joined')]
    print(f'Line-end hyphens: {len(HYPHEN_LOG)} seen, {len(joined)} removed {joined}')
    if not check(chapters, docs, sources, paths):
        sys.exit('Some source text is missing from the EPUB (see above).')


if __name__ == '__main__':
    main()
