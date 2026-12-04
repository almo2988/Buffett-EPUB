# Buffett EPUB

A Python script that builds Warren Buffett's shareholder letters as an EPUB for
Kindle and other e-readers, from the documents Berkshire Hathaway publishes on
[berkshirehathaway.com](https://www.berkshirehathaway.com/). It builds either
of two books:

| Book | Contents | Size |
| --- | --- | --- |
| **Buffett Essentials: Selected Letters** (the default) | The Owner's Manual in three editions and five selected letters: 8 chapters | about 1 MB |
| **Buffett Complete: Shareholder Letters 1977–2025** | Every letter on the site, 49 in all, with the Owner's Manual in three editions as an appendix: 52 chapters | about 12 MB |

Both are built by the same script, with the same handling of tables, notes and
headings, so a letter reads the same in either book.

This repository does not contain the books. The script downloads the text from
Berkshire's website when you run it and builds the EPUB on your computer.

## The easy way: ask Claude

Give this prompt to [Claude Code](https://claude.com/claude-code), in the
desktop app or the terminal, or to a regular Claude chat:

```text
Build the two Buffett EPUBs from https://github.com/almo2988/Buffett-EPUB:
clone it, install its requirements in a Python virtual environment, run
`python3 build_epub.py` and `python3 build_epub.py --edition complete`, and
give me both EPUB files from its output folder. Tell me if the build reports
any missing text.
```

Building both books takes about four minutes.

In a chat, Claude has to be allowed to reach Berkshire's website first. In
Settings > Capabilities, turn on file creation and allow network access to
`www.berkshirehathaway.com` (or to all domains). With the default settings,
the chat can download the code and install its requirements but not the
letters, so the build stops at the first download. Once the site is allowed,
a chat builds the same two books as Claude Code. Claude gives you the files to
download.

## What's in Buffett Essentials

- [The Berkshire Hathaway Owner's Manual](https://www.berkshirehathaway.com/ownman.pdf) (current edition)
- [The Owner's Manual, January 1999 edition](https://www.berkshirehathaway.com/owners.html), which still has the Introduction and the "Purchase-Accounting Adjustments" section
- [The Owner's Manual, original June 1996 edition](https://www.berkshirehathaway.com/1996ar/manual.html), with passages found in neither later edition
- Shareholder letters for [1987](https://www.berkshirehathaway.com/letters/1987.html),
  [1989](https://www.berkshirehathaway.com/letters/1989.html),
  [2006](https://www.berkshirehathaway.com/letters/2006ltr.pdf),
  [2008](https://www.berkshirehathaway.com/letters/2008ltr.pdf) and
  [2014](https://www.berkshirehathaway.com/letters/2014ltr.pdf)

## What's in Buffett Complete

- Every letter listed on Berkshire's [shareholder letters page](https://www.berkshirehathaway.com/letters/letters.html),
  from 1977 to 2025. The 2025 letter is the first by Greg Abel. Letters from
  before 1977 are not on the site, so they are not in the book.
- The three editions of the Owner's Manual, as an appendix.

The book opens with a one-page list of the letters by decade, and the
e-reader's table of contents lists the sections of each letter.

## How the text is treated

Tables are kept as tables (or as images when too wide for an e-reader screen),
footnotes are linked, and the table of contents has entries for the main
sections. After building, the script compares every chapter word by word with
its source and reports anything missing.

## Typeface

The text is set in [Charis](https://software.sil.org/charis/) 7.000 by SIL,
embedded in the book in regular, bold, italic and bold italic, so the letters
look the same on every e-reader. Each style is cut down when the book is built
to the characters the book uses (about 40 KB a style instead of 900 KB). On a
Kindle and some other readers, choose the "Publisher font" to see it; otherwise
the reader shows the book in its own font.

## Page numbers

Both books have fixed page numbers, like a printed edition's: each page holds
about 1,280 characters of text (some 220 words), and every chapter starts on a
new page. Buffett Essentials has about 490 pages, Buffett Complete about 2,950.
A page-break marker goes where each page begins, and the book carries a page
list (in both the EPUB 3 navigation and the NCX), so an e-reader that supports
page lists can show "Page 57 of 487", the same on every screen and at every
font size. Readers that don't support them show their own pages or locations
instead.

## Build it

Requires Python 3 (tested with 3.13).

```sh
pip install -r requirements.txt
python3 build_epub.py                      # Buffett Essentials
python3 build_epub.py --edition complete   # Buffett Complete (about four minutes)
```

The book is written to `output/Buffett_Essentials.epub` or
`output/Buffett_Complete.epub` next to the script. Options:

- `--edition essentials|complete`: which book to build (default: essentials)
- `--out PATH`: write the EPUB somewhere else
- `--cache DIR`: where the downloaded sources are kept (default `~/.cache/buffett-epub`)

Two more options are for working on the converter itself: `--only 1983,1986`
builds just those chapters, and `--dump DIR` also writes each chapter as an
XHTML file, so that the output before and after a change can be compared with
`diff`. A build with `--only` still downloads and reads every source of the
edition the first time; after that it takes seconds. Its chapters are the same,
byte for byte, as in the full book, page numbers included: it counts the pages
of the chapters it leaves out before them, once, and keeps the counts in the
cache.

To read it on a Kindle, use [Send to Kindle](https://www.amazon.com/sendtokindle),
which accepts EPUB files.

## Copyright

The Owner's Manual and the shareholder letters are copyrighted by Warren E.
Buffett. Berkshire Hathaway's [website terms](https://www.berkshirehathaway.com/disclaimer.html)
prohibit reproducing or distributing material from the site without written
permission, so please don't share the EPUBs you build. They are for your own
reading.

This project is not affiliated with or endorsed by Warren Buffett or
Berkshire Hathaway Inc.

The code in this repository (`build_epub.py`) is released under the
[MIT License](LICENSE).

The Charis fonts in `fonts/` are copyright SIL Global and licensed under the
[SIL Open Font License 1.1](fonts/OFL.txt), which allows them to be embedded,
in full or as a subset, in a document such as these books. The licence goes into
each EPUB with the fonts.
