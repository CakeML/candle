#!/usr/bin/env python3
"""
!!! Large amount of LLM generated code !!!

Inline the load directives of an .ml file, recursively.

Mirrors the semantics of Candle's REPL (candle/boot/repl_glue.cml):
  needs "f";;   inlined only the first time f is loaded
  loads "f";;   always inlined (and marks f as loaded)
  #use "f";;    always inlined (does not mark f as loaded)
hol.ml is always inlined first, sharing the loaded set with INPUT.
Paths are resolved relative to the repository root. Directives inside
comments or strings are ignored.

Quotations `q` (outside comments and strings) are expanded to (e), where e is
the text quotexpander (candle/boot/repl_glue.cml) gives for q, as the REPL's
reader does.

Usage: inline_loads.py INPUT [-o OUTPUT]
"""

import argparse
import os
import re
import sys
from pathlib import Path

# <root>/candle/inline_loads.py
CANDLE_ROOT = Path(__file__).resolve().parent.parent

DIRECTIVE = re.compile(r'(needs|loads|#use)\s*"([^"]*)"\s*;;')
IDENT_CHAR = re.compile(r'[A-Za-z0-9_\']')


def escaped(s):
    """escaped from candle/boot/repl_glue.cml."""
    return ''.join({'\\': '\\\\', '\b': '\\b', '\t': '\\t', '\n': '\\n',
                    '"': '\\"'}.get(c, c) for c in s)


def quotexpander(s):
    """quotexpander from candle/boot/repl_glue.cml."""
    if s == '':
        sys.exit('error: empty quotation')
    if s[0] == ':':
        return 'parse_type "' + escaped(s[1:]) + '"'
    if s[0] == ';':
        return 'parse_qproof "' + escaped(s) + '"'
    if s[-1] == ':':
        return '"' + escaped(s[:-1]) + '"'
    return 'parse_term "' + escaped(s) + '"'


def directives(text):
    """Yield (start, end, kind, arg) for each directive outside comments/strings:
    kind is needs, loads or #use with arg the file name, or quote with arg the
    quotation's text."""
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if text.startswith('(*', i):
            depth += 1
            i += 2
        elif depth and text.startswith('*)', i):
            depth -= 1
            i += 2
        elif c == '"':
            # Skip string literal (strings inside comments are skipped too, as
            # in OCaml, so that "*)" in a string does not close a comment).
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            i += 1
        elif c == "'" and depth == 0:
            # Skip character literals such as '"' or '\\'.
            if i + 2 < n and text[i + 1] != '\\' and text[i + 2] == "'":
                i += 3
            elif i + 1 < n and text[i + 1] == '\\':
                j = text.find("'", i + 2)
                i = j + 1 if j != -1 else n
            else:
                i += 1
        elif c == '`' and depth == 0:
            j = text.find('`', i + 1)
            if j == -1:  # unterminated: left as it is
                i += 1
            else:
                yield i, j + 1, 'quote', text[i + 1:j]
                i = j + 1
        elif depth == 0 and (c in 'nl#'):
            m = DIRECTIVE.match(text, i)
            if m and (i == 0 or not IDENT_CHAR.match(text[i - 1])):
                yield m.start(), m.end(), m.group(1), m.group(2)
                i = m.end()
            else:
                i += 1
        else:
            i += 1


class Inliner:
    def __init__(self, root):
        self.root = root
        self.loaded = set()

    def resolve(self, fname, origin):
        path = os.path.normpath(os.path.join(self.root, fname))
        if not os.path.isfile(path):
            sys.exit('error: no such file: %s (loaded from %s)' % (fname, origin))
        return path

    def inline(self, path, out):
        with open(path) as f:
            text = f.read()
        pos = 0
        for start, end, kind, arg in directives(text):
            out.write(text[pos:start])
            pos = end
            if kind == 'quote':
                out.write('(' + quotexpander(arg) + ')')
                continue
            target = self.resolve(arg, path)
            if kind == 'needs' and target in self.loaded:
                out.write('(* already loaded: %s *)' % arg)
                continue
            if kind != '#use':
                self.loaded.add(target)
            out.write('(* inlined: %s *)\n' % arg)
            self.inline(target, out)
            out.write('\n(* end: %s *)' % arg)
        out.write(text[pos:])


def main():
    ap = argparse.ArgumentParser(
        description='Inline the load directives of an .ml file, recursively.')
    ap.add_argument('input')
    ap.add_argument('-o', '--output', help='output file (default: stdout)')
    args = ap.parse_args()

    inliner = Inliner(str(CANDLE_ROOT))
    inliner.loaded.add(os.path.abspath(args.input))
    out = open(args.output, 'w') if args.output else sys.stdout
    try:
        # Like a regression test session: hol.ml is loaded first.
        out.write('(* inlined: hol.ml *)\n')
        inliner.inline(str(CANDLE_ROOT / 'hol.ml'), out)
        out.write('\n(* end: hol.ml *)\n')
        inliner.inline(args.input, out)
    finally:
        if args.output:
            out.close()


if __name__ == '__main__':
    main()
