# FLIP

A small English-like scripting language and its interpreter, with a browser playground and a grammar page.

Site: https://molkars.github.io/flip-lang/

- `docs/flip.py` is the interpreter, extracted from my CSCI 460 Assignment 1 file. One change from the original: `except-on a, b` now matches every listed tag (the original only matched the last one).
- `docs/playground.html` runs it in the browser with [Pyodide](https://pyodide.org/) (CPython compiled to WebAssembly, vendored in `docs/pyodide/`).
- `docs/grammar.html` is the grammar, read off the parser.

Run locally: `python3 -c "import sys; sys.path.insert(0,'docs'); import flip; flip.run('x.flip', open('docs/examples/hello.flip').read())"`
