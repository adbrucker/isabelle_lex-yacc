# bibtex2html: BibTeX databases in Isabelle/PIDE, and as web pages

A small member of the Isabelle PL DocMod Toolkit: BibTeX databases as document models, and their
conversion to HTML in the style of the [dblp](https://dblp.org) computer science bibliography.

* **Parsing** with `ml_lex_yacc_state` of the BibTeX grammar (Patashnik's *BibTeXing*, made
  precise by N. H. F. Beebe's grammar for `bibparse`/`bibclean`): entries (braces or parentheses,
  an optional trailing comma), `@string`, `@preamble`, `@comment`, values concatenated with `#`
  from braced and quoted strings, numbers and macros. The lexer is context-sensitive as BibTeX's
  own is (see `BibTeX_Parser.thy`).
* **Binding**: keys and string definitions are reported as definitions; macros (with the
  predefined month abbreviations `jan` ... `dec`) and the targets of `crossref` are hyperlinked
  to them. Warnings for undefined macros, unknown `crossref` targets, fields given twice and the
  fields the standard styles require (looking through `crossref`); an error for a repeated key.
* **Comments and antiquotations** in `%` comments (between objects and between fields), attached
  to the next object or field, with navigation and levels as in the other members. As BibTeX 0.99
  itself has no comments and takes every `@` for the start of an object, this is for the tools
  that know `%` (biber, bibtool, JabRef, ...) and for this front-end.
* **HTML** (`bibtex2html`), in the style of dblp's person pages: entries grouped by year,
  newest first, a coloured square and a number per kind (`[j3]`: journal articles, `c` conference papers, `b` books and theses, `e`
  editorship, `p` parts of books, `i` other), authors as "First von Last" (the `person` of the
  page set darker, the others grey), bold title, venue, pages, year, note. A row of small links
  leads to what the fields name: `doi`, `url`, `eprint` with `archiveprefix =
  arXiv`, `pdf`, `ps`, `slides`, `file` (JabRef/Mendeley format). An entry with an `abstract`
  gets a page of its own (the entry, the abstract, its BibTeX source), linked from the list. Every
  entry links to its BibTeX source as a file, a database of its own (the `@string`s it uses, the
  entry, its `crossref`). The
  LaTeX of the values (accents, special letters, `\emph` and friends, dashes, quotes, ties,
  `\url`, `\href`, simple math) is converted to HTML; `crossref` fields are inherited.
* **Document antiquotation** `@{bibtex [options] "<text>"}` with the options of the family
  (`display`, `checking_level`, `numbering`, `size`, `indent`, `margin`).

## Commands

| Command | |
|---|---|
| `bibtex ‹...›` | read a database written in the theory, check it, add its entries to `benv` |
| `bibtex_load "f.bib"` | the same for a file (Isabelle's own `bibtex_file` is a different command) |
| `bibtex_reject ‹...›` | succeeds if the text is *not* a database (negative tests) |
| `bibtex2html [title = "...", person = "..."] "path" [exports "Thy#0" ...]` | writes `path.html`, `path.css`, `path_abstracts/*.html` and `path_bibtexs/*.bib` |
| `bibtex_export [verbatim] "path" exports "Thy#0" ...` | writes stored databases back as `path.bib` |
| `reset_benv`, `set_benv_default`, `setup_backend ‹f›` | as in the other members |

Paths are relative to the theory's directory; relative links in `file`, `pdf`, ... are relative to
the page.

## Filters

The steps of `bibtex2html` are ML functions, so a filter on the AST goes in between:

```sml
Bibtex2html.objects thy                (* the entry objects of benv, in reading order *)
|> filter my_filter                    (* Position.T BibTeX_Ast.object -> bool *)
|> Bibtex2html.generate thy {path = "out/pubs", title = "Publications", person = NONE}
```

`Bibtex2html.resolve` gives the entries with their field texts (macros expanded, `crossref`
inherited), `Bibtex2html.write` writes a list of those; `Bibtex_Html` (`bibtex_html.ML`) has the
conversions (`latex_to_html`, `names`, `page`, `css`).

## Files

| File | |
|---|---|
| `bibtex_ast.ML`, `bibtex_pp.ML`, `BibTeX_Ast.thy` | the abstract syntax and its printer |
| `BibTeX_Parser.thy` | lexer, grammar (`ml_lex_yacc_state`), the parse driver |
| `BibTeX_Env.thy` | `benv`: strings, entries, stored databases |
| `BibTeX_AnaEval.thy` | analysis: definitions, uses, checks, antiquotations |
| `BibTeX.thy` | the commands and the document antiquotation |
| `bibtex_html.ML`, `Bibtex2html.thy` | the conversion to HTML and the command `bibtex2html` |
| `BibTeX_Tests.thy`, `BibTeX_Cmd_Tests.thy`, `BibTeX_Listing_Tests.thy` | tests |
| `examples/sample.bib` | an invented database; the tests turn it into `output/sample.html` |
| `examples/wolff.bib`, `examples/Wolff.thy` | a real-world database (B. Wolff's publications) and the session `Bibtex2html_Examples` that checks it and writes `output/wolff.html` |

## Building

From the toolkit folder (the AFP must be registered as a component of Isabelle):

```sh
isabelle build -d . Bibtex2html
```

The tests write `output/sample.html` (git-ignored); open it in a browser to see the result.
The real-world example is a session of its own, so that the tests do not depend on it:

```sh
isabelle build -d . Bibtex2html_Examples
```

writes `output/wolff.html`; opened in Isabelle/jEdit, `examples/Wolff.thy` shows the warnings on
the database at their positions.
