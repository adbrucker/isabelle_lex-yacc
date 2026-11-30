(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory BibTeX_Tests
  imports Bibtex2html
begin

section\<open>Tests of the Parser and of the Conversions\<close>

ML\<open>
fun check name b = if b then () else error ("FAILED: " ^ name)

val ctxt = \<^context>
fun parse s =
  (case BibTeX_Parse.parse_quiet BibTeX_Parse.Entry_Bib ctxt (Input.string s) of
     SOME (BibTeX_Ast.Bib objs) => objs
   | _ => error "no database")
fun rejected s = (ignore (parse s); false) handle BibTeX_Parse.Rejected _ => true
\<close>

subsection\<open>The grammar\<close>

ML\<open>
local open BibTeX_Ast in
(* the four kinds of object, braces and parentheses, an optional trailing comma *)
val objs = parse
  "junk @string{x = \"X\"} @preamble(\"p\")\n@Article{k1, title = {T}, year = 2020,}\n\
  \@misc(k2, note = x # { and } # \"y\")\n@comment{ c {nested} }\n@book{k3}"
val _ = check "six objects" (length objs = 6)
val _ = check "string" (case nth objs 0 of String {name, ...} => ident_name name = "x" | _ => false)
val _ = check "preamble with parens"
          (case nth objs 1 of Preamble {parens, ...} => parens | _ => false)
val _ = check "entry type as written, key, fields"
          (case nth objs 2 of
             Entry {kind, key, fields, ...} =>
               ident_name kind = "Article" andalso ident_name key = "k1" andalso length fields = 2
           | _ => false)
val _ = check "concatenation"
          (case nth objs 3 of
             Entry {fields = [Field (_, [Macro _, Braced (" and ", _), Quoted ("y", _)], _)], ...} =>
               true
           | _ => false)
val _ = check "comment" (case nth objs 4 of Comment (t, _) => String.isSubstring "nested" t
                                          | _ => false)
end

(* keys with the characters of real keys *)
val _ = check "dblp key"
          (case parse "@article{DBLP:journals/jar/Doe25, year = 2025}" of
             [BibTeX_Ast.Entry {key, ...}] => BibTeX_Ast.ident_name key = "DBLP:journals/jar/Doe25"
           | _ => false)
(* braces nest in values; a quoted value may contain braces and quotes in braces *)
val _ = check "nested braces"
          (case parse "@misc{k, title = {a {b {c}} d}, note = \"x {\"} y\"}" of
             [BibTeX_Ast.Entry {fields = [f1, f2], ...}] =>
               BibTeX_Pp.pp_value (BibTeX_Ast.field_value f1) = "{a {b {c}} d}" andalso
               BibTeX_Pp.pp_value (BibTeX_Ast.field_value f2) = "\"x {\"} y\""
           | _ => false)
(* "%" comments between objects and between fields *)
val _ = check "percent comments"
          (length (parse "% one\n@misc{a,\n % two\n note = {n} % three\n}\n% four") = 1)

(* rejected *)
val _ = check "no key" (rejected "@article{, title = {T}}")
val _ = check "missing =" (rejected "@article{k, title {T}}")
val _ = check "unclosed value" (rejected "@article{k, title = {T}")
val _ = check "unclosed object" (rejected "@article{k, title = {T},")
val _ = check "mismatched delimiters" (rejected "@article(k, title = {T}}")
val _ = check "two commas" (rejected "@article{k,, title = {T}}")
val _ = check "@ without type" (rejected "@ {k}")
\<close>

bibtex_reject\<open>@article{k title = {T}}\<close>

subsection\<open>The pretty printer\<close>

ML\<open>
val _ = check "pp"
  (BibTeX_Pp.pp_root (BibTeX_Ast.Bib (parse "@article{k,author={A}, year=2020}")) =
   "@article{k,\n  author = {A},\n  year   = 2020\n}")
(* printing and reading again gives the same text *)
val db = File.read (Path.append (Resources.master_directory \<^theory>) \<^path>\<open>examples/sample.bib\<close>)
val printed = BibTeX_Pp.pp_root (BibTeX_Ast.Bib (parse db))
val _ = check "pp is a fixpoint" (BibTeX_Pp.pp_root (BibTeX_Ast.Bib (parse printed)) = printed)
\<close>

subsection\<open>LaTeX to HTML\<close>

ML\<open>
val h = Bibtex_Html.latex_to_html
val u = Bibtex_Html.utf8
val _ = check "accents" (h "G{\\\"o}del" = "G" ^ u 0xF6 ^ "del")
val _ = check "accent without braces" (h "\\'e\\`a" = u 0xE9 ^ u 0xE0)
val _ = check "accent with argument" (h "Fran{\\c c}ois" = "Fran" ^ u 0xE7 ^ "ois")
val _ = check "caron" (h "\\v{s}" = u 0x161)
val _ = check "dotless i" (h "\\'{\\i}" = u 0xED)
val _ = check "combining fallback" (h "\\\"{w}" = "w" ^ u 0x308)
val _ = check "letters" (h "\\ss{} \\O" = u 0xDF ^ " " ^ u 0xD8)
val _ = check "dashes" (h "1--2---3" = "1" ^ u 0x2013 ^ "2" ^ u 0x2014 ^ "3")
val _ = check "quotes" (h "``a''" = u 0x201C ^ "a" ^ u 0x201D)
val _ = check "tie" (h "a~b" = "a&nbsp;b")
val _ = check "braces dropped" (h "{Isabelle/PIDE}" = "Isabelle/PIDE")
val _ = check "emph" (h "\\emph{x}" = "<em>x</em>")
val _ = check "switch" (h "{\\bf x} y" = "<b>x</b> y")
val _ = check "escapes" (h "a \\& b < c" = "a &amp; b &lt; c")
val _ = check "math" (h "$O(n^2)$" = "<span class=\"math\">O(n<sup>2</sup>)</span>")
(* as in TeX, the blanks after a command name are dropped *)
val _ = check "math symbols" (h "$\\alpha \\le \\beta$" =
                              "<span class=\"math\">" ^ u 0x3B1 ^ u 0x2264 ^ u 0x3B2 ^ "</span>")
val _ = check "operator" (h "$\\log n$" =
                          "<span class=\"math\"><span class=\"op\">log</span>&#8239;n</span>")
val _ = check "url" (h "\\url{https://a.b/c}" = "<a href=\"https://a.b/c\">https://a.b/c</a>")
val _ = check "logo" (h "{\\LaTeX} and \\BibTeX" = "LaTeX and BibTeX")
val _ = check "unknown command keeps its argument" (h "\\foo{bar}" = "bar")
val _ = check "Isabelle symbol" (h "\<alpha>" = u 0x3B1)
\<close>

subsection\<open>Names\<close>

ML\<open>
fun n s = map Bibtex_Html.display_name (Bibtex_Html.names s)
val _ = check "First Last" (n "Jane Doe" = ["Jane Doe"])
val _ = check "Last, First" (n "Doe, Jane" = ["Jane Doe"])
val _ = check "von" (n "Ludwig van der Berg" = ["Ludwig van der Berg"])
val _ = check "von, comma" (n "van der Berg, Ludwig" = ["Ludwig van der Berg"])
val _ = check "Jr" (n "Ford, Jr., Henry" = ["Henry Ford, Jr."])
val _ = check "and, AND" (n "A B and C D AND E F" = ["A B", "C D", "E F"])
val _ = check "braced and" (n "{Barnes and Noble} and X Y" = ["{Barnes and Noble}", "X Y"])
val _ = check "others" (Bibtex_Html.is_others (List.last (Bibtex_Html.names "A B and others")))
val _ = check "special character is upper case"
          (#last (hd (Bibtex_Html.names "Kurt {\\\"O}del")) = "{\\\"O}del")
val _ = check "single word" (n "Plato" = ["Plato"])
\<close>

subsection\<open>Links\<close>

ML\<open>
val _ = check "JabRef file" (Bibtex_Html.file_links "Preprint:papers/a.pdf:PDF" = [("PDF", "papers/a.pdf")])
val _ = check "Mendeley file" (Bibtex_Html.file_links ":C\\:/x.pdf:pdf" = [("PDF", "C:/x.pdf")])
val _ = check "plain URL as file"
          (Bibtex_Html.file_links "http://a.b/p.ps.gz" = [("PS", "http://a.b/p.ps.gz")])
val _ = check "two files"
          (length (Bibtex_Html.file_links "a:a.pdf:PDF;b:b.ps:PS") = 2)
val _ = check "url text" (Bibtex_Html.url_text "{https://a.b/x\\_y\\%20}" = "https://a.b/x_y%20")
val _ = check "relative" (Bibtex_Html.relative "../" "p.pdf" = "../p.pdf" andalso
                          Bibtex_Html.relative "../" "https://x" = "https://x" andalso
                          Bibtex_Html.relative "../" "//a.b/p" = "https://a.b/p" andalso
                          Bibtex_Html.relative "../" "/abs/p.pdf" = "file:///abs/p.pdf")
\<close>

end
