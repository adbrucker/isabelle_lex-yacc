(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory Doc_Listing_Tests
  imports Doc_Listing
begin

section\<open>Tests of the Language-Independent Part of the Listings\<close>

text\<open>
  The scanner, the layout, the numbering and the options of \<^verbatim>\<open>Doc_Listing.thy\<close>, with a small
  language of C-like lexical conventions. The tests of the antiquotations of the front-ends
  (\<open>*_Listing_Tests.thy\<close>) have the layers above.
\<close>

ML\<open>
local
  open Doc_Listing

  val c_like : lang =
    {keyword = keywords_of ["if", "while", "int"], word_start = is_word_start,
     word_char = is_word_char, line_comments = ["//"], line_start_comments = ["#"],
     block_comments = [("/*", "*/")], nested = false,
     quotes = [{quote = "\"", escape = "\\", multiline = false}]}

  fun scan_with l antiq txt =
    coalesce (scan_listing "T" l antiq (Symbol_Pos.explode (txt, Position.none)))
  val scan = scan_with c_like

  fun assert msg b = if b then () else error ("Doc_Listing test: " ^ msg)
  fun fails f = (f (); false) handle ERROR _ => true
in

(* classes: keywords, comments, strings; words that only start like keywords *)
val _ = assert "classes"
  (scan false "if (x) { // c\n  int y = \"a\\\"b\"; /* m\nm2 */ }" =
     [Seg (Keyword, "if"), Seg (Plain, " (x) { "), Seg (Comment, "// c"), Nl,
      Seg (Plain, "  "), Seg (Keyword, "int"), Seg (Plain, " y = "), Seg (String, "\"a\\\"b\""),
      Seg (Plain, "; "), Seg (Comment, "/* m"), Nl, Seg (Comment, "m2 */"), Seg (Plain, " }")])
val _ = assert "prefix of a keyword"
  (scan false "iffy int2 if" =
     [Seg (Plain, "iffy int2 "), Seg (Keyword, "if")])
val _ = assert "numbers are no words"
  (scan false "0x1if 12" = [Seg (Plain, "0x1if 12")])

(* the line-start comment is one at the start of a line only; tabs become blanks *)
val _ = assert "line start"
  (scan false "#x\n a # b\n\tint" =
     [Seg (Comment, "#x"), Nl, Seg (Plain, " a # b"), Nl, Seg (Plain, "    "), Seg (Keyword, "int")])

(* an unclosed string is no string; strings stop at the end of the line *)
val _ = assert "unclosed string"
  (scan false "a \"b\nc\"" =
     [Seg (Plain, "a \"b"), Nl, Seg (Plain, "c\"")])

(* comments nest, if they do in the language *)
val nesting : lang = {keyword = K false, word_start = is_word_start, word_char = is_word_char,
  line_comments = [], line_start_comments = [], block_comments = [("/*", "*/")], nested = true,
  quotes = []}
val _ = assert "nested"
  (scan_with nesting false "/* a /* b */ c */ x"
     = [Seg (Comment, "/* a /* b */ c */"), Seg (Plain, " x")])
val _ = assert "not nested"
  (scan false "/* a /* b */ c */" =
     [Seg (Comment, "/* a /* b */"), Seg (Plain, " c */")])

(* multi-line strings, escapes *)
val raw : lang = {keyword = K false, word_start = is_word_start, word_char = is_word_char,
  line_comments = [], line_start_comments = [], block_comments = [], nested = false,
  quotes = [{quote = "`", escape = "", multiline = true}]}
val _ = assert "raw string"
  (scan_with raw false "a `b\nc` d"
     = [Seg (Plain, "a "), Seg (String, "`b\nc`"), Seg (Plain, " d")])

(* antiquotations in comments: not looked at at level 0, looked at else *)
val tm = "x // @ term \<open>(8::nat) * 4\<close> done"
val _ = assert "level 0: text"
  (scan false tm = [Seg (Plain, "x "), Seg (Comment, "// @ term \<open>(8::nat) * 4\<close> done")])
val _ = assert "term"
  (case scan true tm of
     [Seg (Plain, "x "), Seg (Comment, "// @ term "), Inner {tag = "term", body}, Seg (Comment, " done")] =>
       text_of body = "\<open>(8::nat) * 4\<close>"
   | _ => false)
val _ = assert "type, with navigation and level"
  (case scan true "/* @type[u](2) \<open>nat\<close> */" of
     [Seg (Comment, "/* @type[u](2) "), Inner {tag = "type", ...}, Seg (Comment, " */")] => true
   | _ => false)
val _ = assert "ML is not supported" (fails (fn () => scan true "// @ ML \<open>1\<close>"))
val _ = assert "a bodyless tag after the opener" (fails (fn () => scan true "//@ highlight"))
val _ = assert "a bodyless tag elsewhere is text"
  (scan true "// see @highlight" = [Seg (Comment, "// see @highlight")])
val _ = assert "an at sign is no antiquotation"
  (scan true "// me@example.com" = [Seg (Comment, "// me@example.com")])
val _ = assert "the quoted body, after the opener only"
  (case scan true "//@ term \"x + 1\"" of
     [Seg (Comment, "//@ term "), Inner {tag = "term", ...}] => true
   | _ => false)
val _ = assert "the quoted body elsewhere is text"
  (scan true "// a @term \"x\"" = [Seg (Comment, "// a @term \"x\"")])

(* lines *)
val _ = assert "trim"
  (map (map (fn Seg (_, s) => s | _ => "?"))
     (trim_lines (split_lines (scan false "\n\n a\n\nb\n\n  \n"))) = [[" a"], [], ["b"]])

(* inline text: one line, blanks collapsed *)
val _ = assert "inline"
  (inline_segs (scan false "  if   (x)\n\n  int  ") =
     [Seg (Keyword, "if"), Seg (Plain, " (x) "), Seg (Keyword, "int")])

(* the layout *)
local
  val ctxt = Proof_Context.init_global \<^theory>
  fun lay display size start txt =
    let
      val (t, n) =
        layout ctxt {display = display, size = size, start = start, antiq = true, name = "T",
                     lang = c_like, syms = Symbol_Pos.explode (txt, Position.none),
                     indent = 0, margin = 76}
    in (latex_source t, n) end
  fun has sub s = String.isSubstring sub s
in
val (inline_text, n1) = lay false "normal" NONE "if (x) // c"
val _ = assert "inline text"
  (n1 = 1 andalso has "\\isatt{" inline_text andalso has "\\isalistingkeyword{if}" inline_text
   andalso has "\\isalistingcomment{" inline_text andalso not (has "isabellett" inline_text))
val (block, n2) = lay true "large" (SOME 7) "if (x)\n  int y;\n"
val _ = assert "block"
  (n2 = 2 andalso has "\\begin{isabellett}" block andalso has "\\end{isabellett}" block
   andalso has "\\large " block andalso has "upshape 7}" block andalso has "upshape 8}" block
   andalso has "\\isanewline" block)
val (plain_block, _) = lay true "normal" NONE "if (x)"
val _ = assert "no numbers, normal size"
  (not (has "upshape" plain_block) andalso not (has "\\large" plain_block)
   andalso not (has "\\tiny" plain_block))
val (tiny, _) = lay false "tiny" NONE "x"
val _ = assert "tiny" (has "\\tiny " tiny)
val (termed, _) = lay true "normal" NONE "// @ term \<open>(8::nat) * 4\<close>"
val _ = assert "a term with the layout of terms" (has "\\isa{" termed andalso has "isacharasterisk" termed)
val _ = assert "symbols are encoded"
  (has "isasymalpha" (#1 (lay false "normal" NONE "\<alpha>")))
end

(* indent and margin *)
local
  val ctxt = Proof_Context.init_global \<^theory>
  fun lay start indent margin txt =
    let
      val (t, n) =
        layout ctxt {display = true, size = "normal", start = start, antiq = true, name = "T",
                     lang = c_like, syms = Symbol_Pos.explode (txt, Position.none),
                     indent = indent, margin = margin}
    in (latex_source t, n) end
  fun has sub s = String.isSubstring sub s
  (* the occurrences of "sub" in "s" *)
  fun count sub s =
    let
      fun loop ss n =
        (case Substring.position sub ss of
           (_, rest) =>
             if Substring.isEmpty rest then n
             else loop (Substring.triml (size sub) rest) (n + 1))
    in loop (Substring.full s) 0 end
  fun texts line = map (fn Seg (_, s) => s | Inner _ => "<inner>" | Nl => "<nl>") line
  val long = "  int x = aaaa + bbbb + cccc + dddd; // a comment that is long"
in
val (shifted, _) = lay NONE 4 76 "if (x)"
val _ = assert "indent" (has "\\leftskip=\\dimexpr 4\\fontdimen2\\font" shifted)
val _ = assert "no indent" (not (has "leftskip" (#1 (lay NONE 0 76 "if (x)"))))
val _ = assert "short lines stay" (count "\\isanewline" (#1 (lay NONE 0 76 long)) = 0)
val (broken, n) = lay (SOME 1) 0 30 long
val _ = assert "margin breaks" (count "\\isanewline" broken >= 1 andalso n = 1)
val _ = assert "continuations have no number"
  (has "upshape 1}" broken andalso not (has "upshape 2}" broken) andalso has "upshape }" broken)
val _ = assert "indent counts against the margin"
  (count "\\isanewline" (#1 (lay NONE 20 50 long)) > count "\\isanewline" (#1 (lay NONE 0 50 long)))
(* the breaking itself: at blanks, the continuation indented by the line's indentation and two *)
val _ = assert "break_line"
  (map texts (break_line 20 (coalesce (scan false long))) =
     [["  ", "int", " x = aaaa +"], ["    bbbb + cccc +"], ["    dddd; ", "// a"],
      ["    ", "comment that is"], ["    ", "long"]])
val _ = assert "a long word is cut"
  (map (String.concat o texts) (break_line 10 (scan false "abcdefghijklmnopqrstuvwxyz")) =
     ["abcdefghij", "  klmnopqr", "  stuvwxyz"])
val _ = assert "no breaks within the width"
  (length (break_line 76 (coalesce (scan false long))) = 1)
end

(* the numbering: offsets order the listings, a listing is counted once however often it is
   evaluated, a new epoch starts again *)
local
  val ctxt = Proof_Context.init_global \<^theory>
  fun at n txt =
    Input.source true txt
      (Position.of_properties [("offset", Int.toString n)], Position.none)
  val a = at 10 "first"
  val b = at 40 "second"
  val c = at 25 "between"
in
val _ = assert "numbering: first" (first_number ctxt a 3 = 1)
val _ = assert "numbering: after" (first_number ctxt b 2 = 4)
val _ = assert "numbering: evaluated again" (first_number ctxt b 2 = 4 andalso first_number ctxt a 3 = 1)
val _ = assert "numbering: in between" (first_number ctxt c 5 = 4)
val _ = assert "numbering: and then" (first_number ctxt b 2 = 9)
val _ = assert "numbering: a longer listing" (first_number ctxt a 6 = 1 andalso first_number ctxt c 5 = 7)
val ctxt' = Proof_Context.init_global (new_epoch \<^theory>)
val _ = assert "numbering: a new epoch" (first_number ctxt' b 2 = 1)
val _ = assert "numbering: the old epoch is as it was" (first_number ctxt b 2 = 12)
end

(* the options *)
val _ = assert "level" (fails (fn () => set_checking_level "3") andalso fails (fn () => set_checking_level "-1")
  andalso fails (fn () => set_checking_level "x"))
val _ = assert "level 0 to 2"
  (map (fn s => Config.get (set_checking_level s (Proof_Context.init_global \<^theory>)) checking_level_cfg)
     ["0", "1", "2"] = [0, 1, 2])
val _ = assert "size" (fails (fn () => set_size "huge") andalso
  Config.get (set_size "large" (Proof_Context.init_global \<^theory>)) size_cfg = "large")
val _ = assert "numbering option"
  (Config.get (set_numbering "" (Proof_Context.init_global \<^theory>)) numbering_cfg
   andalso not (Config.get (set_numbering "false" (Proof_Context.init_global \<^theory>)) numbering_cfg)
   andalso fails (fn () => set_numbering "maybe"))
val _ = assert "defaults"
  (let val ctxt = Proof_Context.init_global \<^theory>
   in Config.get ctxt checking_level_cfg = 1 andalso not (Config.get ctxt numbering_cfg)
      andalso Config.get ctxt size_cfg = "normal" end)

end
\<close>

text\<open>The options as the antiquotation parser sees them: the names are registered.\<close>

ML\<open>
val _ = Document_Antiquotation.check_option (Proof_Context.init_global \<^theory>)
          ("checking_level", Position.none)
val _ = Document_Antiquotation.check_option (Proof_Context.init_global \<^theory>)
          ("numbering", Position.none)
val _ = Document_Antiquotation.check_option (Proof_Context.init_global \<^theory>)
          ("size", Position.none)
\<close>

end
