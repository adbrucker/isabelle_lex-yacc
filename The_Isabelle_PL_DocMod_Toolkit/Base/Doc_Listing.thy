(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 *
 * * Redistributions of source code must retain the above copyright notice, this
 *
 * * Redistributions in binary form must reproduce the above copyright notice,
 *   this list of conditions and the following disclaimer in the documentation
 *   and/or other materials provided with the distribution.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
 * AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
 * ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
 * LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
 * CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
 * SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
 * INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
 * CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
 * ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
 * POSSIBILITY OF SUCH DAMAGE.
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory Doc_Listing
  imports Main
begin

section\<open>Program Listings in Documents: the Document Antiquotation of a Language Instance\<close>

text\<open>
  Every front-end of the Isabelle PL DocMod Toolkit registers a \<^emph>\<open>document antiquotation\<close>
  \<open>@{X [options] "<text>"}\<close> (\<open>X\<close> being the name of the language) that typesets a fragment of the
  language in a document, with the layout of program listings. This theory is the part that does not
  depend on the language: the options, the scanner that recognises keywords, comments and strings,
  the generation of the LaTeX text and the numbering of lines. A language instance contributes the
  description of its lexical conventions (\<open>lang\<close>) and a \<open>checker\<close> that reads the fragment with its own
  parser (\<open>Doc_Listing.setup\<close>, see for instance \<^verbatim>\<open>ARM.thy\<close>).

  \<^descr> The options are the standard option \<open>display\<close> (boolean, by default false) and
  \<^enum> \<open>checking_level\<close>, an integer, 0 (the text is not read: it is set as it stands), 1 (the text is read
    by the parser of the language: a syntax error is an error of the document) or 2 (syntax and
    context checking: the analysis of the language, with the hyperlinking, is run on the environment
    of the language as it stands at that point of the theory; the result is discarded); the default
    is 1;
  \<^enum> \<open>numbering\<close>, a boolean, by default false: the lines of a displayed fragment are numbered. The
    numbering goes on from one fragment to the next of a theory and starts from 1 again after each
    initialisation of the environment of the language (\<open>reset_Xenv\<close>), and in each theory;
  \<^enum> \<open>size\<close>, one of \<open>tiny\<close>, \<open>normal\<close> and \<open>large\<close>, by default \<open>normal\<close>;
  \<^enum> \<open>indent\<close> and \<open>margin\<close>, the standard options of Isabelle (integers, by default 0 and the
    system option \<open>thy_output_margin\<close>, 76): with \<open>display\<close>, \<open>indent\<close> shifts the block from the left
    margin by that many blanks of the typewriter font (the numbers of the lines with it), and a line
    that is longer than \<open>margin\<close> (the indent included) is broken at a blank; its continuation has the
    indentation of the line and two blanks more, and no number. The width is counted in symbols, and
    an antiquotation for a term in a comment counts as long as its text: this is an approximation.

  Without \<open>display\<close> the fragment is shown inline, as the pretty printer of the language prints the
  tree it has been read to (with \<open>checking_level\<close> 0 there is no tree: the text as it stands, in one
  line); with \<open>display\<close> it is a block in which the text stands as it has been written.

  The layout is inspired by the \<^verbatim>\<open>listings\<close> package of LaTeX without using it, so as not to enlarge
  the LaTeX footprint of a document: the macros of \<^verbatim>\<open>isabelle.sty\<close> do. Keywords come in the keyword
  style of Isabelle (\<^verbatim>\<open>\isakeyword\<close>, which a document may redefine), and in the colour that Isabelle/jEdit
  and the HTML of Isabelle give to them (\<open>#006699\<close>) if the package \<^verbatim>\<open>xcolor\<close> is there (a colour that
  the document sets in \<^verbatim>\<open>\isakeyword\<close> wins); comments are set in italics, with \<^verbatim>\<open>xcolor\<close> in the colour
  of the comments of Isabelle (\<open>#CC0000\<close>); the rest is in the typewriter style of Isabelle.

  The comments of a fragment can carry antiquotations of the language (\<open>@ term \<open>...\<close>\<close>). The
  \<^emph>\<open>term\<close> and \<^emph>\<open>type\<close> antiquotations are set with the standard layout of terms and types of Isabelle
  (that of \<open>@{term ...}\<close> and \<open>@{typ ...}\<close>); every other antiquotation is an error here: it is not
  supported in a document (with \<open>checking_level\<close> 0 nothing is looked at, and everything is text).
\<close>

subsection\<open>Options\<close>

ML\<open>
structure Doc_Listing =
struct

val checking_level_cfg = Config.declare_int ("listing_checking_level", Position.none) (K 1)
val numbering_cfg = Config.declare_bool ("listing_numbering", Position.none) (K false)
val size_cfg = Config.declare_string ("listing_size", Position.none) (K "normal")

val sizes = ["tiny", "normal", "large"]

fun set_checking_level s =
  let val n = Document_Antiquotation.integer s
  in
    if 0 <= n andalso n <= 2 then Config.put checking_level_cfg n
    else error ("Bad checking_level " ^ quote s ^ ": 0, 1 or 2 expected")
  end

fun set_numbering s = Config.put numbering_cfg (Document_Antiquotation.boolean s)

fun set_size s =
  if member (op =) sizes s then Config.put size_cfg s
  else error ("Bad size " ^ quote s ^ ": " ^ commas_quote sizes ^ " expected")

(* Numbering restarts after each initialisation of the environment of a language: the number of the
   epoch is part of the theory (the commands "reset_Xenv" of the front-ends start a new one). *)
structure Epoch = Theory_Data
  (type T = int
   val empty = 0
   val merge = Int.max)

fun new_epoch thy = Epoch.put (serial ()) thy

end
\<close>

setup\<open>
  Document_Antiquotation.setup_option \<^binding>\<open>checking_level\<close>
    (Doc_Listing.set_checking_level)
  #> Document_Antiquotation.setup_option \<^binding>\<open>numbering\<close> (Doc_Listing.set_numbering)
  #> Document_Antiquotation.setup_option \<^binding>\<open>size\<close> (Doc_Listing.set_size)
\<close>

subsection\<open>The Lexical Description of a Language\<close>

text\<open>
  A \<open>lang\<close> says what the scanner needs to know, as the language definitions of \<^verbatim>\<open>listings\<close> do: when
  a word is a keyword, which words there are, what comments and strings look like.
\<close>

ML\<open>
structure Doc_Listing =
struct
open Doc_Listing

type quote = {quote : string, escape : string, multiline : bool}

type lang =
  {keyword : string -> bool,            (* a word is a keyword *)
   word_start : string -> bool,         (* a symbol can start a word *)
   word_char : string -> bool,          (* a symbol can continue a word *)
   line_comments : string list,         (* up to the end of the line *)
   line_start_comments : string list,   (* up to the end of the line, at the start of a line *)
   block_comments : (string * string) list,
   nested : bool,                       (* block comments nest *)
   quotes : quote list}

fun is_word_start s = Symbol.is_ascii_letter s orelse s = "_"
fun is_word_char s = is_word_start s orelse Symbol.is_ascii_digit s

val default_lang : lang =
  {keyword = K false, word_start = is_word_start, word_char = is_word_char,
   line_comments = [], line_start_comments = [], block_comments = [], nested = false,
   quotes = [{quote = "\"", escape = "\\", multiline = false}]}

fun keywords_of (words : string list) =
  let val tab = Symtab.make_set words in fn w => Symtab.defined tab w end

fun keywords_nocase (words : string list) =
  let val tab = Symtab.make_set (map (String.map Char.toLower) words)
  in fn w => Symtab.defined tab (String.map Char.toLower w) end

(* The pieces of a listing *)
datatype cls = Plain | Keyword | Comment | String

datatype seg =
    Seg of cls * string
  | Nl
  | Inner of {tag : string, body : Symbol_Pos.T list}  (* a "term" or "type" antiquotation *)

type syms = Symbol_Pos.T list

fun starts_with str (syms : syms) : syms option =
  let
    fun m [] r = SOME r
      | m (x :: xs) ((y, _) :: r) = if x = y then m xs r else NONE
      | m _ [] = NONE
  in m (Symbol.explode str) syms end

fun take_while pred (syms : syms) =
  let
    fun loop acc [] = (rev acc, [])
      | loop acc (s :: r) = if pred (#1 s) then loop (s :: acc) r else (rev acc, s :: r)
  in loop [] syms end

fun text_of (syms : syms) = implode (map #1 syms)

fun is_blank s = s = " " orelse s = "\t"
fun is_tag_char s = Symbol.is_ascii_letter s orelse Symbol.is_ascii_digit s orelse s = "_"

(* A cartouche that starts the list: its symbols (the delimiters included) and the rest. *)
fun scan_cartouche (syms : syms) : (syms * syms) option =
  let
    fun loop depth acc [] = NONE
      | loop depth acc ((s as (c, _)) :: r) =
          let
            val depth' =
              if c = Symbol.open_ then depth + 1 else if c = Symbol.close then depth - 1 else depth
          in
            if depth' = 0 then SOME (rev (s :: acc), r) else loop depth' (s :: acc) r
          end
  in
    case syms of
      (c, _) :: _ => if c = Symbol.open_ then loop 0 [] syms else NONE
    | [] => NONE
  end

(* The head of an antiquotation in a comment, "syms" starting with "@": "@ tag[navi](level)", the
   cartouche that follows it (if any), and what remains. *)
fun scan_antiq_head (syms : syms) =
  (case syms of
     [] => NONE
   | at :: r0 =>
      let
        val (b1, r1) = take_while is_blank r0
        val (tag, r2) = take_while is_tag_char r1
        val (navi, r3) =
          (case r2 of
             ("[", _) :: _ =>
               let val (inner, r) = take_while (fn s => s <> "]" andalso s <> "\n") (tl r2)
               in
                 (case r of
                    ("]", _) :: r' => (hd r2 :: inner @ [hd r], r')
                  | _ => ([], r2))
               end
           | _ => ([], r2))
        val (lev, r4) =
          (case r3 of
             ("(", _) :: _ =>
               let val (ds, r) = take_while Symbol.is_ascii_digit (tl r3)
               in
                 (case r of
                    (")", _) :: r' => (hd r3 :: ds @ [hd r], r')
                  | _ => ([], r3))
               end
           | _ => ([], r3))
        val (b2, r5) = take_while is_blank r4
        val head = text_of ([at] @ b1 @ tag @ navi @ lev @ b2)
        (* the body in quotes (only directly after the opener of a comment, in the lexers) is
           made a cartouche *)
        fun quoted ((q as ("\"", p)) :: r) =
              let val (inner, r') = take_while (fn s => s <> "\"" andalso s <> "\n") r
              in
                (case r' of
                   ("\"", _) :: r'' =>
                     SOME (((Symbol.open_, p) :: inner) @ [(Symbol.close, p)], r'')
                 | _ => NONE)
              end
          | quoted _ = NONE
      in
        if null tag orelse not (Symbol.is_ascii_letter (#1 (hd tag))) then NONE
        else
          (case scan_cartouche r5 of
             SOME (cart, rest) =>
               SOME {tag = text_of tag, head = head, body = SOME cart, quoted = false, rest = rest}
           | NONE =>
               (case quoted r5 of
                  SOME (cart, rest) =>
                    SOME {tag = text_of tag, head = head, body = SOME cart, quoted = true,
                          rest = rest}
                | NONE =>
                    SOME {tag = text_of tag, head = text_of ([at] @ b1 @ tag @ navi @ lev),
                          body = NONE, quoted = false, rest = r4}))
      end)

val supported_antiquotations = ["term", "type"]

fun unsupported_antiquotation name tag pos =
  error ("Antiquotation " ^ quote tag ^ " is not supported in a listing of " ^ name ^
    " (only " ^ commas_quote supported_antiquotations ^ " are)" ^ Position.here pos)

(* The scanner. "antiq" tells whether the comments are searched for antiquotations. *)
fun scan_listing name (lang : lang) antiq (syms : syms) : seg list =
  let
    val {keyword, word_start, word_char, line_comments, line_start_comments, block_comments,
         nested, quotes} = lang

    fun emit cls s acc = if s = "" then acc else Seg (cls, s) :: acc

    (* a comment that begins after its opener *)
    fun comment opener closer syms0 acc =
      let
        fun flush buf acc = emit Comment (implode (rev buf)) acc
        fun loop (syms : syms) buf at_start depth acc =
          (case syms of
             [] => (flush buf acc, [])
           | (s, pos) :: rest =>
               let
                 val closed =
                   (case closer of
                      SOME c => if s = "\n" then NONE else starts_with c syms
                    | NONE => NONE)
               in
                 if s = "\n" then
                   (case closer of
                      NONE => (flush buf acc, syms)
                    | SOME _ => loop rest [] false depth (Nl :: flush buf acc))
                 else if is_some closed then
                   let val c = the closer
                   in
                     if depth = 0 then (emit Comment (implode (rev buf) ^ c) acc, the closed)
                     else loop (the closed) (rev (Symbol.explode c) @ buf) false (depth - 1) acc
                   end
                 else if nested andalso is_some closer andalso is_some (starts_with opener syms)
                 then
                   loop (the (starts_with opener syms)) (rev (Symbol.explode opener) @ buf) false
                     (depth + 1) acc
                 else if antiq andalso s = "@" then
                   (case scan_antiq_head syms of
                      SOME {tag, head, body = SOME cart, quoted, rest = rest'} =>
                        if quoted andalso not at_start then loop rest (s :: buf) false depth acc
                        else if member (op =) supported_antiquotations tag then
                          loop rest' [] false depth
                            (Inner {tag = tag, body = cart} :: emit Comment head (flush buf acc))
                        else unsupported_antiquotation name tag pos
                    | SOME {tag, body = NONE, ...} =>
                        if at_start then unsupported_antiquotation name tag pos
                        else loop rest (s :: buf) false depth acc
                    | NONE => loop rest (s :: buf) false depth acc)
                 else loop rest (s :: buf) false depth acc
               end)
      in
        loop syms0 (rev (Symbol.explode opener)) true 0 acc
      end

    fun scan_string (q : quote) (syms : syms) acc =
      (* "syms" starts with the quote *)
      let
        val quote = #quote q and esc = #escape q and multi = #multiline q
        fun loop [] _ = NONE
          | loop ((s, _) :: r) buf =
              if s = "\n" andalso not multi then NONE
              else if s = esc andalso esc <> "" then
                (case r of
                   (s2, _) :: r2 => if s2 = "\n" andalso not multi then NONE
                                    else loop r2 (s2 :: s :: buf)
                 | [] => NONE)
              else if s = quote then SOME (implode (rev (s :: buf)), r)
              else loop r (s :: buf)
      in
        (case loop (tl syms) [quote] of
           SOME (str, rest) => SOME (emit String str acc, rest)
         | NONE => NONE)
      end

    fun comment_at bol (syms : syms) acc =
      let
        fun block (o_, c) = Option.map (fn r => (o_, SOME c, r)) (starts_with o_ syms)
        fun line o_ = Option.map (fn r => (o_, NONE, r)) (starts_with o_ syms)
        val hit =
          (case get_first block block_comments of
             SOME x => SOME x
           | NONE =>
               (case get_first line line_comments of
                  SOME x => SOME x
                | NONE => if bol then get_first line line_start_comments else NONE))
      in
        (case hit of
           SOME (o_, c, r) => SOME (comment o_ c r acc)
         | NONE => NONE)
      end

    fun go [] _ acc = rev acc
      | go ((syms as (s, _) :: rest) : syms) bol acc =
          if s = "\n" then go rest true (Nl :: acc)
          else if s = "\r" then go rest bol acc
          else if is_blank s then go rest bol (emit Plain (if s = "\t" then "    " else s) acc)
          else
            (case comment_at bol syms acc of
               SOME (acc', rest') => go rest' false acc'
             | NONE =>
                 (case get_first (fn q => if s = #quote q then scan_string q syms acc else NONE)
                           quotes of
                    SOME (acc', rest') => go rest' false acc'
                  | NONE =>
                      if word_start s then
                        let
                          val (w, rest') = take_while word_char syms
                          val word = text_of w
                        in go rest' false (emit (if keyword word then Keyword else Plain) word acc)
                        end
                      else if Symbol.is_ascii_digit s then
                        let val (w, rest') = take_while word_char syms
                        in go rest' false (emit Plain (text_of w) acc) end
                      else go rest false (emit Plain s acc)))
  in go syms true [] end

(* neighbours of the same class are one piece *)
fun coalesce (segs : seg list) =
  let
    fun loop acc [] = rev acc
      | loop (Seg (c1, s1) :: acc) (Seg (c2, s2) :: r) =
          if c1 = c2 then loop (Seg (c1, s1 ^ s2) :: acc) r
          else loop (Seg (c2, s2) :: Seg (c1, s1) :: acc) r
      | loop acc (x :: r) = loop (x :: acc) r
  in loop [] segs end

fun split_lines (segs : seg list) : seg list list =
  let
    fun loop cur acc [] = rev (rev cur :: acc)
      | loop cur acc (Nl :: r) = loop [] (rev cur :: acc) r
      | loop cur acc (x :: r) = loop (x :: cur) acc r
  in loop [] [] segs end

fun is_blank_line (line : seg list) =
  forall (fn Seg (Plain, s) => forall_string Symbol.is_blank s | _ => false) line
and forall_string pred s = forall pred (Symbol.explode s)

(* leading and trailing blank lines do not count *)
fun trim_lines (lines : seg list list) =
  lines |> drop_prefix is_blank_line |> rev |> drop_prefix is_blank_line |> rev
and drop_prefix pred xs = snd (chop_prefix pred xs)

end
\<close>

subsection\<open>The Layout\<close>

ML\<open>
structure Doc_Listing =
struct
open Doc_Listing

(* The keyword style of Isabelle (\isakeyword: what the document makes of keywords, bold by
   default), in the colour of the keywords of Isabelle/jEdit and of the HTML of Isabelle
   (keyword1) if the package xcolor is loaded; if the document sets \isakeyword in another colour,
   that one wins. Comments are in italics, and in the colour of the comments of Isabelle
   (comment1) with xcolor. The definitions are repeated with every listing; \providecommand makes
   this harmless. *)
val keyword_macro =
  "\\providecommand{\\isalistingkeyword}[1]{{\\ifcsname colorlet\\endcsname" ^
  "\\textcolor[HTML]{006699}{\\isakeyword{#1}}\\else\\isakeyword{#1}\\fi}}%\n" ^
  "\\providecommand{\\isalistingcomment}[1]{{\\itshape\\ifcsname colorlet\\endcsname" ^
  "\\textcolor[HTML]{CC0000}{#1}\\else#1\\fi}}%\n"

fun enc s = Latex.output_syms s

(* a term or a type with the standard layout of Isabelle: what "@{term ...}" and "@{typ ...}" do *)
fun inner_text ctxt tag (body : Symbol_Pos.T list) : Latex.text =
  let
    val name = if tag = "term" then "term" else "typ"
    val ctxt' = Config.put Document_Antiquotation.thy_output_display false ctxt
    val range = Symbol_Pos.range body
  in
    Document_Antiquotation.evaluate (K []) ctxt'
      (Antiquote.Control {range = range, name = (name, #1 range), body = body})
  end

fun seg_text ctxt (sg : seg) : Latex.text =
  (case sg of
     Seg (Plain, s) => Latex.string (enc s)
   | Seg (String, s) => Latex.string (enc s)
   | Seg (Keyword, s) => Latex.string ("\\isalistingkeyword{" ^ enc s ^ "}")
   | Seg (Comment, s) => Latex.string ("\\isalistingcomment{" ^ enc s ^ "}")
   | Inner {tag, body} => inner_text ctxt tag body
   | Nl => Latex.string " ")

fun size_command "tiny" = "\\tiny "
  | size_command "large" = "\\large "
  | size_command _ = ""

(* the blanks of a piece of plain text are one *)
fun collapse_blanks s =
  let
    fun loop _ [] = []
      | loop prev_blank (c :: r) =
          if Symbol.is_blank c then (if prev_blank then loop true r else " " :: loop true r)
          else c :: loop false r
  in implode (loop false (Symbol.explode s)) end

fun inline_segs (segs : seg list) =
  let
    fun ltrim s = implode (snd (chop_prefix Symbol.is_blank (Symbol.explode s)))
    fun rtrim s = implode (rev (snd (chop_prefix Symbol.is_blank (rev (Symbol.explode s)))))
    fun trim_front trim (Seg (Plain, s) :: r) =
          (case trim s of
             "" => trim_front trim r
           | s' => Seg (Plain, s') :: r)
      | trim_front _ r = r
    val segs' = coalesce (map (fn Nl => Seg (Plain, " ") | x => x) segs)
    val segs'' = coalesce (map (fn Seg (Plain, s) => Seg (Plain, collapse_blanks s) | x => x) segs')
  in segs'' |> trim_front ltrim |> rev |> trim_front rtrim |> rev end

(* Breaking the lines of a displayed listing at the margin, as the option "breaklines" of the
   package listings does. A line is cut into words and blanks (each piece keeps its class); the
   words are put on the line as long as it has room for them; a word that does not fit goes on a
   continuation line, which has the indentation of the line and two more blanks; a word that does
   not fit on a line of its own is cut. The width is counted in symbols; an antiquotation for a
   term counts as long as its text, which is only an approximation of its layout. *)
datatype atom = Word of seg * int | Blank of seg * int

fun atoms_of (line : seg list) =
  let
    fun runs [] = []
      | runs (x :: xs) =
          let
            val b = Symbol.is_blank x
            val (r, rest) = chop_prefix (fn y => Symbol.is_blank y = b) (x :: xs)
          in (b, implode r, length r) :: runs rest end
    fun atoms (Seg (c, s)) =
          map (fn (b, str, w) => if b then Blank (Seg (c, str), w) else Word (Seg (c, str), w))
            (runs (Symbol.explode s))
      | atoms (inner as Inner {body, ...}) = [Word (inner, Int.max (1, length body - 2))]
      | atoms Nl = []
  in maps atoms line end

fun break_line width (line : seg list) : seg list list =
  let
    val atoms = atoms_of line
    val lead = (case atoms of Blank (_, w) :: _ => w | _ => 0)
    val cont = Int.min (lead + 2, width div 2)
    val cont_start = if cont > 0 then [Seg (Plain, Symbol.spaces cont)] else []
    fun fill [] cur _ _ acc = rev (rev cur :: acc)
      | fill (Blank b :: r) cur col pend acc = fill r cur col (pend @ [b]) acc
      | fill (Word (sg, w) :: r) cur col pend acc =
          let
            val pw = Integer.sum (map #2 pend)
            val fresh = col <= cont  (* no word on the line yet *)
            fun place sg' w' = (sg' :: rev (map #1 pend) @ cur, col + pw + w')
          in
            if col + pw + w <= width then
              let val (cur', col') = place sg w in fill r cur' col' [] acc end
            else if not fresh then
              fill (Word (sg, w) :: r) cont_start cont [] (rev cur :: acc)
            else
              (case sg of
                 Seg (c, str) =>
                   let
                     val xs = Symbol.explode str
                     val room = Int.max (1, width - col - pw)
                     val (cur', _) = place (Seg (c, implode (take room xs))) room
                   in
                     fill (Word (Seg (c, implode (drop room xs)), length xs - room) :: r)
                       cont_start cont [] (rev cur' :: acc)
                   end
               | _ => let val (cur', col') = place sg w in fill r cur' col' [] acc end)
          end
  in map coalesce (fill atoms [] 0 [] []) end

(* "start" is the number of the first line if the lines are numbered; "indent" shifts the block
   to the right (by blanks of the typewriter font), "margin" bounds its lines (with the indent). *)
fun layout ctxt {display, size, start, antiq, name, lang, syms, indent, margin}
    : Latex.text * int =
  let
    val segs = scan_listing name lang antiq syms
    val szc = size_command size
  in
    if display then
      let
        val lines = segs |> coalesce |> split_lines |> trim_lines |> map coalesce
        val width = Int.max (10, margin - indent)
        (* the number of a line, NONE for its continuations *)
        val numbered =
          flat (map_index (fn (i, line) =>
            (case break_line width line of
               [] => [(SOME i, [])]
             | l :: ls => (SOME i, l) :: map (pair NONE) ls)) lines)
        val hang = if is_some start then "3.4em" else "1.5em"
        fun one (i, line) =
          Latex.string ("\\hangindent=" ^ hang ^ "\\relax{}") @
          (case start of
             NONE => []
           | SOME n =>
               Latex.string ("\\makebox[2.2em][r]{\\tiny\\upshape " ^
                 (case i of SOME k => Int.toString (n + k) | NONE => "") ^ "}\\ \\ ")) @
          maps (seg_text ctxt) line
        val shift =
          if indent > 0
          then "\\leftskip=\\dimexpr " ^ Int.toString indent ^ "\\fontdimen2\\font\\relax{}"
          else ""
        val body =
          Latex.string (szc ^ shift) @
          flat (separate (Latex.string "\\isanewline\n") (map one numbered))
      in (Latex.string keyword_macro @ Latex.environment "isabellett" body, length lines) end
    else
      let
        val body = Latex.string szc @ maps (seg_text ctxt) (inline_segs segs)
      in (Latex.string keyword_macro @ Latex.macro "isatt" body, 1) end
  end

(* The LaTeX source of a text, as the document system makes it (without its encoding of
   symbols), for tests. *)
fun latex_source (body : Latex.text) : string =
  let
    fun name_of props = the_default "" (Properties.get props Markup.nameN)
    fun tree (XML.Text s) = s
      | tree (XML.Elem ((n, props), b)) =
          if n = Markup.latex_environmentN then
            "\\begin{" ^ name_of props ^ "}%\n" ^ latex_source b ^ "%\n\\end{" ^ name_of props ^ "}"
          else if n = Markup.latex_macroN then "\\" ^ name_of props ^ "{" ^ latex_source b ^ "}"
          else if n = Markup.latex_macro0N then "\\" ^ name_of props
          else latex_source b
  in String.concat (map tree body) end

end
\<close>

subsection\<open>Numbering of Lines\<close>

ML\<open>
structure Doc_Listing =
struct
open Doc_Listing

(* The first number of a listing: the lines of the listings of the same theory and epoch (see
   "new_epoch") that stand in the text before it. The table is keyed by the offset of a listing
   in its theory, so that evaluating a listing again (the editor does) changes nothing. *)
type numbering = {lines : int Inttab.table, anon : int Symtab.table}

val numbers : numbering Symtab.table Synchronized.var =
  Synchronized.var "Doc_Listing.numbers" Symtab.empty

fun first_number ctxt source nlines =
  let
    val thy = Proof_Context.theory_of ctxt
    val key = Int.toString (Epoch.get thy) ^ ":" ^ Context.theory_long_name thy
  in
    Synchronized.change_result numbers (fn tab =>
      let
        val {lines, anon} =
          the_default {lines = Inttab.empty, anon = Symtab.empty} (Symtab.lookup tab key)
        (* a text without a position (generated) is after all the listings of the theory so far,
           in the order in which they come, and is the same listing whenever its text is the
           same *)
        val (offset, anon') =
          (case Position.offset_of (Input.pos_of source) of
             SOME n => (n, anon)
           | NONE =>
               let val text = Input.text_of source
               in
                 (case Symtab.lookup anon text of
                    SOME n => (n, anon)
                  | NONE =>
                      let val n = 1000000000 + Symtab.size anon
                      in (n, Symtab.update (text, n) anon) end)
               end)
        val before = Inttab.fold (fn (o2, n) => fn s => if o2 < offset then s + n else s) lines 0
      in
        (1 + before,
         Symtab.update (key, {lines = Inttab.update (offset, nlines) lines, anon = anon'}) tab)
      end)
  end

end
\<close>

subsection\<open>The Antiquotation\<close>

ML\<open>
structure Doc_Listing =
struct
open Doc_Listing

(* What a language instance contributes besides its description "lang": "check" reads the text
   with the parser of the language and returns what its pretty printer makes of it; with
   "context" it also runs the analysis of the language, on the environment of the theory. The
   result of the analysis is not kept. *)
type checker = {context : bool} -> Proof.context -> Input.source -> string

fun antiquotation name (lang : lang) (check : checker) ctxt source =
  let
    val level = Config.get ctxt checking_level_cfg
    val display = Config.get ctxt Document_Antiquotation.thy_output_display
    val size = Config.get ctxt size_cfg
    val numbering = display andalso Config.get ctxt numbering_cfg
    val pretty = if level >= 1 then SOME (check {context = level >= 2} ctxt source) else NONE
    val syms =
      if display orelse is_none pretty then Input.source_explode source
      else Symbol_Pos.explode (the pretty, Position.none)
    val indent = Config.get ctxt Document_Antiquotation.thy_output_indent
    val margin = Config.get ctxt Document_Antiquotation.thy_output_margin
    fun lay start =
      layout ctxt {display = display, size = size, start = start, antiq = level >= 1,
                   name = name, lang = lang, syms = syms, indent = indent, margin = margin}
  in
    if numbering then
      let
        val start = first_number ctxt source (#2 (lay NONE))
      in #1 (lay (SOME start)) end
    else #1 (lay NONE)
  end

fun setup {name, lang, check} =
  Document_Antiquotation.setup_embedded (Binding.name name) (Scan.lift Parse.embedded_input)
    (fn {context, argument, ...} => antiquotation name lang check context argument)

end
\<close>

end
