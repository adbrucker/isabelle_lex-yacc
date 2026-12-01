(* bibtex2html: from BibTeX ASTs to HTML.

   Four layers, each usable on its own:
   - "latex_to_html": the LaTeX of a field value (accents, special letters, font commands,
     dashes, quotes, ties, \url, \href, simple math) to HTML text (UTF-8);
   - "names": BibTeX's splitting of a name list ("and") and of a name into First, von, Last and
     Jr parts;
   - "resolve": an entry object of the AST to a record of field texts, with the macros expanded
     and the fields of its "crossref" inherited;
   - "page"/"abstract_page"/"css": the HTML, in the style of the dblp computer science
     bibliography: entries grouped by year (newest first), each with a coloured mark for its
     kind and a number per kind ("[j3]"), the links of the entry (DOI, URL, arXiv, PDF, files,
     the abstract) as a row of small links, authors (one of them, the "person", set darker),
     title, venue, pages and year.
   A filter on the entries goes between the AST and "resolve" (or between "resolve" and "page").
*)

structure Bibtex_Html = struct

structure A = BibTeX_Ast

(** HTML text **)

fun escape s =
  String.translate (fn #"&" => "&amp;" | #"<" => "&lt;" | #">" => "&gt;" | #"\"" => "&quot;"
                     | c => String.str c) s

fun utf8 cp =
  let
    fun byte n = String.str (Char.chr n)
    fun cont n = byte (128 + n mod 64)
  in
    if cp < 0x80 then byte cp
    else if cp < 0x800 then byte (0xC0 + cp div 64) ^ cont cp
    else if cp < 0x10000 then byte (0xE0 + cp div 4096) ^ cont (cp div 64) ^ cont cp
    else byte (0xF0 + cp div 262144) ^ cont (cp div 4096) ^ cont (cp div 64) ^ cont cp
  end


(** LaTeX to HTML **)

(* Accents: the combining mark of each accent command, and the precomposed letters of the
   Latin-1 and Latin Extended-A blocks (base letter, code point). Other combinations get the
   base letter followed by the combining mark. *)
val combining =
  [("\"", 0x308), ("'", 0x301), ("`", 0x300), ("^", 0x302), ("~", 0x303), ("=", 0x304),
   (".", 0x307), ("c", 0x327), ("v", 0x30C), ("u", 0x306), ("H", 0x30B), ("k", 0x328),
   ("r", 0x30A), ("d", 0x323), ("b", 0x331), ("t", 0x361)]

val precomposed =
  let
    fun row acc pairs = map (fn (base, cp) => ((acc, base), cp)) pairs
    val dotless_i = utf8 0x131
  in
    row "\"" [("A", 0xC4), ("E", 0xCB), ("I", 0xCF), ("O", 0xD6), ("U", 0xDC), ("a", 0xE4),
              ("e", 0xEB), ("i", 0xEF), ("o", 0xF6), ("u", 0xFC), ("y", 0xFF),
              (dotless_i, 0xEF)] @
    row "'" [("A", 0xC1), ("E", 0xC9), ("I", 0xCD), ("O", 0xD3), ("U", 0xDA), ("Y", 0xDD),
             ("a", 0xE1), ("e", 0xE9), ("i", 0xED), ("o", 0xF3), ("u", 0xFA), ("y", 0xFD),
             ("C", 0x106), ("c", 0x107), ("N", 0x143), ("n", 0x144), ("S", 0x15A),
             ("s", 0x15B), ("Z", 0x179), ("z", 0x17A), (dotless_i, 0xED)] @
    row "`" [("A", 0xC0), ("E", 0xC8), ("I", 0xCC), ("O", 0xD2), ("U", 0xD9), ("a", 0xE0),
             ("e", 0xE8), ("i", 0xEC), ("o", 0xF2), ("u", 0xF9), (dotless_i, 0xEC)] @
    row "^" [("A", 0xC2), ("E", 0xCA), ("I", 0xCE), ("O", 0xD4), ("U", 0xDB), ("a", 0xE2),
             ("e", 0xEA), ("i", 0xEE), ("o", 0xF4), ("u", 0xFB), (dotless_i, 0xEE)] @
    row "~" [("A", 0xC3), ("N", 0xD1), ("O", 0xD5), ("a", 0xE3), ("n", 0xF1), ("o", 0xF5)] @
    row "c" [("C", 0xC7), ("c", 0xE7), ("S", 0x15E), ("s", 0x15F)] @
    row "v" [("C", 0x10C), ("c", 0x10D), ("E", 0x11A), ("e", 0x11B), ("N", 0x147),
             ("n", 0x148), ("R", 0x158), ("r", 0x159), ("S", 0x160), ("s", 0x161),
             ("Z", 0x17D), ("z", 0x17E)] @
    row "r" [("A", 0xC5), ("a", 0xE5), ("U", 0x16E), ("u", 0x16F)] @
    row "H" [("O", 0x150), ("o", 0x151), ("U", 0x170), ("u", 0x171)] @
    row "k" [("A", 0x104), ("a", 0x105), ("E", 0x118), ("e", 0x119)] @
    row "u" [("A", 0x102), ("a", 0x103), ("G", 0x11E), ("g", 0x11F)] @
    row "." [("Z", 0x17B), ("z", 0x17C), ("I", 0x130)]
  end

fun compose acc base =
  (case AList.lookup (op =) precomposed (acc, base) of
     SOME cp => utf8 cp
   | NONE =>
       (case AList.lookup (op =) combining acc of
          SOME cp => base ^ utf8 cp
        | NONE => base))

(* Commands without argument that stand for a letter or a sign. *)
val letters =
  [("ss", 0xDF), ("o", 0xF8), ("O", 0xD8), ("aa", 0xE5), ("AA", 0xC5), ("ae", 0xE6),
   ("AE", 0xC6), ("oe", 0x153), ("OE", 0x152), ("l", 0x142), ("L", 0x141), ("i", 0x131),
   ("j", 0x237), ("dh", 0xF0), ("DH", 0xD0), ("th", 0xFE), ("TH", 0xDE), ("ng", 0x14B),
   ("NG", 0x14A), ("ldots", 0x2026), ("dots", 0x2026), ("textendash", 0x2013),
   ("textemdash", 0x2014), ("S", 0xA7), ("P", 0xB6), ("copyright", 0xA9), ("pounds", 0xA3),
   ("euro", 0x20AC), ("textregistered", 0xAE), ("texttrademark", 0x2122),
   ("textquoteleft", 0x2018), ("textquoteright", 0x2019), ("textquotedblleft", 0x201C),
   ("textquotedblright", 0x201D), ("guillemotleft", 0xAB), ("guillemotright", 0xBB),
   ("textasciitilde", 0x7E), ("textbackslash", 0x5C), ("textbar", 0x7C),
   ("textless", 0x3C), ("textgreater", 0x3E), ("textdegree", 0xB0), ("textbullet", 0x2022)]

(* Mathematical symbols (also as Isabelle symbols "\<name>"). *)
val math_symbols =
  [("alpha", 0x3B1), ("beta", 0x3B2), ("gamma", 0x3B3), ("delta", 0x3B4), ("epsilon", 0x3B5),
   ("varepsilon", 0x3B5), ("zeta", 0x3B6), ("eta", 0x3B7), ("theta", 0x3B8),
   ("vartheta", 0x3D1), ("iota", 0x3B9), ("kappa", 0x3BA), ("lambda", 0x3BB), ("mu", 0x3BC),
   ("nu", 0x3BD), ("xi", 0x3BE), ("pi", 0x3C0), ("rho", 0x3C1), ("sigma", 0x3C3),
   ("tau", 0x3C4), ("upsilon", 0x3C5), ("phi", 0x3C6), ("varphi", 0x3C6), ("chi", 0x3C7),
   ("psi", 0x3C8), ("omega", 0x3C9), ("Gamma", 0x393), ("Delta", 0x394), ("Theta", 0x398),
   ("Lambda", 0x39B), ("Xi", 0x39E), ("Pi", 0x3A0), ("Sigma", 0x3A3), ("Upsilon", 0x3A5),
   ("Phi", 0x3A6), ("Psi", 0x3A8), ("Omega", 0x3A9),
   ("le", 0x2264), ("leq", 0x2264), ("ge", 0x2265), ("geq", 0x2265), ("ne", 0x2260),
   ("neq", 0x2260), ("infty", 0x221E), ("times", 0xD7), ("cdot", 0xB7), ("pm", 0xB1),
   ("to", 0x2192), ("rightarrow", 0x2192), ("leftarrow", 0x2190), ("Rightarrow", 0x21D2),
   ("Leftarrow", 0x21D0), ("leftrightarrow", 0x2194), ("Leftrightarrow", 0x21D4),
   ("longrightarrow", 0x27F6), ("Longrightarrow", 0x27F9), ("mapsto", 0x21A6),
   ("in", 0x2208), ("notin", 0x2209), ("subset", 0x2282), ("subseteq", 0x2286),
   ("supset", 0x2283), ("supseteq", 0x2287), ("cup", 0x222A), ("cap", 0x2229),
   ("forall", 0x2200), ("exists", 0x2203), ("neg", 0xAC), ("not", 0xAC), ("land", 0x2227),
   ("and", 0x2227), ("wedge", 0x2227), ("lor", 0x2228), ("or", 0x2228), ("vee", 0x2228),
   ("emptyset", 0x2205), ("approx", 0x2248), ("equiv", 0x2261), ("sim", 0x223C),
   ("circ", 0x2218), ("ell", 0x2113), ("partial", 0x2202), ("nabla", 0x2207),
   ("sum", 0x2211), ("prod", 0x220F), ("int", 0x222B), ("vdash", 0x22A2),
   ("models", 0x22A8), ("bot", 0x22A5), ("top", 0x22A4), ("sqsubseteq", 0x2291),
   ("langle", 0x27E8), ("rangle", 0x27E9), ("lbrakk", 0x27E6), ("rbrakk", 0x27E7),
   ("Turnstile", 0x22A8), ("star", 0x22C6), ("oplus", 0x2295), ("otimes", 0x2297)]

(* Commands with one argument that set it in a style; the "switch" forms ("{\em ...}") set the
   rest of the group. *)
val styles =
  [("emph", ("<em>", "</em>")), ("textit", ("<i>", "</i>")), ("textsl", ("<i>", "</i>")),
   ("textbf", ("<b>", "</b>")), ("texttt", ("<code>", "</code>")),
   ("textsc", ("<span class=\"sc\">", "</span>")), ("textsuperscript", ("<sup>", "</sup>")),
   ("textsubscript", ("<sub>", "</sub>")), ("underline", ("<u>", "</u>"))]

val switches =
  [("em", ("<em>", "</em>")), ("it", ("<i>", "</i>")), ("sl", ("<i>", "</i>")),
   ("itshape", ("<i>", "</i>")), ("bf", ("<b>", "</b>")), ("bfseries", ("<b>", "</b>")),
   ("tt", ("<code>", "</code>")), ("ttfamily", ("<code>", "</code>")),
   ("sc", ("<span class=\"sc\">", "</span>")), ("scshape", ("<span class=\"sc\">", "</span>")),
   ("rm", ("", "")), ("sf", ("", "")), ("normalfont", ("", "")), ("upshape", ("", ""))]

val plain_wrappers =
  ["mbox", "text", "textrm", "textsf", "textup", "textnormal", "hbox", "ensuremath", "mathrm",
   "mathit", "mathsf", "mathbf", "mathtt", "operatorname", "NoCaseChange", "protect"]

(* Operator names, set upright and followed by a thin space ("$O(n \\log n)$"). *)
val math_operators =
  ["log", "ln", "lg", "exp", "sin", "cos", "tan", "max", "min", "sup", "inf", "lim", "det",
   "dim", "ker", "deg", "gcd", "Pr", "arg", "mod", "bmod"]

val logos = [("LaTeX", "LaTeX"), ("TeX", "TeX"), ("BibTeX", "BibTeX"), ("LaTeXe", "LaTeX2e")]

fun is_letter s = size s = 1 andalso Char.isAlpha (String.sub (s, 0))
fun is_space s = s = " " orelse s = "\t" orelse s = "\n" orelse s = "\r"

fun drop_spaces syms = drop_prefix is_space syms

(* The symbols of a group: "syms" follows the opening brace. *)
fun read_group syms =
  let
    fun loop _ acc [] = (rev acc, [])
      | loop d acc (s :: r) =
          if s = "}" then (if d = 0 then (rev acc, r) else loop (d - 1) (s :: acc) r)
          else if s = "{" then loop (d + 1) (s :: acc) r
          else loop d (s :: acc) r
  in loop 0 [] syms end

(* A command name after the backslash: a run of letters (then the following blanks are
   dropped), or a single other symbol. *)
fun read_command syms =
  (case syms of
     [] => ("", [])
   | s :: r =>
       if is_letter s then
         let val (name, rest) = chop_prefix is_letter syms
         in (implode name, drop_spaces rest) end
       else (s, r))

(* An argument: a group, or a single symbol (a command counts as one). *)
fun read_arg syms =
  (case drop_spaces syms of
     "{" :: r => read_group r
   | "\\" :: r => let val (name, rest) = read_command r in (["\\"] @ raw_explode name, rest) end
   | s :: r => ([s], r)
   | [] => ([], []))

fun isabelle_symbol s =
  if String.isPrefix (implode ["\\", "<"]) s andalso String.isSuffix ">" s then
    let val name = String.substring (s, 2, size s - 3)
    in SOME (case AList.lookup (op =) math_symbols name of
               SOME cp => utf8 cp
             | NONE => escape name)
    end
  else NONE

(* The translation proper. "math": inside "$...$". *)
fun tr math syms =
  (case syms of
     [] => ""
   | "{" :: r =>
       let val (g, r') = read_group r in tr math g ^ tr math r' end
   | "}" :: r => tr math r
   | "$" :: "$" :: r => math_span r ["$", "$"]
   | "$" :: r => math_span r ["$"]
   | "\\" :: r => command math r
   | "~" :: r => "&nbsp;" ^ tr math r
   | "-" :: "-" :: "-" :: r => utf8 0x2014 ^ tr math r
   | "-" :: "-" :: r => utf8 0x2013 ^ tr math r
   | "`" :: "`" :: r => utf8 0x201C ^ tr math r
   | "'" :: "'" :: r => utf8 0x201D ^ tr math r
   | "`" :: r => utf8 0x2018 ^ tr math r
   | "^" :: r => if math then script "sup" r else "^" ^ tr math r
   | "_" :: r => if math then script "sub" r else "_" ^ tr math r
   | s :: r =>
       (case isabelle_symbol s of
          SOME t => t ^ tr math r
        | NONE => (if is_space s then " " else escape s) ^ tr math r))

and script tag syms =
  let val (arg, rest) = read_arg syms
  in "<" ^ tag ^ ">" ^ tr true arg ^ "</" ^ tag ^ ">" ^ tr true rest end

and math_span syms closer =
  let
    fun find acc rest =
      if take (length closer) rest = closer then (rev acc, drop (length closer) rest)
      else (case rest of [] => (rev acc, []) | s :: r => find (s :: acc) r)
    val (inner, rest) = find [] syms
  in "<span class=\"math\">" ^ tr true inner ^ "</span>" ^ tr false rest end

and command math syms =
  let val (name, rest) = read_command syms in
    if member (op =) ["\"", "'", "`", "^", "~", "=", "."] name
       orelse (member (op =) ["c", "v", "u", "H", "k", "r", "d", "b", "t"] name
               andalso (case rest of
                          "{" :: _ => true
                        | x :: y :: _ => is_letter x andalso not (is_letter y)   (* "{\c c}" *)
                        | [x] => is_letter x
                        | [] => false))
    then
      let val (arg, rest') = read_arg rest
      in compose name (tr math arg) ^ tr math rest' end
    else
      (case AList.lookup (op =) letters name of
         SOME cp => utf8 cp ^ tr math rest
       | NONE =>
      (case AList.lookup (op =) math_symbols name of
         SOME cp => utf8 cp ^ tr math rest
       | NONE =>
      (case AList.lookup (op =) styles name of
         SOME (l, r) => let val (arg, rest') = read_arg rest in l ^ tr math arg ^ r ^ tr math rest' end
       | NONE =>
      (case AList.lookup (op =) switches name of
         SOME (l, r) => l ^ tr math rest ^ r
       | NONE =>
      (case AList.lookup (op =) logos name of
         SOME t => t ^ tr math rest
       | NONE =>
         if member (op =) math_operators name then
           "<span class=\"op\">" ^ name ^ "</span>&#8239;" ^ tr math rest
         else
         if member (op =) plain_wrappers name then
           let val (arg, rest') = read_arg rest in tr math arg ^ tr math rest' end
         else if name = "url" then
           let val (arg, rest') = read_arg rest; val u = implode arg
           in "<a href=\"" ^ escape u ^ "\">" ^ escape u ^ "</a>" ^ tr math rest' end
         else if name = "href" then
           let
             val (u, rest') = read_arg rest
             val (txt, rest'') = read_arg rest'
           in "<a href=\"" ^ escape (implode u) ^ "\">" ^ tr math txt ^ "</a>" ^ tr math rest'' end
         else if member (op =) ["&", "%", "$", "#", "_", "{", "}"] name then escape name ^ tr math rest
         else if name = " " then " " ^ tr math rest
         else if member (op =) [",", ";", ":"] name then "&#8239;" ^ tr math rest
         else if member (op =) ["-", "/", "!", "@", "relax", "noopsort", "nocite"] name then
           tr math rest
         else if name = "\\" then "<br>" ^ tr math rest
         else if name = "" then tr math rest
         else
           (* an unknown command: its name is dropped, a braced argument is kept *)
           (case rest of
              "{" :: _ => let val (arg, rest') = read_arg rest in tr math arg ^ tr math rest' end
            | _ => tr math rest))))))
  end

fun latex_to_html s = tr false (Symbol.explode s)

(* The text without markup: for sorting, for comparing, for "title" attributes. *)
fun strip_tags s =
  let
    fun loop [] acc = implode (rev acc)
      | loop (#"<" :: r) acc = loop (#2 (chop_prefix (fn c => c <> #">") r) |> drop 1) acc
      | loop (c :: r) acc = loop r (String.str c :: acc)
  in loop (String.explode s) [] end


(** Names **)

type name = {first : string, von : string, last : string, jr : string}

(* Splits "s" at the separator words (compared without regard to case) at brace depth 0. *)
fun split_words s =
  let
    fun loop [] _ cur acc = rev (if null cur then acc else implode (rev cur) :: acc)
      | loop (c :: r) d cur acc =
          if c = "{" then loop r (d + 1) (c :: cur) acc
          else if c = "}" then loop r (Int.max (0, d - 1)) (c :: cur) acc
          else if d = 0 andalso is_space c then
            loop r d [] (if null cur then acc else implode (rev cur) :: acc)
          else if d = 0 andalso c = "," then
            loop r d [] ("," :: (if null cur then acc else implode (rev cur) :: acc))
          else loop r d (c :: cur) acc
  in loop (Symbol.explode s) 0 [] [] end

fun split_names s =
  let
    fun group [] cur acc = rev (if null cur then acc else rev cur :: acc)
      | group (w :: ws) cur acc =
          if BibTeX_Ast.canonical w = "and" then group ws [] (if null cur then acc else rev cur :: acc)
          else group ws (w :: cur) acc
  in group (split_words s) [] [] end

(* BibTeX's test for the "von" part: the first letter at brace depth 0 is in lower case; a
   special character "{\..}" counts with the letter it stands for; other groups are skipped. *)
fun is_lower_word w =
  let
    fun first [] _ = NONE
      | first (c :: r) d =
          if c = "{" then
            (case r of
               "\\" :: r' =>
                 if d = 0 then
                   (case drop_prefix (fn x => not (is_letter x)) r' of
                      [] => NONE
                    | x :: _ => SOME x)
                 else first r (d + 1)
             | _ => first r (d + 1))
          else if c = "}" then first r (d - 1)
          else if d = 0 andalso is_letter c then SOME c
          else first r d
  in
    (case first (Symbol.explode w) 0 of
       SOME c => Char.isLower (String.sub (c, 0))
     | NONE => false)
  end

fun parse_name (words : string list) : name =
  let
    (* the parts between the commas at brace depth 0 ("split_words" made them words of their own) *)
    val parts =
      fold_rev (fn w => fn acc => if w = "," then [] :: acc
                                  else (case acc of x :: xs => (w :: x) :: xs | [] => [[w]]))
        words [[]]
    fun von_last ws =
      (case ws of
         [] => ([], [])
       | _ =>
           let
             val (init, lst) = (take (length ws - 1) ws, [List.last ws])
             (* the von part: from the first to the last lower-case word before the last word *)
             val idx = map_index I init |> filter (fn (_, w) => is_lower_word w) |> map #1
           in
             (case idx of
                [] => ([], ws)
              | _ =>
                  let val hi = List.last idx
                  in (take (hi + 1) init, drop (hi + 1) init @ lst) end)
           end)
    val ws = filter_out (fn w => w = ",") words
    val str = space_implode " "
  in
    (case parts of
       [one] =>
         (case one of
            [] => {first = "", von = "", last = "", jr = ""}
          | _ =>
              let
                val (init, lst) = (take (length one - 1) one, List.last one)
                val first_end =
                  (case find_index is_lower_word init of ~1 => length init | i => i)
                val first = take first_end init
                val rest = drop first_end init @ [lst]
                val (von, last) = von_last rest
              in {first = str first, von = str von, last = str last, jr = ""} end)
     | [vl, f] =>
         let val (von, last) = von_last vl
         in {first = str f, von = str von, last = str last, jr = ""} end
     | vl :: j :: f :: _ =>
         let val (von, last) = von_last vl
         in {first = str f, von = str von, last = str last, jr = str j} end
     | [] => {first = "", von = "", last = str ws, jr = ""})
  end

fun names s = map parse_name (split_names s)

fun is_others ({first, von, last, jr} : name) =
  first = "" andalso von = "" andalso jr = "" andalso BibTeX_Ast.canonical last = "others"

(* "First von Last, Jr", as dblp writes names. *)
fun display_name ({first, von, last, jr} : name) =
  space_implode " " (filter (fn s => s <> "") [first, von, last]) ^
  (if jr = "" then "" else ", " ^ jr)


(** Entries **)

type entry =
  {key : string, kind : string, fields : (string * string) list, index : int,
   object : Position.T A.object}

(* The text of a value: the pieces concatenated, macros expanded (a string definition may use
   earlier ones; an undefined macro is empty, as in BibTeX). *)
fun value_text (strings : string -> Position.T A.value option) (v : Position.T A.value) =
  let
    fun piece _ (A.Braced (s, _)) = s
      | piece _ (A.Quoted (s, _)) = s
      | piece _ (A.Number (s, _)) = s
      | piece depth (A.Macro id) =
          if depth > 32 then ""
          else (case strings (A.canonical (A.ident_name id)) of
                  SOME v' => String.concat (map (piece (depth + 1)) v')
                | NONE => "")
  in String.concat (map (piece 0) v) end

(* An entry object with its fields as texts; the fields of its "crossref" entry that it lacks
   are inherited, and the "title" of a "proceedings" target serves as "booktitle". *)
fun resolve {strings, entry} index (obj as A.Entry {kind, key, fields, ...}) =
      let
        fun texts fs = map (fn f => (A.field_name f, value_text strings (A.field_value f))) fs
        val own = texts fields
        val inherited =
          (case AList.lookup (op =) own "crossref" of
             NONE => []
           | SOME target =>
               (case entry target of
                  SOME (A.Entry {kind = tkind, fields = tfields, ...}) =>
                    let val tf = texts tfields
                    in
                      tf @
                      (if A.canonical (A.ident_name tkind) = "proceedings"
                       then (case AList.lookup (op =) tf "title" of
                               SOME t => [("booktitle", t)]
                             | NONE => [])
                       else [])
                    end
                | _ => []))
        val fields' =
          own @ filter (fn (n, _) => not (AList.defined (op =) own n) andalso n <> "crossref")
                  inherited
      in
        SOME {key = A.ident_name key, kind = A.canonical (A.ident_name kind),
              fields = filter (fn (n, _) => n <> "crossref") fields', index = index,
              object = obj}
      end
  | resolve _ _ _ = NONE

(* The BibTeX source of an entry as a database of its own: the string definitions it uses
   (those they use first; the months are predefined in every style), the entry, and the entry
   its "crossref" names (after it, as BibTeX wants). *)
fun snippet {strings, entry} (e : entry) =
  let
    val months = ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov",
                  "dec"]
    fun fields_of (A.Entry {fields, ...}) = fields
      | fields_of _ = []
    fun macros v =
      map_filter (fn A.Macro id => SOME (A.canonical (A.ident_name id)) | _ => NONE) v
    val target =
      (case A.lookup_field (fields_of (#object e)) "crossref" of
         SOME v => entry (Symbol.trim_blanks (value_text strings v))
       | NONE => NONE)
    val objs = #object e :: the_list target
    (* depth first, a definition after those it uses; "path" guards against cycles *)
    fun visit path n acc =
      if member (op =) acc n orelse member (op =) path n orelse member (op =) months n then acc
      else
        (case strings n of
           SOME v => n :: fold (visit (n :: path)) (macros v) acc
         | NONE => acc)
    val names = rev (fold (visit []) (maps (maps (macros o A.field_value) o fields_of) objs) [])
    val defs =
      map (fn n => "@string{" ^ n ^ " = " ^ BibTeX_Pp.pp_value (the (strings n)) ^ "}\n") names
  in
    String.concat defs ^ (if null defs then "" else "\n") ^
    space_implode "\n\n" (map BibTeX_Pp.pp_object objs) ^ "\n"
  end

(* A field, its white space normalized (values are often broken over several lines). *)
fun field (e : entry) name =
  Option.map (space_implode " " o String.tokens Char.isSpace) (AList.lookup (op =) (#fields e) name)

fun year_of (e : entry) =
  (case field e "year" of
     NONE => NONE
   | SOME y => Int.fromString (implode (filter Symbol.is_ascii_digit (Symbol.explode y))))


(** Kinds, as dblp groups them **)

(* letter, name of the group *)
fun category kind =
  (case kind of
     "article" => ("j", "Journal Articles")
   | "inproceedings" => ("c", "Conference and Workshop Papers")
   | "conference" => ("c", "Conference and Workshop Papers")
   | "book" => ("b", "Books and Theses")
   | "phdthesis" => ("b", "Books and Theses")
   | "mastersthesis" => ("b", "Books and Theses")
   | "proceedings" => ("e", "Editorship")
   | "incollection" => ("p", "Parts in Books or Collections")
   | "inbook" => ("p", "Parts in Books or Collections")
   | _ => ("i", "Informal and Other Publications"))

val category_order = ["j", "c", "b", "e", "p", "i"]


(** Links **)

(* A URL as written in a field: braces dropped, the usual escapes undone. *)
fun url_text s =
  let
    fun loop [] acc = implode (rev acc)
      | loop ("\\" :: c :: r) acc =
          if member (op =) ["_", "%", "&", "#", "~", "$"] c then loop r (c :: acc)
          else loop (c :: r) ("\\" :: acc)
      | loop ("{" :: r) acc = loop r acc
      | loop ("}" :: r) acc = loop r acc
      | loop (c :: r) acc = if is_space c then loop r acc else loop r (c :: acc)
  in loop (Symbol.explode s) [] end

fun has_scheme u =
  exists (fn p => String.isPrefix p u) ["http://", "https://", "ftp://", "file:", "mailto:"]

(* A path or URL relative to the page, seen from a page "prefix" deeper (the abstract pages);
   "//host/..." is a URL without its scheme. *)
fun relative prefix u =
  if has_scheme u orelse String.isPrefix "#" u then u
  else if String.isPrefix "//" u then "https:" ^ u
  else if String.isPrefix "/" u then "file://" ^ u
  else prefix ^ u

(* The label of a link to a file, after its extension. *)
fun file_label path =
  let val p = BibTeX_Ast.canonical path
  in
    if String.isSuffix ".pdf" p then "PDF"
    else if String.isSuffix ".ps" p orelse String.isSuffix ".ps.gz" p then "PS"
    else "File"
  end

(* The "file" field of JabRef and Mendeley: "description:path:type;..." with "\:" for ":".
   Many databases have a plain URL there instead. *)
fun file_links s =
  if has_scheme s then [(file_label s, s)] else
  let
    (* "keep": the escapes are kept (for a later split at another separator) *)
    fun split_unescaped keep sep str =
      let
        fun loop [] cur acc = rev (implode (rev cur) :: acc)
          | loop ("\\" :: c :: r) cur acc =
              loop r (if keep then c :: "\\" :: cur else c :: cur) acc
          | loop (c :: r) cur acc =
              if c = sep then loop r [] (implode (rev cur) :: acc) else loop r (c :: cur) acc
      in loop (Symbol.explode str) [] [] end
  in
    split_unescaped true ";" s
    |> map_filter (fn item =>
         (case split_unescaped false ":" item of
            [path] => if path = "" then NONE else SOME ("File", path)
          | [desc, path] => if path = "" then NONE
                            else SOME (if desc = "" then "File" else desc, path)
          | desc :: path :: typ :: _ =>
              if path = "" then NONE
              else SOME (if typ <> "" then String.map Char.toUpper typ
                         else if desc <> "" then desc else "File", path)
          | [] => NONE))
  end

fun links prefix (e : entry) abstract_href bibtex_href =
  let
    fun opt name f = (case field e name of SOME v => f (url_text v) | NONE => [])
    val doi =
      opt "doi" (fn d =>
        let
          val d' = fold (fn p => fn s => if String.isPrefix p s then String.extract (s, size p, NONE)
                                         else s) ["https://doi.org/", "http://dx.doi.org/", "doi:"] d
        in [("DOI", "https://doi.org/" ^ d')] end)
    val url = opt "url" (fn u => [("URL", relative prefix u)])
    val arxiv =
      (case (field e "eprint", Option.map BibTeX_Ast.canonical
                                 (case field e "archiveprefix" of SOME a => SOME a
                                  | NONE => field e "eprinttype")) of
         (SOME id, SOME "arxiv") => [("arXiv", "https://arxiv.org/abs/" ^ url_text id)]
       | _ => [])
    val pdf = opt "pdf" (fn u => [("PDF", relative prefix u)])
    val ps = opt "ps" (fn u => [("PS", relative prefix u)])
    val slides = opt "slides" (fn u => [("Slides", relative prefix u)])
    val files =
      (case field e "file" of
         SOME v => map (fn (label, path) => (label, relative prefix path)) (file_links v)
       | NONE => [])
    val abstract = (case abstract_href of SOME h => [("Abstract", h)] | NONE => [])
    val bibtex = (case bibtex_href of SOME h => [("BibTeX", h)] | NONE => [])
  in doi @ url @ arxiv @ pdf @ ps @ slides @ files @ abstract @ bibtex end


(** The HTML of an entry **)

fun safe_name key =
  String.translate (fn c => if Char.isAlphaNum c orelse c = #"-" orelse c = #"_" orelse c = #"."
                            then String.str c else "_") key

fun sentence s =
  let val t = strip_tags s |> Symbol.trim_blanks |> Symbol.explode |> rev
  in
    (case t of
       c :: _ => if member (op =) [".", "?", "!"] c then s else s ^ "."
     | [] => s)
  end

(* The names of an author or editor list; "person", if given, is set darker, as dblp sets the
   person whose page it is. Names are compared as they are displayed, without regard to case. *)
fun name_list person s =
  let
    val key = BibTeX_Ast.canonical o Symbol.trim_blanks o strip_tags
    val target = Option.map (key o latex_to_html) person
    fun show n =
      if is_others n then "et al."
      else
        let val t = latex_to_html (display_name n) in
          if SOME (key t) = target then "<span class=\"person this-person\">" ^ t ^ "</span>"
          else "<span class=\"person\">" ^ t ^ "</span>"
        end
  in space_implode ", " (map show (names s)) end

fun editor_list person s =
  name_list person s ^ " (ed" ^ (if length (names s) > 1 then "s" else "") ^ ".)"

(* The venue, the pages ("venue: pages", as dblp writes it); without the year. *)
fun venue person (e : entry) =
  let
    val f = Option.map latex_to_html o field e
    fun cat xs = space_implode ", " (map_filter I xs)
    val pages =
      Option.map (fn p => latex_to_html (if String.isSubstring "--" p then p
                                         else String.translate (fn #"-" => "--" | c => String.str c) p))
        (field e "pages")
    val editors = Option.map (editor_list person) (field e "editor")
    val vol_num =
      (case (f "volume", f "number") of
         (SOME v, SOME n) => SOME (v ^ "(" ^ n ^ ")")
       | (SOME v, NONE) => SOME v
       | (NONE, SOME n) => SOME ("(" ^ n ^ ")")
       | (NONE, NONE) => NONE)
    val series_vol =
      (case (f "series", f "volume") of
         (SOME s, SOME v) => SOME (s ^ " " ^ v)
       | (SOME s, NONE) => SOME s
       | _ => NONE)
    val main =
      (case #kind e of
         "article" => space_implode " " (map_filter I [f "journal", vol_num])
       | k =>
         if member (op =) ["inproceedings", "conference", "incollection", "inbook"] k then
           (case f "booktitle" of SOME b => "In: <span class=\"booktitle\">" ^ b ^ "</span>"
            | NONE => "") ^
           (case cat [editors, series_vol, f "publisher"] of "" => "" | x => ", " ^ x)
         else if k = "book" orelse k = "proceedings" then
           cat [(if is_some (field e "author") then editors else NONE), series_vol,
                f "publisher", f "address"]
         else if k = "phdthesis" then cat [SOME "PhD thesis", f "school"]
         else if k = "mastersthesis" then cat [SOME "Master's thesis", f "school"]
         else if k = "techreport" then
           cat [SOME (space_implode " " (map_filter I
                  [SOME (the_default "Technical Report" (f "type")), f "number"])),
                f "institution"]
         else cat [f "howpublished", f "publisher", f "organization", f "institution"])
    fun pg p = "<span class=\"pages\">" ^ p ^ "</span>"
  in
    (case (main, pages) of
       ("", SOME p) => "pp. " ^ pg p
     | ("", NONE) => ""
     | (m, SOME p) => m ^ ": " ^ pg p
     | (m, NONE) => m)
  end

(* One entry, laid out as dblp does: the coloured square of its kind and its number, a row of
   links, then authors, and on the next line title, venue, pages and year. *)
fun entry_html {prefix, number, abstract_href, bibtex_href, person} (e : entry) =
  let
    val (letter, group) = category (#kind e)
    val id = safe_name (#key e)
    val authors =
      (case field e "author" of
         SOME a => SOME (name_list person a)
       | NONE => Option.map (editor_list person) (field e "editor"))
    val title = the_default "" (Option.map latex_to_html (field e "title"))
    val year = the_default "" (Option.map latex_to_html (field e "year"))
    val note = Option.map latex_to_html (field e "note")
    val link_html =
      links prefix e abstract_href bibtex_href
      |> map (fn (label, href) =>
           "<a class=\"btn\" href=\"" ^ escape href ^ "\">" ^ escape label ^ "</a>")
      |> space_implode " "
    val v = venue person e
  in
    "<li class=\"entry\" id=\"" ^ id ^ "\">\n" ^
    "  <div class=\"mark\"><span class=\"type t-" ^ letter ^ "\" title=\"" ^ escape group ^
      "\"></span><span class=\"nr\">[" ^ letter ^ Int.toString number ^ "]</span></div>\n" ^
    "  <nav class=\"links\">" ^ link_html ^ "</nav>\n" ^
    "  <cite class=\"data\">\n" ^
    (case authors of SOME a => "    <span class=\"authors\">" ^ a ^ "</span>:<br>\n" | NONE => "") ^
    "    <span class=\"title\">" ^ sentence title ^ "</span>\n" ^
    (if v = "" then "" else "    <span class=\"venue\">" ^ v ^ "</span>\n") ^
    (if year = "" then "" else "    <span class=\"year\">(" ^ year ^ ")</span>\n") ^
    (case note of SOME n => "    <div class=\"note\">" ^ n ^ "</div>\n" | NONE => "") ^
    "  </cite>\n</li>\n"
  end


(** Pages **)

(* The style of dblp's person pages: plain coloured squares for the kinds (journal articles
   crimson, conference papers blue, ...), grey co-authors and venues, bold titles, bold
   left-aligned years, no rules between the entries. *)
val css = String.concat [
  ":root {\n",
  "  --text: #333333; --muted: #727272; --link: #1e5d8c; --rule: #7d8b99; --hover: #f4f6f8;\n",
  "  --code: #f6f7f8; --line: #e4e6e8; --bg: #ffffff;\n",
  "}\n",
  "* { box-sizing: border-box; }\n",
  "body { margin: 0; background: var(--bg); color: var(--text);\n",
  "  font: 15px/1.5 \"Open Sans\", \"Helvetica Neue\", Helvetica, Arial, sans-serif; }\n",
  "a { color: var(--link); text-decoration: none; }\n",
  "a:hover { text-decoration: underline; }\n",
  "header.head, main, footer { max-width: 1100px; margin: 0 auto; padding-left: 16px;\n",
  "  padding-right: 16px; }\n",
  "header.head { padding-top: 22px; }\n",
  "header.head h1 { margin: 0; padding-bottom: 6px; font-size: 20px; font-weight: bold;\n",
  "  border-bottom: 2px solid var(--rule); }\n",
  "header.head p { margin: 6px 0 0; font-size: 13px; color: var(--muted); }\n",
  "main { padding-bottom: 40px; }\n",
  ".legend { margin: 6px 0 4px; font-size: 13px; color: var(--muted); }\n",
  ".legend span.item { margin-right: 16px; white-space: nowrap; }\n",
  ".legend .type { margin-right: 5px; vertical-align: -1px; }\n",
  "ul.publ-list { list-style: none; margin: 0; padding: 0; }\n",
  "li.year { margin: 20px 0 6px; font-size: 14px; font-weight: bold; }\n",
  "li.entry { display: flex; gap: 14px; align-items: flex-start; padding: 4px 0 8px; }\n",
  "li.entry:target { background: var(--hover); }\n",
  ".mark { flex: 0 0 80px; display: flex; align-items: center; gap: 12px; }\n",
  ".type { display: inline-block; flex: 0 0 auto; width: 13px; height: 13px; }\n",
  ".t-j { background: #c62d6e; } .t-c { background: #1f6ea8; } .t-b { background: #2f8a4b; }\n",
  ".t-e { background: #7b5aa6; } .t-p { background: #d0871c; } .t-i { background: #8c9196; }\n",
  ".nr { white-space: nowrap; }\n",
  "nav.links { flex: 0 0 150px; display: flex; flex-wrap: wrap; gap: 0 9px; padding-top: 2px; }\n",
  "a.btn { font-size: 12px; color: var(--muted); }\n",
  "a.btn:hover { color: var(--link); }\n",
  "cite.data { flex: 1; font-style: normal; min-width: 0; overflow-wrap: anywhere; }\n",
  ".person { color: var(--muted); } .this-person { color: var(--text); }\n",
  ".title { font-weight: bold; }\n",
  ".venue { color: var(--muted); } .venue .pages { color: var(--text); }\n",
  ".note { font-size: 13px; color: var(--muted); }\n",
  ".math { font-style: italic; } .math .op { font-style: normal; }\n",
  ".sc { font-variant: small-caps; }\n",
  "section.abstract, section.bibtex { margin: 22px 0; }\n",
  "section.abstract h2, section.bibtex h2 { margin: 0 0 8px; padding-bottom: 4px; font-size: 15px;\n",
  "  border-bottom: 1px solid var(--line); }\n",
  "section.abstract p { margin: 0; max-width: 80ch; text-align: justify; }\n",
  "pre.bibtex { margin: 0; padding: 10px; overflow-x: auto; font-size: 12px; background: var(--code);\n",
  "  border: 1px solid var(--line); }\n",
  "footer { padding-top: 10px; padding-bottom: 30px; font-size: 11px; color: var(--muted); }\n",
  "@media (max-width: 640px) { li.entry { flex-wrap: wrap; row-gap: 0; }\n",
  "  .mark { flex-basis: 70px; } cite.data { flex-basis: calc(100% - 84px); }\n",
  "  nav.links { order: 3; flex-basis: 100%; padding-left: 84px; } }\n",
  "@media (prefers-color-scheme: dark) { :root { --text: #e3e5e8; --muted: #9da4ab;\n",
  "  --link: #7db3e6; --rule: #5d6a77; --hover: #1d242b; --code: #1b2026; --line: #2d343b;\n",
  "  --bg: #14181c; } }\n"]

fun head title css_href =
  "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n" ^
  "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n" ^
  "<title>" ^ escape title ^ "</title>\n" ^
  "<link rel=\"stylesheet\" href=\"" ^ escape css_href ^ "\">\n</head>\n<body>\n"

val footer = "<footer>Generated by bibtex2html (Isabelle PL DocMod Toolkit).</footer>\n</body>\n</html>\n"

(* The numbers per kind count the entries in chronological order (by year, then in the order
   of the database), and the page lists them newest first, as dblp does. *)
fun numbered (entries : entry list) =
  let
    val chrono =
      sort (fn (a, b) =>
              prod_ord (option_ord int_ord) int_ord ((year_of a, #index a), (year_of b, #index b)))
        entries
    fun number (e, counts) =
      let
        val letter = #1 (category (#kind e))
        val n = the_default 0 (AList.lookup (op =) counts letter) + 1
      in ((e, n), AList.update (op =) (letter, n) counts) end
    val (numbered, _) = fold_map (fn e => fn counts => number (e, counts)) chrono []
  in rev numbered end

(* "abstract_href key", "bibtex_href key": the links to the abstract page and to the BibTeX
   source of an entry (relative to the main page), if it has them; "person": the name to set
   darker, if any. *)
fun page {title, css_href, abstract_href, bibtex_href, person} (entries : entry list) =
  let
    val items = numbered entries
    val present = distinct (op =) (map (fn (e, _) => #1 (category (#kind e))) items)
    val legend =
      category_order
      |> filter (member (op =) present)
      |> map (fn l =>
           let
             val group = (case find_first (fn (e, _) => #1 (category (#kind e)) = l) items of
                            SOME (e, _) => #2 (category (#kind e)) | NONE => "")
             val count = length (filter (fn (e, _) => #1 (category (#kind e)) = l) items)
           in
             "<span class=\"item\"><span class=\"type t-" ^ l ^ "\"></span>" ^
             escape group ^ " (" ^ Int.toString count ^ ")</span>"
           end)
      |> String.concat
    fun year_label e = (case year_of e of SOME y => Int.toString y | NONE => "undated")
    fun body _ [] = ""
      | body prev ((e, n) :: rest) =
          let val y = year_label e in
            (if SOME y = prev then "" else "<li class=\"year\">" ^ y ^ "</li>\n") ^
            entry_html {prefix = "", number = n, abstract_href = abstract_href (#key e),
                        bibtex_href = bibtex_href (#key e), person = person} e ^
            body (SOME y) rest
          end
  in
    head title css_href ^
    "<header class=\"head\"><h1>" ^ escape title ^ "</h1><p>" ^
    Int.toString (length entries) ^ " publication" ^ (if length entries = 1 then "" else "s") ^
    "</p></header>\n<main>\n<div class=\"legend\">" ^ legend ^ "</div>\n" ^
    "<ul class=\"publ-list\">\n" ^ body NONE items ^ "</ul>\n</main>\n" ^ footer
  end

(* The page of an abstract, one directory below the main page: the entry, its abstract and its
   BibTeX source ("bibtex_href": the link to that source as a file, relative to this page). *)
fun abstract_page {title, css_href, back_href, bibtex_href, number, person} (e : entry) =
  head (title ^ ": " ^ #key e) css_href ^
  "<header class=\"head\"><h1>" ^ escape title ^ "</h1><p><a href=\"" ^
  escape back_href ^ "\">&larr; all publications</a></p></header>\n<main>\n" ^
  "<ul class=\"publ-list\">\n" ^
  entry_html {prefix = "../", number = number, abstract_href = NONE, bibtex_href = bibtex_href,
              person = person} e ^
  "</ul>\n" ^
  "<section class=\"abstract\"><h2>Abstract</h2>\n<p>" ^
  latex_to_html (the_default "" (field e "abstract")) ^ "</p></section>\n" ^
  "<section class=\"bibtex\"><h2>BibTeX</h2>\n<pre class=\"bibtex\">" ^
  escape (BibTeX_Pp.pp_object (#object e)) ^ "</pre></section>\n</main>\n" ^ footer

end
