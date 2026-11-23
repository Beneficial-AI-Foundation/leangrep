//! Golden-data helper for the Lean tests (TESTING.md section 3, DECISIONS.md D-012).
//! It links the reference crates by path, so its output is what the pinned versions do.
//! Regenerate the golden files with `scripts/gen-golden.sh`, never by hand.
//!
//! Subcommands:
//! - `syntax`: reads the corpus of `scripts/syntax-corpus.py` on stdin and writes one JSON
//!   record per (pattern, configuration) on stdout. Format in TESTING.md section 3.
//! - `unicode-class`: reads one Unicode class pattern per line (`\p{Greek}`, from
//!   `scripts/unicode-class-corpus.py`) and writes the class `unicode::class` gives, through
//!   the parser and translator with default options, or the error. Format in TESTING.md.
//! - `nfa`: reads `scripts/nfa-corpus.txt` (`<which captures>\t<pattern>\t<pattern>...`)
//!   and writes the `Debug` form of the Thompson NFA `build_many` compiles, or the error.
//!   A first field `reverse` compiles a reverse NFA (captures `none`, `shrink(false)`).
//! - `glob`: reads the corpus of `scripts/glob-corpus.py` (`path\t<hex>` lines, then
//!   `glob\t<hex>` lines) and writes the path list, then for each glob under each of
//!   `GLOB_OPTS` its regex and which paths `GlobMatcher::is_match` accepts, or the error.
//! - `sparse-dfa`: reads the corpus of `scripts/sparse-dfa-corpus.py` (a file of
//!   `testdata/dfa/`, its prefix of some length, or it with bytes written at an offset) and
//!   writes what `sparse::DFA::from_bytes` reads, or the error.
//! - `dfa-search`: reads the corpus of `scripts/dfa-search-corpus.py` (a file of
//!   `testdata/dfa/`, a direction, the anchored mode, earliest, a span and a haystack) and
//!   writes the half match `try_search_fwd` or `try_search_rev` gives, or the error.
//! - `dfa`: reads `scripts/dfa-corpus.txt` (`<options>\t<pattern>\t<pattern>...`, options
//!   comma-separated or `-`) and writes the `{:#?}` form of the dense DFA
//!   `dense::Builder::build_many` builds (verbatim under `HIR_MAX` bytes, else length and
//!   hash) and its state length, or the error. Acceleration is off unless `accelerate`.
//! - `hybrid`: reads `scripts/hybrid-corpus.txt` (`<options>\t<pattern>\t<pattern>...`,
//!   options comma-separated or `-`) and compiles the NFA once (captures off, as
//!   `hybrid::dfa::Builder::build_many` does), then writes `Config::get_minimum_cache_capacity`
//!   and the lazy DFA `build_from_nfa` builds from that NFA: its `stride2`, `alphabet_len` and
//!   the class of each byte, or the build error (with the minimum query's error when that is
//!   what failed). Public API only. Format in TESTING.md section 3.
//! - `hybrid` also reads `regex` lines (PLAN.md P17.4): a `hybrid::regex::Regex` and a chain of
//!   `try_search` calls (or `util::iter::Searcher::try_advance` loops) on one `regex::Cache`.
//!   Format in TESTING.md section 3.
//! - `graphemes`: reads one haystack in hex per line (from `scripts/grapheme-corpus.py`) and
//!   writes the end offset of each cluster `bstr::ByteSlice::grapheme_indices` yields.
//! - `utf16`: reads the corpus of `scripts/utf16-corpus.py` (`<le|be>\t<1|0>\t<input hex or
//!   ->\t<feed:room:last,...>`) and writes, for one `new_decoder_with_bom_removal` decoder driven
//!   through the steps, what each `decode_to_utf8` (1) or `decode_to_utf8_without_replacement`
//!   (0) call returned. Format in TESTING.md section 3. A line that starts with `reader` instead
//!   (`reader\t<strip>\t<sniff>\t<buffer size>\t<input hex or ->\t<size>,<size>,...`) drives an
//!   `encoding_rs_io::DecodeReaderBytes` (UTF-8 pass-through on, as `SearcherBuilder::build`
//!   sets it) over the input as an `io::Read` of `&[u8]`, with caller buffers of those sizes in
//!   turn (the list repeats) until a read returns 0 and twice more, and writes each read's bytes.
//! - `rank`: reads nothing and writes `hir::literal::rank` of every byte, one record per byte.
//! - `literal`: reads the corpus of `scripts/syntax-corpus.py`, as `syntax` does, and for each
//!   (pattern, configuration) that translates writes the default `Extractor`'s prefix and
//!   suffix sequences, before and after `optimize_for_{prefix,suffix}_by_preference`. Format
//!   in TESTING.md section 3.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::io::{self, BufRead, Write};

use regex_syntax::ast::{self, parse::ParserBuilder, Ast};
use regex_syntax::hir::{translate::TranslatorBuilder, Class, HirKind};

/// The configurations a plain corpus line runs under, as overrides of the builder defaults:
/// (option, JSON value). The second is rg's own setting (grep-regex sets `utf8(false)`).
const CONFIGS: &[&[(&str, &str)]] = &[
    &[],
    &[("utf8", "false")],
    &[("unicode", "false"), ("utf8", "false")],
    &[("case_insensitive", "true")],
    &[("multi_line", "true")],
    &[("crlf", "true"), ("multi_line", "true")],
    &[("ignore_whitespace", "true")],
    &[("octal", "true")],
    &[("dot_matches_new_line", "true"), ("swap_greed", "true")],
    &[("line_terminator", "0"), ("utf8", "false")],
];

/// The longest HIR string stored verbatim; a longer one is stored as length and hash.
const HIR_MAX: usize = 2000;

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("syntax") => syntax(),
        Some("unicode-class") => unicode_class(),
        Some("nfa") => nfa(),
        Some("glob") => glob(),
        Some("sparse-dfa") => sparse_dfa(),
        Some("dfa-search") => dfa_search(),
        Some("graphemes") => graphemes(),
        Some("utf16") => utf16(),
        Some("dfa") => dense_dfa(),
        Some("hybrid") => hybrid_dfa(),
        Some("stack") => stack_caps(),
        Some("rank") => rank(),
        Some("literal") => literal(),
        _ => {
            eprintln!(
                "usage: oracle syntax|unicode-class|nfa|glob|sparse-dfa|dfa-search|dfa|hybrid|stack|graphemes|utf16|rank|literal < corpus > records"
            );
            std::process::exit(2);
        }
    }
}

fn rank() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for b in 0..=255u8 {
        writeln!(out, "{{\"byte\":{b},\"rank\":{}}}", regex_syntax::hir::literal::rank(b)).unwrap();
    }
}

fn syntax() {
    syntax_corpus(|pattern, cfg| Some(syntax_record(pattern, cfg)));
}

/// Read the syntax corpus on stdin and write `record` of each (pattern, configuration) it
/// gives a record for.
fn syntax_corpus(record: impl Fn(&str, &[(&str, &str)]) -> Option<String>) {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut words = line.split(' ');
        let pattern = String::from_utf8(unhex(words.next().unwrap())).unwrap();
        let opts: Vec<(&str, &str)> = words.map(|w| w.split_once('=').unwrap()).collect();
        let cfgs: Vec<&[(&str, &str)]> =
            if opts.is_empty() { CONFIGS.to_vec() } else { vec![&opts[..]] };
        for cfg in cfgs {
            if let Some(r) = record(&pattern, cfg) {
                writeln!(out, "{r}").unwrap();
            }
        }
    }
}

/// `{"pattern":..,"config":{..},"prefix":S,"prefix_opt":S,"suffix":S,"suffix_opt":S}`, or
/// nothing when the pattern does not parse or translate. S is `null` for an infinite
/// sequence, else its literals in order as `["<hex bytes>",<exact>]`.
fn literal_record(pattern: &str, cfg: &[(&str, &str)]) -> Option<String> {
    use regex_syntax::hir::literal::{ExtractKind, Extractor, Seq};
    let (pb, tb) = builders(cfg);
    let ast = pb.build().parse(pattern).ok()?;
    let hir = tb.build().translate(pattern, &ast).ok()?;
    let seq_json = |s: &Seq| match s.literals() {
        None => "null".to_string(),
        Some(lits) => {
            let items: Vec<String> = lits
                .iter()
                .map(|l| format!("[\"{}\",{}]", l.as_bytes().iter().map(|b| format!("{b:02x}")).collect::<String>(), l.is_exact()))
                .collect();
            format!("[{}]", items.join(","))
        }
    };
    let pre = Extractor::new().kind(ExtractKind::Prefix).extract(&hir);
    let suf = Extractor::new().kind(ExtractKind::Suffix).extract(&hir);
    let (mut pre_opt, mut suf_opt) = (pre.clone(), suf.clone());
    pre_opt.optimize_for_prefix_by_preference();
    suf_opt.optimize_for_suffix_by_preference();
    let config: Vec<String> = cfg.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect();
    Some(format!(
        "{{\"pattern\":{},\"config\":{{{}}},\"prefix\":{},\"prefix_opt\":{},\"suffix\":{},\"suffix_opt\":{}}}",
        json_str(pattern),
        config.join(","),
        seq_json(&pre),
        seq_json(&pre_opt),
        seq_json(&suf),
        seq_json(&suf_opt),
    ))
}

fn literal() {
    syntax_corpus(literal_record);
}

/// The AST parser and translator builders for a configuration, as overrides of the defaults.
fn builders(cfg: &[(&str, &str)]) -> (ParserBuilder, TranslatorBuilder) {
    let mut pb = ParserBuilder::new();
    let mut tb = TranslatorBuilder::new();
    for &(k, v) in cfg {
        let yes = v == "true";
        match k {
            "ignore_whitespace" => drop(pb.ignore_whitespace(yes)),
            "nest_limit" => drop(pb.nest_limit(v.parse().unwrap())),
            "octal" => drop(pb.octal(yes)),
            "empty_min_range" => drop(pb.empty_min_range(yes)),
            "utf8" => drop(tb.utf8(yes)),
            "line_terminator" => drop(tb.line_terminator(v.parse().unwrap())),
            "case_insensitive" => drop(tb.case_insensitive(yes)),
            "multi_line" => drop(tb.multi_line(yes)),
            "dot_matches_new_line" => drop(tb.dot_matches_new_line(yes)),
            "crlf" => drop(tb.crlf(yes)),
            "swap_greed" => drop(tb.swap_greed(yes)),
            "unicode" => drop(tb.unicode(yes)),
            _ => panic!("unknown option {k}"),
        }
    }
    (pb, tb)
}

fn syntax_record(pattern: &str, cfg: &[(&str, &str)]) -> String {
    let (pb, tb) = builders(cfg);
    let config: Vec<String> = cfg.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect();
    let mut r = format!("{{\"pattern\":{},\"config\":{{{}}}", json_str(pattern), config.join(","));
    let x = cfg.contains(&("ignore_whitespace", "true"));
    let ast = match pb.build().parse(pattern) {
        Err(e) => {
            let features = lexical_features(pattern, x);
            write!(r, ",\"ast_error\":{}", error(format!("{:?}", e.kind()), e.span())).unwrap();
            write!(r, ",\"features\":{}}}", json_list(&features)).unwrap();
            return r;
        }
        Ok(ast) => ast,
    };
    let mut features = BTreeSet::new();
    if x {
        features.insert("ignore-whitespace");
    }
    ast_features(&ast, &mut features);
    write!(r, ",\"ast\":{}", json_str(&ast.to_string())).unwrap();
    write!(r, ",\"features\":{}", json_list(&features)).unwrap();
    let hir = match tb.build().translate(pattern, &ast) {
        Err(e) => {
            write!(r, ",\"hir_error\":{}}}", error(format!("{:?}", e.kind()), e.span())).unwrap();
            return r;
        }
        Ok(hir) => hir,
    };
    let s = hir.to_string();
    if s.len() <= HIR_MAX {
        write!(r, ",\"hir\":{}", json_str(&s)).unwrap();
    } else {
        write!(r, ",\"hir_len\":{},\"hir_hash\":\"{:016x}\"", s.len(), fnv1a64(s.as_bytes()))
            .unwrap();
    }
    let p = hir.properties();
    let opt = |n: Option<usize>| n.map_or("null".to_string(), |n| n.to_string());
    write!(
        r,
        ",\"props\":{{\"minimum_len\":{},\"maximum_len\":{},\"look_set\":{},\
         \"look_set_prefix\":{},\"look_set_suffix\":{},\"look_set_prefix_any\":{},\
         \"look_set_suffix_any\":{},\"is_utf8\":{},\"explicit_captures_len\":{},\
         \"static_explicit_captures_len\":{},\"is_literal\":{},\"is_alternation_literal\":{}}}}}",
        opt(p.minimum_len()),
        opt(p.maximum_len()),
        p.look_set().bits,
        p.look_set_prefix().bits,
        p.look_set_suffix().bits,
        p.look_set_prefix_any().bits,
        p.look_set_suffix_any().bits,
        p.is_utf8(),
        p.explicit_captures_len(),
        opt(p.static_explicit_captures_len()),
        p.is_literal(),
        p.is_alternation_literal(),
    )
    .unwrap();
    r
}

/// `{"pattern":..,"ranges":N,"hash":H}` with H the `fnv1a64` of every range as
/// `<start>-<end>\n` in lower-case hex, or `{"pattern":..,"error":"<ErrorKind variant>"}`.
/// Every pattern must parse. The translator turns an empty class into `Hir::fail` (an empty
/// byte class) and a one-scalar class into a literal; both are read back as ranges.
fn unicode_class() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let pattern = line.unwrap();
        let ast = ParserBuilder::new().build().parse(&pattern).unwrap_or_else(|e| {
            panic!("{pattern}: does not parse: {e}");
        });
        let mut r = format!("{{\"pattern\":{}", json_str(&pattern));
        match TranslatorBuilder::new().build().translate(&pattern, &ast) {
            Err(e) => {
                let kind = format!("{:?}", e.kind());
                assert!(kind.starts_with("Unicode"), "{pattern}: {kind}");
                write!(r, ",\"error\":{}}}", json_str(&kind)).unwrap();
            }
            Ok(hir) => {
                let ranges: Vec<(u32, u32)> = match hir.kind() {
                    HirKind::Class(Class::Unicode(c)) => {
                        c.ranges().iter().map(|r| (r.start() as u32, r.end() as u32)).collect()
                    }
                    HirKind::Class(Class::Bytes(c)) if c.ranges().is_empty() => vec![],
                    HirKind::Literal(lit) => {
                        let s = std::str::from_utf8(&lit.0).unwrap();
                        assert_eq!(s.chars().count(), 1, "{pattern}");
                        let c = s.chars().next().unwrap() as u32;
                        vec![(c, c)]
                    }
                    k => panic!("{pattern}: unexpected HIR {k:?}"),
                };
                let text: String = ranges.iter().map(|(s, e)| format!("{s:x}-{e:x}\n")).collect();
                write!(r, ",\"ranges\":{},\"hash\":\"{:016x}\"}}", ranges.len(),
                    fnv1a64(text.as_bytes())).unwrap();
            }
        }
        writeln!(out, "{r}").unwrap();
    }
}

/// `{"which_captures":"all","patterns":[..],"debug":D}` with D the NFA's `Debug` form, or `"error"`
/// with the `BuildError`'s message. Default compiler configuration apart from
/// `which_captures` and `shrink(false)` (the default too). A line whose first field is
/// `reverse` is compiled with `reverse(true)` and captures `none`, and its record has
/// `"which_captures":"none","reverse":true`. Blank lines and lines starting with `#` are
/// skipped.
fn nfa() {
    use regex_automata::nfa::thompson::{WhichCaptures, NFA};
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut fields = line.split('\t');
        let which = fields.next().unwrap();
        let patterns: Vec<&str> = fields.collect();
        let reverse = which == "reverse";
        let wc = match which {
            "all" => WhichCaptures::All,
            "implicit" => WhichCaptures::Implicit,
            "none" | "reverse" => WhichCaptures::None,
            w => panic!("{line}: bad which captures {w}"),
        };
        let ps: Vec<String> = patterns.iter().map(|p| json_str(p)).collect();
        let mut r = if reverse {
            format!("{{\"which_captures\":\"none\",\"reverse\":true,\"patterns\":[{}]", ps.join(","))
        } else {
            format!("{{\"which_captures\":\"{which}\",\"patterns\":[{}]", ps.join(","))
        };
        let config = NFA::config().which_captures(wc).reverse(reverse).shrink(false);
        match NFA::compiler().configure(config).build_many(&patterns) {
            Err(e) => write!(r, ",\"error\":{}}}", json_str(&e.to_string())).unwrap(),
            Ok(nfa) => {
                let d = format!("{nfa:?}");
                write!(r, ",\"debug\":{}}}", json_str(&d)).unwrap();
            }
        }
        writeln!(out, "{r}").unwrap();
    }
}

/// Each corpus line is `file\t<name>`, `prefix\t<name>\t<len>` or
/// `corrupt\t<name>\t<offset>\t<hex>`, naming a file of `testdata/dfa/`. The record repeats
/// the line's fields and adds the `DeserializeError`'s text, `"panic"`, or what was read.
fn sparse_dfa() {
    use regex_automata::{dfa::{sparse::DFA, Automaton, StartKind}, Anchored};
    let mut out = io::BufWriter::new(io::stdout().lock());
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        let mut buf = std::fs::read(format!("testdata/dfa/{}", f[1])).unwrap();
        let mut r = format!("{{\"kind\":{},\"file\":{}", json_str(f[0]), json_str(f[1]));
        match f[0] {
            "file" => {}
            "prefix" => {
                let n: usize = f[2].parse().unwrap();
                buf.truncate(n);
                write!(r, ",\"len\":{n}").unwrap();
            }
            "corrupt" => {
                let off: usize = f[2].parse().unwrap();
                let bytes = unhex(f[3]);
                buf[off..off + bytes.len()].copy_from_slice(&bytes);
                write!(r, ",\"offset\":{off},\"bytes\":{}", json_str(f[3])).unwrap();
            }
            k => panic!("{line}: bad kind {k}"),
        }
        match std::panic::catch_unwind(|| DFA::from_bytes(&buf).map(|(d, n)| (d.to_owned(), n))) {
            Err(_) => r.push_str(",\"error\":\"panic\""),
            Ok(Err(e)) => write!(r, ",\"error\":{}", json_str(&e.to_string())).unwrap(),
            Ok(Ok((dfa, nread))) => {
                let d = format!("{dfa:?}");
                let state_len = d.lines().find_map(|l| l.strip_prefix("state length: ")).unwrap();
                let kind = match dfa.start_kind() {
                    StartKind::Both => "both",
                    StartKind::Unanchored => "unanchored",
                    StartKind::Anchored => "anchored",
                };
                let univ = |m| match dfa.universal_start_state(m) {
                    None => "null".to_string(),
                    Some(id) => id.as_usize().to_string(),
                };
                write!(
                    r,
                    ",\"nread\":{nread},\"debug_len\":{},\"debug_hash\":\"{:016x}\",\
                     \"state_len\":{state_len},\"pattern_len\":{},\"start_kind\":\"{kind}\",\
                     \"alphabet_len\":{},\"has_empty\":{},\"is_utf8\":{},\
                     \"is_always_start_anchored\":{},\"universal_unanchored\":{},\
                     \"universal_anchored\":{}",
                    d.len(),
                    fnv1a64(d.as_bytes()),
                    dfa.pattern_len(),
                    dfa.byte_classes().alphabet_len(),
                    dfa.has_empty(),
                    dfa.is_utf8(),
                    dfa.is_always_start_anchored(),
                    univ(Anchored::No),
                    univ(Anchored::Yes),
                )
                .unwrap();
            }
        }
        r.push('}');
        writeln!(out, "{r}").unwrap();
    }
}

/// Each corpus line is `<file>\t<fwd|rev>\t<yes|no>\t<0|1>\t<start>\t<end>\t<hex>`: a sparse
/// DFA of `testdata/dfa/`, the direction, anchored or not, earliest or not, the span and the
/// haystack. The record repeats the fields and adds `"match":[pattern,offset]`, `"match":null`
/// or the `MatchError`'s `Display` text.
fn dfa_search() {
    use regex_automata::{dfa::{sparse::DFA, Automaton}, Anchored, Input};
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut files: std::collections::HashMap<String, Vec<u8>> = Default::default();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        let bytes = files
            .entry(f[0].to_string())
            .or_insert_with(|| std::fs::read(format!("testdata/dfa/{}", f[0])).unwrap());
        let dfa = DFA::from_bytes(bytes).unwrap().0;
        let (start, end): (usize, usize) = (f[4].parse().unwrap(), f[5].parse().unwrap());
        let hay = unhex(f[6]);
        let input = Input::new(&hay)
            .range(start..end)
            .anchored(if f[2] == "yes" { Anchored::Yes } else { Anchored::No })
            .earliest(f[3] == "1");
        let got = if f[1] == "fwd" { dfa.try_search_fwd(&input) } else { dfa.try_search_rev(&input) };
        let mut r = format!(
            "{{\"file\":{},\"dir\":{},\"anchored\":{},\"earliest\":{},\"start\":{start},\
             \"end\":{end},\"haystack\":{}",
            json_str(f[0]), json_str(f[1]), json_str(f[2]), f[3] == "1", json_str(f[6])
        );
        match got {
            Ok(None) => r.push_str(",\"match\":null"),
            Ok(Some(hm)) => write!(r, ",\"match\":[{},{}]", hm.pattern().as_usize(), hm.offset()).unwrap(),
            Err(e) => write!(r, ",\"error\":{}", json_str(&e.to_string())).unwrap(),
        }
        r.push('}');
        writeln!(out, "{r}").unwrap();
    }
}

fn dense_dfa() {
    use regex_automata::{
        dfa::{dense, StartKind},
        nfa::thompson,
        util::{look::LookMatcher, syntax},
        MatchKind,
    };
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut fields = line.split('\t');
        let opts = fields.next().unwrap();
        let patterns: Vec<&str> = fields.collect();
        let mut cfg = dense::Config::new().accelerate(false);
        let mut syn = syntax::Config::new();
        let mut th = thompson::Config::new();
        for o in opts.split(',').filter(|o| *o != "-") {
            let (k, v) = o.split_once('=').unwrap_or((o, ""));
            cfg = match k {
                "minimize" => cfg.minimize(true),
                "accelerate" => cfg.accelerate(true),
                "anchored" => cfg.start_kind(StartKind::Anchored),
                "unanchored" => cfg.start_kind(StartKind::Unanchored),
                "both" => cfg.start_kind(StartKind::Both),
                "all" => cfg.match_kind(MatchKind::All),
                "each" => cfg.starts_for_each_pattern(true),
                "noclasses" => cfg.byte_classes(false),
                "uwb" => cfg.unicode_word_boundary(true),
                "specialize" => cfg.specialize_start_states(true),
                "quit" => cfg.quit(v.parse().unwrap(), true),
                "dfa-size" => cfg.dfa_size_limit(Some(v.parse().unwrap())),
                "det-size" => cfg.determinize_size_limit(Some(v.parse().unwrap())),
                "reverse" => {
                    th = th.reverse(true);
                    cfg
                }
                "lineterm" => {
                    let b: u8 = v.parse().unwrap();
                    syn = syn.line_terminator(b);
                    let mut lm = LookMatcher::new();
                    lm.set_line_terminator(b);
                    th = th.look_matcher(lm);
                    cfg
                }
                "utf8" if v == "false" => {
                    syn = syn.utf8(false);
                    th = th.utf8(false);
                    cfg
                }
                _ => panic!("{line}: unknown option {o}"),
            };
        }
        let ps: Vec<String> = patterns.iter().map(|p| json_str(p)).collect();
        let mut r = format!("{{\"options\":{},\"patterns\":[{}]", json_str(opts), ps.join(","));
        let built = dense::Builder::new().configure(cfg).syntax(syn).thompson(th).build_many(&patterns);
        match built {
            Err(e) => write!(r, ",\"error\":{}", json_str(&e.to_string())).unwrap(),
            Ok(dfa) => {
                let d = format!("{dfa:#?}");
                let state_len = d.lines().find_map(|l| l.strip_prefix("state length: ")).unwrap();
                if d.len() <= HIR_MAX {
                    write!(r, ",\"debug\":{}", json_str(&d)).unwrap();
                } else {
                    write!(r, ",\"debug_len\":{},\"debug_hash\":\"{:016x}\"", d.len(), fnv1a64(d.as_bytes()))
                        .unwrap();
                }
                write!(r, ",\"state_len\":{state_len}").unwrap();
                let (buf, pad) = dfa.to_bytes_little_endian();
                let dense = &buf[pad..];
                write!(r, ",\"dense_len\":{},\"dense_hash\":\"{:016x}\"", dense.len(), fnv1a64(dense))
                    .unwrap();
                match dfa.to_sparse() {
                    Err(e) => write!(r, ",\"sparse_error\":{}", json_str(&e.to_string())).unwrap(),
                    Ok(sp) => {
                        let s = sp.to_bytes_little_endian();
                        write!(r, ",\"sparse_len\":{},\"sparse_hash\":\"{:016x}\"", s.len(), fnv1a64(&s))
                            .unwrap();
                    }
                }
            }
        }
        r.push('}');
        writeln!(out, "{r}").unwrap();
    }
}

/// A byte as the hybrid corpus writes it: decimal or `0x` hex.
fn corpus_byte(s: &str) -> u8 {
    match s.strip_prefix("0x") {
        Some(h) => u8::from_str_radix(h, 16).unwrap(),
        None => s.parse().unwrap(),
    }
}

/// The options of a `hybrid` corpus line (`all`, `each`, ...), as configurations for the lazy
/// DFA, the parser and the NFA compiler.
fn hybrid_options(
    opts: &str,
    line: &str,
) -> (
    regex_automata::hybrid::dfa::Config,
    regex_automata::util::syntax::Config,
    regex_automata::nfa::thompson::Config,
) {
    use regex_automata::{
        hybrid::dfa,
        nfa::thompson,
        util::{look::LookMatcher, syntax},
        MatchKind,
    };
    let mut cfg = dfa::Config::new();
    let mut syn = syntax::Config::new();
    let mut th = thompson::Config::new();
    for o in opts.split(',').filter(|o| *o != "-") {
        let (k, v) = o.split_once('=').unwrap_or((o, ""));
        cfg = match k {
            "all" => cfg.match_kind(MatchKind::All),
            "each" => cfg.starts_for_each_pattern(true),
            "noclasses" => cfg.byte_classes(false),
            "uwb" => cfg.unicode_word_boundary(true),
            "specialize" => cfg.specialize_start_states(true),
            // A prefilter from the prefix literals: only `regex` lines use it, in `hybrid_regex`.
            "pre" => cfg,
            // `quit=<byte>` or `quit=<lo>..<hi>` (inclusive); decimal or 0x hex; repeatable.
            "quit" => {
                let (lo, hi) = v.split_once("..").unwrap_or((v, v));
                for b in corpus_byte(lo)..=corpus_byte(hi) {
                    cfg = cfg.quit(b, true);
                }
                cfg
            }
            "cap" => cfg.cache_capacity(v.parse().unwrap()),
            "skipcheck" => cfg.skip_cache_capacity_check(true),
            "maxclears" => cfg.minimum_cache_clear_count(Some(v.parse().unwrap())),
            "bytesper" => cfg.minimum_bytes_per_state(Some(v.parse().unwrap())),
            "reverse" => {
                th = th.reverse(true);
                cfg
            }
            "lineterm" => {
                let b: u8 = v.parse().unwrap();
                syn = syn.line_terminator(b);
                let mut lm = LookMatcher::new();
                lm.set_line_terminator(b);
                th = th.look_matcher(lm);
                cfg
            }
            "utf8" if v == "false" => {
                syn = syn.utf8(false);
                th = th.utf8(false);
                cfg
            }
            _ => panic!("{line}: unknown option {o}"),
        };
    }
    (cfg, syn, th)
}

fn hybrid_dfa() {
    use regex_automata::{
        hybrid::dfa,
        nfa::thompson::{self, WhichCaptures},
    };
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut fields = line.split('\t');
        let first = fields.next().unwrap();
        if first == "walk" {
            // `walk\t<options>\t<walk options>\t<pattern>...`
            let opts = fields.next().unwrap();
            let wopts = fields.next().unwrap();
            let patterns: Vec<&str> = fields.collect();
            writeln!(out, "{}", hybrid_walk(&line, opts, wopts, &patterns)).unwrap();
            continue;
        }
        if first == "regex" {
            // `regex\t<options>\t<searches>\t<pattern>...`
            let opts = fields.next().unwrap();
            let searches = fields.next().unwrap();
            let patterns: Vec<&str> = fields.collect();
            writeln!(out, "{}", hybrid_regex(&line, opts, searches, &patterns)).unwrap();
            continue;
        }
        if first == "search" {
            // `search\t<options>\t<searches>\t<pattern>...`
            let opts = fields.next().unwrap();
            let searches = fields.next().unwrap();
            let patterns: Vec<&str> = fields.collect();
            writeln!(out, "{}", hybrid_search(&line, opts, searches, &patterns)).unwrap();
            continue;
        }
        let opts = first;
        let patterns: Vec<&str> = fields.collect();
        let (cfg, syn, th) = hybrid_options(opts, &line);
        let ps: Vec<String> = patterns.iter().map(|p| json_str(p)).collect();
        let mut r = format!("{{\"options\":{},\"patterns\":[{}]", json_str(opts), ps.join(","));
        // One NFA for the minimum query and the build. `Builder::build_many` compiles with
        // captures off, so this does too (the minimum counts the NFA's states).
        let mut compiler = thompson::Compiler::new();
        compiler.syntax(syn).configure(th.which_captures(WhichCaptures::None));
        let nfa = compiler
            .build_many(&patterns)
            .unwrap_or_else(|e| panic!("{line}: the NFA does not compile: {e}"));
        let min = cfg.get_minimum_cache_capacity(&nfa);
        let built = dfa::Builder::new().configure(cfg).build_from_nfa(nfa);
        match (min, built) {
            (Ok(min), Ok(d)) => {
                let classes = d.byte_classes();
                let each: Vec<String> = (0..=255u8).map(|b| classes.get(b).to_string()).collect();
                write!(
                    r,
                    ",\"min\":{min},\"pattern_len\":{},\"stride2\":{},\"alphabet_len\":{},\"classes\":[{}]",
                    d.pattern_len(),
                    classes.stride2(),
                    classes.alphabet_len(),
                    each.join(",")
                )
                .unwrap();
            }
            (Ok(min), Err(e)) => write!(r, ",\"min\":{min},\"error\":{}", json_str(&e.to_string())).unwrap(),
            (Err(m), Err(e)) => write!(
                r,
                ",\"min_error\":{},\"error\":{}",
                json_str(&m.to_string()),
                json_str(&e.to_string())
            )
            .unwrap(),
            (Err(m), Ok(_)) => panic!("{line}: built although the minimum query failed: {m}"),
        }
        r.push('}');
        writeln!(out, "{r}").unwrap();
    }
}

/// One `walk` record of the `hybrid` subcommand (PLAN.md P17.2): build the lazy DFA from the
/// patterns, then walk haystacks through it on one cache, by `start_state` and `next_state`
/// and `next_eoi_state`, recording each ID as `Debug` prints it (the raw value with its tags),
/// the clear count, and for each match state, read at once (a clear makes older IDs invalid),
/// `match_len` and the patterns. Walk options, comma-separated:
/// - `rev`: a reverse walk (the span's bytes from its end, the look-behind byte after it);
/// - `anch=yes` or `anch=<n>`: anchored, for all patterns or for pattern `n`;
/// - `span=<lo>..<hi>`: the part of the haystack walked (default: all of it);
/// - `win=<n>`: the haystack's logical start. Rust has no such thing, so it walks `hay[n..]`
///   with the span moved back by `n`; the port walks the whole haystack with that start;
/// - `hay=<hex>`: the haystack; `then=<hex>` (repeatable): a further haystack, walked whole
///   (same direction and mode) on the same cache, after `cache.reset()` if `reset` is given.
fn hybrid_walk(line: &str, opts: &str, wopts: &str, patterns: &[&str]) -> String {
    use regex_automata::{
        hybrid::dfa::{Cache, DFA},
        util::start,
        Anchored, Input, PatternID,
    };
    let (cfg, syn, th) = hybrid_options(opts, line);
    let ps: Vec<String> = patterns.iter().map(|p| json_str(p)).collect();
    let dfa = match DFA::builder().configure(cfg).syntax(syn).thompson(th).build_many(patterns) {
        Ok(dfa) => dfa,
        // A line whose DFA does not build: the record is the error, and no walk.
        Err(e) => {
            return format!(
                "{{\"walk\":true,\"options\":{},\"walk_options\":{},\"patterns\":[{}],\"build_error\":{}}}",
                json_str(opts),
                json_str(wopts),
                ps.join(","),
                json_str(&e.to_string())
            );
        }
    };
    let (mut rev, mut anch, mut span, mut win, mut hay) = (false, Anchored::No, None, 0usize, vec![]);
    let (mut thens, mut reset) = (vec![], false);
    for o in wopts.split(',').filter(|o| *o != "-") {
        let (k, v) = o.split_once('=').unwrap_or((o, ""));
        match k {
            "rev" => rev = true,
            "anch" if v == "yes" => anch = Anchored::Yes,
            "anch" => anch = Anchored::Pattern(PatternID::new(v.parse().unwrap()).unwrap()),
            "span" => {
                let (lo, hi) = v.split_once("..").unwrap();
                span = Some((lo.parse::<usize>().unwrap(), hi.parse::<usize>().unwrap()));
            }
            "win" => win = v.parse().unwrap(),
            "hay" => hay = unhex(v),
            "then" => thens.push(unhex(v)),
            "reset" => reset = true,
            _ => panic!("{line}: unknown walk option {o}"),
        }
    }
    let debug = |sid: &dyn std::fmt::Debug| json_str(&format!("{sid:?}"));
    let walk = |cache: &mut Cache, hay: &[u8], span: (usize, usize)| -> String {
        let input = Input::new(hay).span(span.0..span.1).anchored(anch);
        let config = if rev {
            start::Config::from_input_reverse(&input)
        } else {
            start::Config::from_input_forward(&input)
        };
        let mut ids: Vec<String> = vec![];
        let mut matches: Vec<String> = vec![];
        let mut error: Option<String> = None;
        let note = |cache: &Cache, sid: regex_automata::hybrid::LazyStateID, ids: &mut Vec<String>, matches: &mut Vec<String>| {
            if sid.is_match() {
                let n = dfa.match_len(cache, sid);
                let pids: Vec<String> =
                    (0..n).map(|k| dfa.match_pattern(cache, sid, k).as_usize().to_string()).collect();
                matches.push(format!("[{},{n},[{}]]", ids.len(), pids.join(",")));
            }
            ids.push(debug(&sid));
        };
        match dfa.start_state(cache, &config) {
            Err(e) => error = Some(e.to_string()),
            Ok(mut sid) => {
                note(cache, sid, &mut ids, &mut matches);
                let bytes: Vec<u8> = if rev {
                    hay[span.0..span.1].iter().rev().copied().collect()
                } else {
                    hay[span.0..span.1].to_vec()
                };
                for &b in &bytes {
                    match dfa.next_state(cache, sid, b) {
                        Ok(n) => {
                            sid = n;
                            note(cache, sid, &mut ids, &mut matches);
                        }
                        Err(e) => {
                            error = Some(e.to_string());
                            break;
                        }
                    }
                }
                if error.is_none() {
                    match dfa.next_eoi_state(cache, sid) {
                        Ok(n) => note(cache, n, &mut ids, &mut matches),
                        Err(e) => error = Some(e.to_string()),
                    }
                }
            }
        }
        let mut r = format!(
            "{{\"ids\":[{}],\"matches\":[{}],\"clears\":{}",
            ids.join(","),
            matches.join(","),
            cache.clear_count()
        );
        if let Some(e) = error {
            write!(r, ",\"error\":{}", json_str(&e)).unwrap();
        }
        r.push('}');
        r
    };
    let mut cache = dfa.create_cache();
    let mem0 = cache.memory_usage();
    let hay_w = &hay[win..];
    let span = span.unwrap_or((win, hay.len()));
    let mut walks = vec![walk(&mut cache, hay_w, (span.0 - win, span.1 - win))];
    for h in &thens {
        if reset {
            dfa.reset_cache(&mut cache);
        }
        walks.push(walk(&mut cache, h, (0, h.len())));
    }
    format!(
        "{{\"walk\":true,\"options\":{},\"walk_options\":{},\"patterns\":[{}],\"mem0\":{mem0},\"walks\":[{}]}}",
        json_str(opts),
        json_str(wopts),
        ps.join(","),
        walks.join(",")
    )
}

/// One `search` record of the `hybrid` subcommand (PLAN.md P17.3): build the lazy DFA, then run
/// `try_search_fwd` or `try_search_rev` for each `;`-separated search on one cache. A search is
/// comma-separated options:
/// - `rev`: `try_search_rev` (default `try_search_fwd`);
/// - `anch=yes` or `anch=<n>`: anchored, for all patterns or for pattern `n`;
/// - `earliest`: `Input::earliest(true)`;
/// - `span=<lo>..<hi>`: the span searched (default: from `win` to the end);
/// - `win=<n>`: the haystack's logical start. Rust has no such thing, so the oracle searches
///   the slice `hay[n..]` with the span moved back by `n`, and rebases the offset of the match or
///   of the error by `n`; the port searches the whole haystack with `haystackStart = n`;
/// - `hay=<hex>`: the haystack (kept for the searches after it that give none);
/// - `reset`: `Cache::reset` before the search.
/// The record has `searches` (the line's, joined by `;`) and, for each search, `match`
/// (`[pattern, offset]` or null) or `error` (`kind` and the kind's fields), and `clears` and `mem`
/// (the cache's clear count and `memory_usage` after the search: where a give-up of the port would
/// differ, the memory counts show why).
fn hybrid_search(line: &str, opts: &str, searches: &str, patterns: &[&str]) -> String {
    use regex_automata::{hybrid::dfa::DFA, Anchored, Input, MatchErrorKind, PatternID};
    let (cfg, syn, th) = hybrid_options(opts, line);
    let ps: Vec<String> = patterns.iter().map(|p| json_str(p)).collect();
    let dfa = match DFA::builder().configure(cfg).syntax(syn).thompson(th).build_many(patterns) {
        Ok(dfa) => dfa,
        Err(e) => {
            return format!(
                "{{\"search\":true,\"options\":{},\"searches\":{},\"patterns\":[{}],\"build_error\":{}}}",
                json_str(opts),
                json_str(searches),
                ps.join(","),
                json_str(&e.to_string())
            );
        }
    };
    let mut cache = dfa.create_cache();
    let mut hay: Vec<u8> = vec![];
    let mut results: Vec<String> = vec![];
    for spec in searches.split(';') {
        let (mut rev, mut anch, mut earliest, mut span, mut win, mut reset) =
            (false, Anchored::No, false, None, 0usize, false);
        for o in spec.split(',').filter(|o| *o != "-") {
            let (k, v) = o.split_once('=').unwrap_or((o, ""));
            match k {
                "rev" => rev = true,
                "anch" if v == "yes" => anch = Anchored::Yes,
                "anch" => anch = Anchored::Pattern(PatternID::new(v.parse().unwrap()).unwrap()),
                "earliest" => earliest = true,
                "span" => {
                    let (lo, hi) = v.split_once("..").unwrap();
                    span = Some((lo.parse::<usize>().unwrap(), hi.parse::<usize>().unwrap()));
                }
                "win" => win = v.parse().unwrap(),
                "hay" => hay = unhex(v),
                "reset" => reset = true,
                _ => panic!("{line}: unknown search option {o}"),
            }
        }
        if reset {
            dfa.reset_cache(&mut cache);
        }
        let (lo, hi) = span.unwrap_or((win, hay.len()));
        let input = Input::new(&hay[win..]).span(lo - win..hi - win).anchored(anch).earliest(earliest);
        let got = if rev { dfa.try_search_rev(&mut cache, &input) } else { dfa.try_search_fwd(&mut cache, &input) };
        let body = match got {
            Ok(None) => "\"match\":null".to_string(),
            Ok(Some(hm)) => format!("\"match\":[{},{}]", hm.pattern().as_usize(), hm.offset() + win),
            Err(e) => match e.kind() {
                MatchErrorKind::Quit { byte, offset } => {
                    format!("\"error\":{{\"kind\":\"quit\",\"byte\":{byte},\"offset\":{}}}", offset + win)
                }
                MatchErrorKind::GaveUp { offset } => {
                    format!("\"error\":{{\"kind\":\"gave_up\",\"offset\":{}}}", offset + win)
                }
                MatchErrorKind::HaystackTooLong { len } => {
                    format!("\"error\":{{\"kind\":\"haystack_too_long\",\"len\":{len}}}")
                }
                MatchErrorKind::UnsupportedAnchored { mode } => {
                    let m = match mode {
                        Anchored::Yes => "\"yes\"".to_string(),
                        Anchored::No => "\"no\"".to_string(),
                        Anchored::Pattern(pid) => pid.as_usize().to_string(),
                    };
                    format!("\"error\":{{\"kind\":\"unsupported_anchored\",\"mode\":{m}}}")
                }
                _ => panic!("{line}: a match error kind the oracle does not know"),
            },
        };
        results.push(format!(
            "{{{body},\"clears\":{},\"mem\":{}}}",
            cache.clear_count(),
            cache.memory_usage()
        ));
    }
    format!(
        "{{\"search\":true,\"options\":{},\"searches\":{},\"patterns\":[{}],\"results\":[{}]}}",
        json_str(opts),
        json_str(searches),
        ps.join(","),
        results.join(",")
    )
}

/// A `MatchError` as a record's `error` object (the kinds of `hybrid_search`), rebased by `win`.
fn match_error_json(e: &regex_automata::MatchError, win: usize, line: &str) -> String {
    use regex_automata::{Anchored, MatchErrorKind};
    match e.kind() {
        MatchErrorKind::Quit { byte, offset } => {
            format!("{{\"kind\":\"quit\",\"byte\":{byte},\"offset\":{}}}", offset + win)
        }
        MatchErrorKind::GaveUp { offset } => {
            format!("{{\"kind\":\"gave_up\",\"offset\":{}}}", offset + win)
        }
        MatchErrorKind::HaystackTooLong { len } => {
            format!("{{\"kind\":\"haystack_too_long\",\"len\":{len}}}")
        }
        MatchErrorKind::UnsupportedAnchored { mode } => {
            let m = match mode {
                Anchored::Yes => "\"yes\"".to_string(),
                Anchored::No => "\"no\"".to_string(),
                Anchored::Pattern(pid) => pid.as_usize().to_string(),
            };
            format!("{{\"kind\":\"unsupported_anchored\",\"mode\":{m}}}")
        }
        _ => panic!("{line}: a match error kind the oracle does not know"),
    }
}

/// One `regex` record of the `hybrid` subcommand (PLAN.md P17.4): build a `hybrid::regex::Regex`
/// (two lazy DFAs: `Regex::builder().syntax().thompson().dfa().build_many()`), then run each
/// `;`-separated search on one `regex::Cache`. A search is comma-separated options:
/// - `anch=yes` or `anch=<n>`, `earliest`, `span=<lo>..<hi>`, `win=<n>`, `hay=<hex>` and `reset`
///   (`Cache::reset` before the search), as for `hybrid_search` (`win` makes the oracle search the
///   slice `hay[n..]` with the span moved back and the offsets of a match or an error moved on);
/// - `iter`: not one `Regex::try_search` but `util::iter::Searcher::try_advance` over it, until
///   it returns `None` or an error, or `limit=<n>` matches (the matches before an error are kept);
/// and a build option `pre`: the prefilter of the prefix literals (`Prefilter::from_hirs_prefix`
/// for the DFA's match kind), as the suite's `prefilter` test builds it.
/// A search's record: `match` (`[pattern, start, end]` or null), or `matches` for `iter`, and
/// `error` when the search stopped on one, and `clears` (`[forward, reverse]` clear counts of the
/// cache after the search). `prefilter` in the record says whether `pre` built a prefilter.
fn hybrid_regex(line: &str, opts: &str, searches: &str, patterns: &[&str]) -> String {
    use regex_automata::{
        hybrid::regex::Regex,
        util::{iter::Searcher, prefilter::Prefilter, syntax},
        Anchored, Input, MatchKind, PatternID,
    };
    let (mut cfg, syn, th) = hybrid_options(opts, line);
    let ps: Vec<String> = patterns.iter().map(|p| json_str(p)).collect();
    let mut has_pre = false;
    if opts.split(',').any(|o| o == "pre") {
        let kind = if opts.split(',').any(|o| o == "all") { MatchKind::All } else { MatchKind::LeftmostFirst };
        let hirs: Vec<_> = patterns.iter().map(|p| syntax::parse_with(p, &syn).unwrap()).collect();
        let pre = Prefilter::from_hirs_prefix(kind, &hirs);
        has_pre = pre.is_some();
        cfg = cfg.prefilter(pre);
    }
    let head = format!(
        "\"regex\":true,\"options\":{},\"searches\":{},\"patterns\":[{}]",
        json_str(opts),
        json_str(searches),
        ps.join(",")
    );
    let re = match Regex::builder().syntax(syn).thompson(th).dfa(cfg).build_many(patterns) {
        Ok(re) => re,
        Err(e) => return format!("{{{head},\"build_error\":{}}}", json_str(&e.to_string())),
    };
    let mut cache = re.create_cache();
    let mut hay: Vec<u8> = vec![];
    let mut results: Vec<String> = vec![];
    for spec in searches.split(';') {
        let (mut anch, mut earliest, mut span, mut win, mut reset, mut iter, mut limit) =
            (Anchored::No, false, None, 0usize, false, false, usize::MAX);
        for o in spec.split(',').filter(|o| *o != "-") {
            let (k, v) = o.split_once('=').unwrap_or((o, ""));
            match k {
                "anch" if v == "yes" => anch = Anchored::Yes,
                "anch" => anch = Anchored::Pattern(PatternID::new(v.parse().unwrap()).unwrap()),
                "earliest" => earliest = true,
                "span" => {
                    let (lo, hi) = v.split_once("..").unwrap();
                    span = Some((lo.parse::<usize>().unwrap(), hi.parse::<usize>().unwrap()));
                }
                "win" => win = v.parse().unwrap(),
                "hay" => hay = unhex(v),
                "reset" => reset = true,
                "iter" => iter = true,
                "limit" => limit = v.parse().unwrap(),
                _ => panic!("{line}: unknown search option {o}"),
            }
        }
        if reset {
            re.reset_cache(&mut cache);
        }
        let (lo, hi) = span.unwrap_or((win, hay.len()));
        let input = Input::new(&hay[win..]).span(lo - win..hi - win).anchored(anch).earliest(earliest);
        let m_json = |m: &regex_automata::Match| {
            format!("[{},{},{}]", m.pattern().as_usize(), m.start() + win, m.end() + win)
        };
        let body = if iter {
            let mut it = Searcher::new(input);
            let mut ms: Vec<String> = vec![];
            let mut err = String::new();
            while ms.len() < limit {
                match it.try_advance(|i| re.try_search(&mut cache, i)) {
                    Ok(None) => break,
                    Ok(Some(m)) => ms.push(m_json(&m)),
                    Err(e) => {
                        err = format!(",\"error\":{}", match_error_json(&e, win, line));
                        break;
                    }
                }
            }
            format!("\"matches\":[{}]{err}", ms.join(","))
        } else {
            match re.try_search(&mut cache, &input) {
                Ok(None) => "\"match\":null".to_string(),
                Ok(Some(m)) => format!("\"match\":{}", m_json(&m)),
                Err(e) => format!("\"error\":{}", match_error_json(&e, win, line)),
            }
        };
        let (f, r) = cache.as_parts();
        results.push(format!("{{{body},\"clears\":[{},{}]}}", f.clear_count(), r.clear_count()));
    }
    format!("{{{head},\"prefilter\":{has_pre},\"results\":[{}]}}", results.join(","))
}

/// The `stack` subcommand (PLAN.md P17.3b): the capacity of a `Vec<StateID>` after each step of a
/// sequence of the operations the determinizer's stack sees (`util/determinize/mod.rs:384-420`):
/// `p` (`push`), `e<n>` (`extend` with `alternates[1..].iter().rev()`, `n` elements: the
/// `TrustedLen` path that reserves `n`), `x` (`pop`). One line per sequence, the operations
/// separated by commas; a record has the line and `caps`, the capacity after each operation.
fn stack_caps() {
    use regex_automata::util::primitives::StateID;
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut v: Vec<StateID> = Vec::new();
        let mut caps: Vec<String> = vec![];
        for op in line.split(',') {
            match op {
                "p" => v.push(StateID::ZERO),
                "x" => {
                    v.pop();
                }
                _ => {
                    let n: usize = op.strip_prefix('e').unwrap().parse().unwrap();
                    let alternates: Vec<StateID> = vec![StateID::ZERO; n + 1];
                    v.extend(alternates[1..].iter().rev());
                }
            }
            caps.push(v.capacity().to_string());
        }
        writeln!(out, "{{\"ops\":{},\"caps\":[{}]}}", json_str(&line), caps.join(",")).unwrap();
    }
}

fn graphemes() {
    use bstr::ByteSlice;
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let ends: Vec<String> = unhex(&line).grapheme_indices().map(|(_, e, _)| e.to_string()).collect();
        writeln!(out, "{{\"haystack\":{},\"ends\":[{}]}}", json_str(&line), ends.join(",")).unwrap();
    }
}

/// One encoding_rs decoder per corpus line (P11.14a). A step is `feed:room:last`: the decoder
/// gets up to `feed` bytes of what is left of the input (a cursor that moves by what each call
/// read), a destination of `room` bytes, and `last`; the record keeps what the call returned and
/// the bytes it wrote. A record ends after the call that finishes the decoder (`last` and
/// `InputEmpty`), because encoding_rs panics on a decoder that has finished.
///
/// encoding_rs panics in one more place the corpus must avoid: a call that starts after the
/// first byte of a BOM was the whole of the first call (`SeenUtf16*First`), with less than 4
/// bytes of room, and with input or `last`, decodes that byte alone into the room and panics on
/// `OutputFull` (`decode_to_utf8_after_one_potential_bom_byte`). The corpus script keeps such
/// rooms at 4 or more; this function stops with a message if it did not.
fn utf16() {
    use encoding_rs::{CoderResult, DecoderResult, UTF_16BE, UTF_16LE};
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        if f[0] == "reader" {
            utf16_reader(&f, &line, &mut out);
            continue;
        }
        assert_eq!(f.len(), 4, "bad corpus line {line}");
        let (enc, first_bom) = match f[0] {
            "le" => (UTF_16LE, 0xFFu8),
            "be" => (UTF_16BE, 0xFEu8),
            _ => panic!("bad encoding in corpus line {line}"),
        };
        let replace = f[1] == "1";
        let input = if f[2] == "-" { vec![] } else { unhex(f[2]) };
        let mut dec = enc.new_decoder_with_bom_removal();
        let (mut pos, mut started, mut seen_first) = (0usize, false, false);
        let mut calls = vec![];
        for step in f[3].split(',').filter(|s| !s.is_empty()) {
            let p: Vec<&str> = step.split(':').collect();
            let feed = p[0].parse::<usize>().unwrap().min(input.len() - pos);
            let room = p[1].parse::<usize>().unwrap();
            let last = p[2] == "1";
            let src = &input[pos..pos + feed];
            let mut starts_seen_first = false;
            if seen_first {
                if feed > 0 || last {
                    assert!(room >= 4, "corpus step {step} would panic encoding_rs: {line}");
                    seen_first = false;
                }
            } else if !started && feed == 1 && !last && src[0] == first_bom {
                starts_seen_first = true;
            }
            if feed > 0 || last {
                started = true;
            }
            let mut dst = vec![0xAAu8; room];
            let (result, read, written, had_errors, finished) = if replace {
                let (r, read, written, had) = dec.decode_to_utf8(src, &mut dst, last);
                let name = match r {
                    CoderResult::InputEmpty => "input_empty",
                    CoderResult::OutputFull => "output_full",
                };
                (name.to_string(), read, written, Some(had), last && r == CoderResult::InputEmpty)
            } else {
                let (r, read, written) = dec.decode_to_utf8_without_replacement(src, &mut dst, last);
                let name = match r {
                    DecoderResult::InputEmpty => "input_empty".to_string(),
                    DecoderResult::OutputFull => "output_full".to_string(),
                    DecoderResult::Malformed(a, b) => format!("malformed:{a}:{b}"),
                };
                (name, read, written, None, last && r == DecoderResult::InputEmpty)
            };
            if starts_seen_first {
                seen_first = true;
            }
            pos += read;
            let mut rec = format!(
                "{{\"feed\":{feed},\"room\":{room},\"last\":{last},\"result\":\"{result}\",\"read\":{read},\"written\":{written}"
            );
            if let Some(h) = had_errors {
                write!(rec, ",\"had_errors\":{h}").unwrap();
            }
            let hex: String = dst[..written].iter().map(|b| format!("{b:02x}")).collect();
            write!(rec, ",\"out\":\"{hex}\"}}").unwrap();
            calls.push(rec);
            if finished {
                break;
            }
        }
        writeln!(
            out,
            "{{\"kind\":\"decode\",\"enc\":\"{}\",\"replace\":{},\"input\":{},\"calls\":[{}]}}",
            f[0],
            replace,
            json_str(f[2]),
            calls.join(",")
        )
        .unwrap();
    }
}

/// One `reader` line of the `utf16` corpus: a `DecodeReaderBytes` built the way
/// `SearcherBuilder::build` builds it (UTF-8 pass-through, no encoding, `bom_override`) with the
/// line's `strip_bom` and `bom_sniffing` and an internal buffer of the line's size, over the
/// input as a slice (every underlying read returns what is asked, up to the end). It is read with
/// caller buffers of the listed sizes in turn, cyclically, until a read returns 0, and twice
/// more. The record has each read's size and the bytes it returned.
fn utf16_reader(f: &[&str], line: &str, out: &mut impl Write) {
    use encoding_rs_io::DecodeReaderBytesBuilder;
    use std::io::Read;
    assert_eq!(f.len(), 6, "bad reader line {line}");
    let (strip, sniff) = (f[1] == "1", f[2] == "1");
    let bufsize: usize = f[3].parse().unwrap();
    let input = if f[4] == "-" { vec![] } else { unhex(f[4]) };
    let sizes: Vec<usize> = f[5].split(',').map(|s| s.parse().unwrap()).collect();
    assert!(sizes.iter().all(|&n| n > 0), "reader sizes must be positive: {line}");
    let mut rdr = DecodeReaderBytesBuilder::new()
        .encoding(None)
        .utf8_passthru(true)
        .strip_bom(strip)
        .bom_override(true)
        .bom_sniffing(sniff)
        .build_with_buffer(&input[..], vec![0u8; bufsize])
        .unwrap();
    let mut reads = vec![];
    let mut after_end = 0;
    for i in 0.. {
        assert!(i < 400_000, "reader line never ends: {line}");
        let size = sizes[i % sizes.len()];
        let mut buf = vec![0xAAu8; size];
        let n = rdr.read(&mut buf).unwrap();
        let hex: String = buf[..n].iter().map(|b| format!("{b:02x}")).collect();
        reads.push(format!("{{\"size\":{size},\"out\":\"{hex}\"}}"));
        if n == 0 {
            after_end += 1;
            if after_end == 3 {
                break;
            }
        }
    }
    writeln!(
        out,
        "{{\"kind\":\"reader\",\"strip\":{strip},\"sniff\":{sniff},\"bufsize\":{bufsize},\"input\":{},\"sizes\":[{}],\"reads\":[{}]}}",
        json_str(f[4]),
        f[5],
        reads.join(",")
    )
    .unwrap();
}

/// `{"kind":"<variant name without payload>","span":[offset,line,column, offset,line,column]}`
/// The option sets every glob is built with: default, gitignore's (literal separator, and
/// that plus case insensitivity), and no backslash escape with empty alternates.
const GLOB_OPTS: &[&str] = &["", "litsep", "litsep,casei", "nobsesc,ealtre"];

fn glob() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let (mut paths, mut globs) = (vec![], vec![]);
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (kind, hex) = line.split_once('\t').unwrap();
        let s = String::from_utf8(unhex(hex)).unwrap();
        match kind {
            "path" => paths.push(s),
            "glob" => globs.push(s),
            _ => panic!("bad corpus line {line}"),
        }
    }
    let quoted: Vec<String> = paths.iter().map(|p| json_str(p)).collect();
    writeln!(out, "{{\"paths\":[{}]}}", quoted.join(",")).unwrap();
    for g in &globs {
        for &opts in GLOB_OPTS {
            let mut b = globset::GlobBuilder::new(g);
            for o in opts.split(',').filter(|o| !o.is_empty()) {
                match o {
                    "litsep" => drop(b.literal_separator(true)),
                    "casei" => drop(b.case_insensitive(true)),
                    "nobsesc" => drop(b.backslash_escape(false)),
                    "ealtre" => drop(b.empty_alternates(true)),
                    _ => panic!("unknown glob option {o}"),
                }
            }
            let mut r = format!("{{\"glob\":{},\"opts\":{}", json_str(g), json_str(opts));
            match b.build() {
                Err(e) => write!(r, ",\"error\":{}}}", json_str(&e.to_string())).unwrap(),
                Ok(glob) => {
                    let m = glob.compile_matcher();
                    let bits: String =
                        paths.iter().map(|p| if m.is_match(p) { '1' } else { '0' }).collect();
                    write!(r, ",\"regex\":{},\"matches\":\"{bits}\"}}", json_str(glob.regex()))
                        .unwrap();
                }
            }
            writeln!(out, "{r}").unwrap();
        }
    }
}

fn error(kind_debug: String, span: &ast::Span) -> String {
    let end = kind_debug.find(|c: char| !c.is_alphanumeric()).unwrap_or(kind_debug.len());
    let (s, e) = (span.start, span.end);
    format!(
        "{{\"kind\":\"{}\",\"span\":[{},{},{},{},{},{}]}}",
        &kind_debug[..end],
        s.offset,
        s.line,
        s.column,
        e.offset,
        e.line,
        e.column
    )
}

/// The AST node kinds a parsed pattern uses, plus `flags` for any flag item and
/// `ignore-whitespace` if the `x` flag is ever named or set by the configuration.
fn ast_features(ast: &Ast, f: &mut BTreeSet<&'static str>) {
    let name = match ast {
        Ast::Empty(_) => "empty",
        Ast::Flags(set) => {
            flag_features(&set.flags, f);
            "flags"
        }
        Ast::Literal(_) => "literal",
        Ast::Dot(_) => "dot",
        Ast::Assertion(_) => "assertion",
        Ast::ClassUnicode(_) => "class-unicode",
        Ast::ClassPerl(_) => "class-perl",
        Ast::ClassBracketed(c) => {
            class_set_features(&c.kind, f);
            "class-bracketed"
        }
        Ast::Repetition(r) => {
            ast_features(&r.ast, f);
            "repetition"
        }
        Ast::Group(g) => {
            if let ast::GroupKind::NonCapturing(flags) = &g.kind {
                flag_features(flags, f);
            }
            ast_features(&g.ast, f);
            "group"
        }
        Ast::Alternation(a) => {
            a.asts.iter().for_each(|x| ast_features(x, f));
            "alternation"
        }
        Ast::Concat(c) => {
            c.asts.iter().for_each(|x| ast_features(x, f));
            "concat"
        }
    };
    f.insert(name);
}

fn flag_features(flags: &ast::Flags, f: &mut BTreeSet<&'static str>) {
    if !flags.items.is_empty() {
        f.insert("flags");
    }
    let x = ast::FlagsItemKind::Flag(ast::Flag::IgnoreWhitespace);
    if flags.items.iter().any(|i| i.kind == x) {
        f.insert("ignore-whitespace");
    }
}

fn class_set_features(set: &ast::ClassSet, f: &mut BTreeSet<&'static str>) {
    match set {
        ast::ClassSet::Item(item) => class_item_features(item, f),
        ast::ClassSet::BinaryOp(op) => {
            class_set_features(&op.lhs, f);
            class_set_features(&op.rhs, f);
        }
    }
}

fn class_item_features(item: &ast::ClassSetItem, f: &mut BTreeSet<&'static str>) {
    match item {
        ast::ClassSetItem::Unicode(_) => drop(f.insert("class-unicode")),
        ast::ClassSetItem::Perl(_) => drop(f.insert("class-perl")),
        ast::ClassSetItem::Bracketed(c) => class_set_features(&c.kind, f),
        ast::ClassSetItem::Union(u) => u.items.iter().for_each(|i| class_item_features(i, f)),
        _ => {}
    }
}

/// A pattern that fails to parse has no AST. Its features are then a conservative guess from
/// the text: every feature outside the base set (empty, literal, dot, assertion, concat,
/// alternation, group, flags) that the parser might meet before the error. Base features are
/// not listed.
fn lexical_features(p: &str, x: bool) -> BTreeSet<&'static str> {
    let mut f = BTreeSet::new();
    if x {
        f.insert("ignore-whitespace");
    }
    let cs: Vec<char> = p.chars().collect();
    let (mut i, mut after_open) = (0, false);
    while i < cs.len() {
        let c = cs[i];
        match c {
            '\\' => {
                match cs.get(i + 1) {
                    Some('d' | 's' | 'w' | 'D' | 'S' | 'W') => drop(f.insert("class-perl")),
                    Some('p' | 'P') => drop(f.insert("class-unicode")),
                    _ => {}
                }
                i += 1;
            }
            '[' => drop(f.insert("class-bracketed")),
            '*' | '+' | '{' => drop(f.insert("repetition")),
            '?' if !after_open => drop(f.insert("repetition")),
            '?' => {
                let flags = cs[i + 1..].iter().take_while(|&&c| c != ')' && c != ':');
                if flags.clone().any(|&c| c == 'x') {
                    f.insert("ignore-whitespace");
                }
            }
            _ => {}
        }
        after_open = c == '(';
        i += 1;
    }
    f
}

fn json_list(items: &BTreeSet<&str>) -> String {
    let items: Vec<String> = items.iter().map(|s| json_str(s)).collect();
    format!("[{}]", items.join(","))
}

fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if (c as u32) < 0x20 => write!(o, "\\u{:04x}", c as u32).unwrap(),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn fnv1a64(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf29ce484222325, |h, &b| (h ^ b as u64).wrapping_mul(0x100000001b3))
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}
