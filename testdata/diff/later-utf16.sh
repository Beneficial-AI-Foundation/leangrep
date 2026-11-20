# Later tier (P11.14b): UTF-16 files with a BOM are transcoded to UTF-8 before the search, and
# the offsets, counts and binary detection are those of the UTF-8 text (D-028). `le` and `be`
# below are the text in UTF-16LE or BE after its BOM; `t` is `foo bar\nbaz\nquux foo\n`.
# The expected output is rg's: every group of PLAN.md P11.14b is here at least once.
#
# The read-size cases (`late`, `vlate`) pin how much one read of the decoder returns: a file
# whose first 8 KiB of text holds no NUL prints its first match and then the binary message,
# where the same text in UTF-8 prints only the message (its first 64 KiB read holds the NUL).
# Named, walked and on stdin, in both byte orders, with -c and -U; the UTF-8 BOM file is the
# pass-through path. The big files are built with a loop and iconv.

# u16 LE|BE NAME: the BOM and then stdin as UTF-16, into NAME of the work directory.
u16() {
  mkdir -p "$(dirname "$dir/$2")"
  { if [ "$1" = LE ]; then printf '\xff\xfe'; else printf '\xfe\xff'; fi
    iconv -f UTF-8 -t "UTF-16$1"; } >"$dir/$2"
}

# late_text FILLERS: `foo first`, FILLERS filler lines, a line with a NUL, 50 lines that match.
late_text() {
  local i
  printf 'foo first\n'
  for ((i = 1; i <= $1; i++)); do printf 'line %d filler text\n' "$i"; done
  printf 'x\0y\n'
  for ((i = 1; i <= 50; i++)); do printf 'foo after %d\n' "$i"; done
}

T=$'foo bar\nbaz\nquux foo\n'

# Both byte orders: lines, offsets, columns.
scratch
printf '%s' "$T" | u16 LE le
printf '%s' "$T" | u16 BE be
t -n foo le
t -n foo be
t -b -o foo le
t -b -o foo be
t -b -n baz be
t -b -n baz le
t --column -n foo le
t --column -n foo be
t -c foo le be
t --count-matches foo le be
t -l foo le be
t -v -n foo le
t -C1 -n baz be
t --passthru -n foo le
t -o -n 'o+' be
t -n foo
t_timed --json baz le
t_timed --json foo be
t_timed --stats -c foo le
t_timed --stats -n foo be
t -U -n 'bar\nbaz' le
t -U -n 'bar\nbaz' be
t -U -c 'bar\nbaz' le
t_stdin le -n foo -
t_stdin be -n foo -
t_stdin le -c foo
t_timed --stats foo le

# CRLF, an astral character (U+1F600, a surrogate pair), a non-ASCII BMP character.
scratch
printf 'a\r\nfoo\r\n' | u16 LE crlf
t --crlf -n 'foo$' crlf
t -n 'foo$' crlf
printf 'x \xf0\x9f\x98\x80\nsecond\n' | u16 LE astral
printf 'x \xf0\x9f\x98\x80\nsecond\n' | u16 BE astral-be
t -o -b '😀' astral
t -o -b '😀' astral-be
t -n 'x 😀' astral astral-be
printf 'caf\xc3\xa9 \xe6\x97\xa5\xe6\x9c\xac\n' | u16 LE bmp
t -o -b '日本' bmp
t -i 'CAFÉ' bmp

# Malformed input, after the BOM. The bytes are code units of `a`, U+D800 (a lone high
# surrogate), `b`, `\n`.
scratch
filef hi '\xff\xfea\x00\x00\xd8b\x00\n\x00'
filef lo '\xff\xfea\x00\x00\xdcb\x00\n\x00'
filef odd '\xff\xfea\x00b\x00\n\x00c'
filef hi-end '\xff\xfea\x00\n\x00\x00\xd8'
filef hi-odd '\xff\xfea\x00\n\x00\x00\xd8c'
filef bom-only '\xff\xfe'
filef bom-odd '\xff\xfea'
filef bom-bom '\xff\xfe\xff\xfef\x00o\x00o\x00\n\x00'
filef bom-other '\xff\xfe\xfe\xfff\x00o\x00o\x00\n\x00'
filef be-bom-only '\xfe\xff'
filef be-bom-bom '\xfe\xff\xfe\xff\x00f\x00o\x00o\x00\n'
filef pair-split '\xff\xfea\x00\x3d\xd8\xa9\xdc\n\x00'
filef high-high '\xff\xfe\x3d\xd8\x3d\xd8\xa9\xdc\n\x00'
t -n . hi
t -n . lo
t -n . odd
t -n . hi-end
t -n . hi-odd
t -n . bom-only
t -n . bom-odd
t -n foo bom-bom
t -n foo bom-other
t -n . be-bom-only
t -n foo be-bom-bom
t -n . pair-split
t -n . high-high
t -c . hi lo odd hi-end hi-odd

# Binary detection runs on the transcoded bytes: a U+0000 unit is a NUL byte. A UTF-16LE file
# without a BOM is not transcoded and stays binary (its NULs are the second bytes of units).
scratch
filef nul '\xff\xfea\x00\x00\x00b\x00\n\x00'
filef nobom 'f\x00o\x00o\x00\n\x00'
filef nobom-be '\x00f\x00o\x00o\x00\n'
t -n b nul
t -a -n b nul
t -n . nul
t -c b nul
t -n f nobom
t -n foo nobom
t -a -n f nobom
t -n foo nobom-be
t --binary -n b nul
t -n b

# The read sizes. `late` is 8,947 characters of text with a NUL at offset 8,303 (17,896 bytes in
# UTF-16), `vlate` has the NUL at offset 64,904 (131,098 bytes). Named: the first match, then the
# binary message. Walked: the match and the warning. On stdin: the same as the UTF-8 text on
# stdin (stdin is read 8 KiB at a time).
scratch
late_text 400 | u16 LE late-le.txt
late_text 400 | u16 BE late-be.txt
t -n foo late-le.txt
t -n foo late-be.txt
t -c foo late-le.txt late-be.txt
t -U -n foo late-le.txt
t -U -c foo late-be.txt
t -n foo
t -c foo
t_stdin late-le.txt -n foo -
t_stdin late-be.txt -n foo -
t_stdin late-le.txt -c foo -
t_stdin late-be.txt -U -n foo -
t -a -c foo late-le.txt
t -n 'foo after 50' late-be.txt

scratch
late_text 3000 | u16 LE vlate-le.txt
late_text 3000 | u16 BE vlate-be.txt
t -n foo vlate-le.txt
t -n foo vlate-be.txt
t -c foo vlate-le.txt
t -U -n foo vlate-be.txt
t -n foo
t_stdin vlate-le.txt -n foo -
t_stdin vlate-be.txt -c foo -
t -a -c foo vlate-be.txt

# The UTF-8 text of the same size (the pass-through path): named, only the binary message;
# with a UTF-8 BOM the BOM is stripped and the reads are the same.
scratch
late_text 400 >"$dir/late-u8.txt"
{ printf '\xef\xbb\xbf'; late_text 400; } >"$dir/late-u8bom.txt"
late_text 3000 >"$dir/vlate-u8.txt"
{ printf '\xef\xbb\xbf'; late_text 3000; } >"$dir/vlate-u8bom.txt"
t -n foo late-u8.txt
t -n foo late-u8bom.txt
t -n foo vlate-u8.txt
t -n foo vlate-u8bom.txt
t -n foo
t -c foo late-u8bom.txt
t_stdin late-u8.txt -n foo -
t_stdin vlate-u8bom.txt -n foo -
