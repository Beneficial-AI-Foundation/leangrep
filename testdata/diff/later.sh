# Cases that need later-tier flags (SCOPE.md). They are expected to fail until the
# matching Phase 11 task is done; that task moves its cases into a file named after
# the feature (for example later-crlf.sh) and requires that file to pass.
fixture tree

t --files -L
t --crlf 'needle$' crlf.txt
t --no-unicode -o '\w+' unicode.txt
t -o -b 'needle' unicode.txt
t -M 100 needle long-line.txt
t -M 100 --max-columns-preview needle long-line.txt
