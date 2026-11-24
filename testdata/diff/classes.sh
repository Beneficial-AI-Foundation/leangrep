# Phase 13 (P13.16, DECISIONS.md A-25): rg 15.2.0 negates a Unicode class wrongly when one of its
# ranges ends at U+D7FF and the next starts at U+E000: the two characters are in the class and in
# its negation. The port keeps rg's behaviour; these cases pin it, so that a "fix" on either side
# shows here. The oracle is rg: no expected output is written here (TESTING.md).

scratch
filef in.txt 'a\n\xed\x9f\xbf\n\xee\x80\x80\nz\n\xed\x9f\xbe\n\xee\x80\x81\n'

# The two characters alone, and with their neighbours: lines 2 and 3 match the class and its negation.
t -n '[\x{D7FF}\x{E000}]' in.txt
t -n '[^\x{D7FF}\x{E000}]' in.txt
t -c '[^\x{0}-\x{D7FF}\x{E000}-\x{10FFFF}]' in.txt
t -n '[^\x{D7FE}-\x{D7FF}\x{E000}-\x{E001}]' in.txt
# Through properties: U+D7FF is unassigned, U+E000 is private use.
t -n '[^\p{Cn}\p{Co}]' in.txt
t -n '[\p{Cn}\p{Co}]' in.txt
# A class meets its own negation.
t -n '[\x{D7FF}\x{E000}&&[^\x{D7FF}\x{E000}]]' in.txt
# Controls, where negation is the complement: one range across the gap, bytes, and one side only.
t -n '\P{C}' in.txt
t -n '[^\x{D000}-\x{F000}]' in.txt
t -n '[^\x{D7FF}]' in.txt
t -n '[^\x{E000}]' in.txt
t -c '(?-u:[^\x00-\x7f\x80-\xff])' in.txt
t -o -n '[^\x{D7FF}\x{E000}a]' in.txt
