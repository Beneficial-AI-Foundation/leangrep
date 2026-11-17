# Core tier. Binary detection: a NUL byte before or after the first match, in files found by
# the directory walk (skipped or cut short) versus files named on the command line.
fixture tree

t needle binary.bin
t needle binary-after-match.dat
t -c needle binary.bin
t -a needle binary.bin
t -a needle binary-after-match.dat
t --binary needle binary.bin
t -l needle -g '*.bin' -g '*.dat'
t --binary needle -g '*.bin' -g '*.dat'
t -a needle -g '*.bin' -g '*.dat'
