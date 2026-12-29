#!/usr/bin/env bash
# Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
# Build and run: see README.md of the folder code.
# Repeats the runs of Q2_extend with the corrected program, with the same arguments and lists as before. Output: Q2_fixed/. usage: Q2_fixed_runs.sh PROCESSES
# Every line of the list: name | from G1? | parts | r a b t | table | lists.   L7all.txt is unpacked from Q2_out/lists/L7all.txt.gz.
cd "$(dirname "$0")"; [ -f Q2_fixed/L7all.txt ] || zcat Q2_out/lists/L7all.txt.gz > Q2_fixed/L7all.txt
M="Q2_out/lists/M2.txt Q2_out/lists/M3.txt Q2_out/lists/M4.txt Q2_out/lists/M5.txt Q2_out/lists/M6.txt"; T9=Q2_largest_by_sizes_to9.txt; L="Q2_rank9_from20.txt Q_list_rank8_from22.txt"
jobs() { while IFS='|' read -r name g1 parts args table lists; do for p in $(seq 0 $((parts-1))); do echo "$name-p$p|$g1|$parts|$p|$args|$table|$lists"; done; done <<X
r8-14-14-t27|0|1|8 14 14 27|$T9|Q2_fixed/L7all.txt $M
r8-14-15-t27|0|1|8 14 15 27|$T9|Q2_fixed/L7all.txt $M
r9-16-16-t45|0|1|9 16 16 45|$T9|Q_list_rank8_from22.txt Q2_fixed/L7all.txt
r9-16-17-t45|0|1|9 16 17 45|$T9|Q_list_rank8_from22.txt Q2_fixed/L7all.txt
r10-16-16-t48|0|1|10 16 16 48|$T9|$L
r10-16-17-t48|0|1|10 16 17 48|$T9|$L
r10-16-18-t48|0|1|10 16 18 48|$T9|$L
r10-16-19-t48|0|1|10 16 19 48|$T9|$L
r10-17-17-t59|0|1|10 17 17 59|$T9|$L
r10-17-18-t59|0|1|10 17 18 59|$T9|$L
r10-17-19-t59|0|1|10 17 19 59|$T9|$L
r10-18-18-t73|0|1|10 18 18 73|$T9|$L
r10-18-19-t73|0|1|10 18 19 73|$T9|$L
r10-19-19-t73|0|1|10 19 19 73|$T9|$L
r10-18-18-t69-from-G1|1|14|10 18 18 69|Q2_bounds_to10.txt|$L
r10-18-19-t69-from-G1|1|14|10 18 19 69|Q2_bounds_to10.txt|$L
r11-20-20-t117-from-G1|1|14|11 20 20 117|Q2_bounds_to10.txt|$L
r11-20-21-t117-from-G1|1|14|11 20 21 117|Q2_bounds_to10.txt|$L
r11-19-19-t95-from-G1|1|1|11 19 19 95|Q2_bounds_climb10.txt|$L
r11-19-20-t95-from-G2|0|14|11 19 20 95|Q2_bounds_climb10.txt|Q2_rank10_17_from50.txt Q2_rank9_from20.txt
r11-19-21-t95-from-G2|0|56|11 19 21 95|Q2_bounds_climb10.txt|Q2_rank10_17_from50.txt Q2_rank9_from20.txt
r12-22-22-t189-from-G1|1|14|12 22 22 189|Q2_bounds_climb12.txt|Q2_rank10_19_19_from50.txt Q2_rank9_from20.txt
r12-22-23-t189-from-G1|1|14|12 22 23 189|Q2_bounds_climb12.txt|Q2_rank10_19_19_from50.txt Q2_rank9_from20.txt
X
}
jobs | nice -n 19 xargs -P "$1" -d '\n' -I{} bash -c 'IFS="|" read -r name g1 parts part args table lists <<< "$1"; f=Q2_fixed/$name; tail -n 1 $f.txt 2>/dev/null | grep -q ^end && exit 0
  export Q_PART=$part Q_PARTS=$parts; [ $g1 = 1 ] && export Q_FROM_G1=1; timeout 2h ./Q2_bin/Q2_extend $args $table $lists > $f.txt 2> $f.log' _ {}
for n in $(ls Q2_fixed | grep '^r.*-p0.txt$' | sed 's/-p0.txt//'); do echo "$n: $(cat Q2_fixed/$n-p*.txt | grep -c '^end') parts finished, $(cat Q2_fixed/$n-p*.txt | grep -vc '^end') graphs found; $(grep -h cores Q2_fixed/$n-p0.log)"; done > Q2_fixed_runs.txt; echo finished >> Q2_fixed_runs.txt
