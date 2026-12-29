# Run inside the folder programs, after compiling M5_test. Two programs run at a time; each stops after the given number of seconds, so the counts vary.
one(){ ./M5_test $1 $2 $3 $4 M5_links_$1.txt > M5_test_$1.new; }
(one mont 150 11 45; one alg 200 12 60; one braid 90 13 60) &
(one rand 200 14 60; one wh 120 15 80; one bing 120 16 90) &
wait
