# writes the braid words of the unknot, trefoil, Hopf, T(4,4), T(3,6), T(5,10), T(8,8) in "n len letters" form
tw(){ n=$1;k=$2;w="";for a in $(seq $k);do for i in $(seq $((n-1)));do w="$w $i";done;done;echo "$n $(((n-1)*k))$w";}
echo "2 1 1"; tw 2 3; tw 2 2; tw 4 4; tw 3 6; tw 5 10; tw 8 8
