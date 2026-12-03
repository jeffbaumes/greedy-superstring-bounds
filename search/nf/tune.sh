t(){ echo "$1 its=$2 T=$3 ex=$4 | $(echo $1 | ./nf2 70 9 $2 $4 /dev/null 2.39 $3)"; }
(t ABB 20000 0.06 5)& (t ABB 200000 0.06 5)& (t ABB 50000 0.03 5)& (t ABB 50000 0.1 5)& wait
(t ABB 200000 0.03 7)& (t ABB 200000 0.1 5)& (t A2B2B2 200000 0.06 5)& (t A2B2B2 200000 0.1 5)& wait
(t AABAB 200000 0.06 4)& (t AABAB 200000 0.06 2)& (t AABAB 200000 0.04 2)& (t AABAB 500000 0.06 2)& wait
