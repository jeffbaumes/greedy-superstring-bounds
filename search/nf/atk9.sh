cd /home/jeff/code/superstring/search/nf; rm -rf atk9d; mkdir atk9d
printf '%s\n' ABBDB ABCBB ABABBB ABABB ABBB AABABB BBDD AABAB ABB A2B2B2 ABBABB ABABDD AxBxB ABBu AABABBB ABBDDB BBBDD ABBCB ABxBB AABBB ABABAB ABDBD ABBDD A2BB AABB ABCB ABCBAB AABCB > h9.lst
awk '{print NR, $1}' h9.lst | xargs -P4 -L1 sh -c 'echo $1 | DUMPO=atk9d/$0.db MODE=2 ./nf9 110 $((7000+$0)) 1 5 /dev/null 99' > atk9.txt
awk '{print NR+100, $1}' h9.lst | head -12 | xargs -P4 -L1 sh -c 'echo $1 | DUMPO=atk9d/$0.db MODE=0 OPENW=0.3 ./nf9 100 $((9000+$0)) 1 5 /dev/null 99' > atk9b.txt
