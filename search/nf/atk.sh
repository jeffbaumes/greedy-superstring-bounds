cd /home/jeff/code/superstring/search/nf
rm -f atk2.txt atk3.txt atk.db
printf '%s\n' ABABB ABABB AABABB AABABB ABBB BBDD ABBBB ABBABB ABABBB AABBB ABABAB ABBDB ABDBD ABDDBB ABBDDB ABABDD ABxBB AxBBB ABBxB AxBxB ABBu B2B2A2B2 A2B2A2B2B2 A2B2B2B2 ABB2 ABB2B AB2B2 A2BBB A3BB ABABABB ABBABBB AABABBB BBBDD ABBBDD ABCBB ABBCB > hA.lst
xargs -P4 -I{} sh -c 'echo {} | DUMPO=atk.db MODE=2 ./nf8 150 $(shuf -i 1-99999 -n1) 1 5 /dev/null 99' < hA.lst > atk2.txt
head -16 hA.lst | xargs -P4 -I{} sh -c 'echo {} | DUMPO=atk.db MODE=3 ./nf8 110 $(shuf -i 1-99999 -n1) 1 5 /dev/null 99' > atk3.txt
