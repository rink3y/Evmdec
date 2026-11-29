#!/bin/sh
BIN=${BIN:-target/release/evmdec}
# The program carries no names of its own. The numbers of a run are those of the
# list the tests use, unless another index is named.
export EVMDEC_SIGS="${EVMDEC_SIGS:-$(dirname "$0")/../testdata/signatures.txt}"
DIR=${DIR:-testdata/mainnet}
RUNS=${RUNS:-8}
printf "%-22s %7s %7s %6s %6s %6s %9s %9s %8s %7s %6s %4s\n" contract blocks runs agree mism incon blk_ver instr_ver pct steps calls off
tb=0; tr=0; ta=0; tm=0; ti=0; tbv=0; tiv=0; tit=0; tws=0; twc=0; two=0
for f in "$DIR"/*.hex; do
  name=$(basename "$f" .hex)
  out=$("$BIN" verify "$f" --runs "$RUNS" --json)
  g() { printf "%s" "$out" | python3 -c "import json,sys; print(json.load(sys.stdin)['$1'])"; }
  b=$(g blocks); r=$(g runs); a=$(g agree); m=$(g mismatch); i=$(g inconclusive); bv=$(g blocks_verified); iv=$(g instructions_verified); it=$(g instructions_total)
  pct=$(python3 -c "print(f'{100*$iv/max(1,$it):.2f}')")
  # The graph walked beside whole runs: the steps and calls checked, and those found off it.
  w() { printf "%s" "$out" | python3 -c "import json,sys; w=json.load(sys.stdin)['walk']; print($1)"; }
  ws=$(w "w['steps']"); wc=$(w "w['calls']"); wo=$(w "len(w['off'])")
  printf "%-22s %7s %7s %6s %6s %6s %9s %9s %8s %7s %6s %4s\n" "$name" "$b" "$r" "$a" "$m" "$i" "$bv/$b" "$iv/$it" "$pct" "$ws" "$wc" "$wo"
  tws=$((tws+ws)); twc=$((twc+wc)); two=$((two+wo))
  tb=$((tb+b)); tr=$((tr+r)); ta=$((ta+a)); tm=$((tm+m)); ti=$((ti+i)); tbv=$((tbv+bv)); tiv=$((tiv+iv)); tit=$((tit+it))
done
pct=$(python3 -c "print(f'{100*$tiv/max(1,$tit):.3f}')")
printf "%-22s %7s %7s %6s %6s %6s %9s %9s %8s %7s %6s %4s\n" TOTAL "$tb" "$tr" "$ta" "$tm" "$ti" "$tbv/$tb" "$tiv/$tit" "$pct" "$tws" "$twc" "$two"
if [ "$tb" -eq 0 ] || [ "$tm" -ne 0 ] || [ "$two" -ne 0 ] || [ $((tiv * 1000)) -lt $((tit * ${MIN_PERMILLE:-985})) ]; then
  echo "FAIL no blocks checked, a mismatch, a run off the graph, or under ${MIN_PERMILLE:-985} per mille of instructions verified"
  exit 1
fi
