#!/bin/sh
# Generic TLC runner with checkpoint recovery.
# Usage:  HEAP=24g ./run_tlc.sh configs/core2op_3agents_2ops.cfg HolonicAgentObservabilityV3
# Env:    HEAP (default 8g)   WORKERS (default auto = all cores)
#         CKPT minutes between checkpoints (default 10)
#         JAR  (default ./tla2tools.jar)   WORK (default ./run_<cfgname>)
# Run from the pack's model/ folder. Safe to stop and re-run: it resumes from the newest checkpoint.
CFG="${1:?config file}"; SPEC="${2:?module name, e.g. HolonicAgentObservabilityV3}"
CKPT="${CKPT:-10}"; HEAP="${HEAP:-8g}"; WORKERS="${WORKERS:-auto}"; JAR="${JAR:-$(pwd)/../tla2tools.jar}"
NAME=$(basename "$CFG" .cfg); WORK="${WORK:-$(pwd)/run_${NAME}}"
mkdir -p "$WORK/meta"; LOG="$WORK/log.txt"
CP=$(ls -d "$WORK"/meta/*/ 2>/dev/null | tail -1)
# copy spec and config next to each other so TLC finds the module
cp "$SPEC.tla" "$CFG" "$WORK"/ 2>/dev/null
cd "$WORK" || exit 1
CFGB=$(basename "$CFG")
if [ -n "$CP" ] && [ -f "$CP/vars.chkpt" ] ; then
  echo "RECOVERING from $CP at $(date)" >> "$LOG"
  exec java -Xmx"$HEAP" -XX:+UseParallelGC -cp "$JAR" tlc2.TLC -workers "$WORKERS" -checkpoint "$CKPT" -metadir "$WORK/meta" -recover "$CP" -config "$CFGB" "$SPEC.tla" >> "$LOG" 2>&1
fi
echo "STARTING fresh at $(date)" >> "$LOG"
exec java -Xmx"$HEAP" -XX:+UseParallelGC -cp "$JAR" tlc2.TLC -workers "$WORKERS" -checkpoint "$CKPT" -metadir "$WORK/meta" -config "$CFGB" "$SPEC.tla" >> "$LOG" 2>&1
