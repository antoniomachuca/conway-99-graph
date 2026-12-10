#!/usr/bin/env bash
while true; do
  printf "%s used_mb=%s swap_mb=%s nlean=%s\n" "$(date -u +%FT%TZ)" "$(free -m | awk "/Mem:/{print \$3}")" "$(free -m | awk "/Swap:/{print \$3}")" "$(pgrep -c -x lean)"
  sleep 30
done
