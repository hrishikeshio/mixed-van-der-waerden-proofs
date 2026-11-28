#!/bin/sh
# Fetch the original proof certificates and verifier, check their digests, and replay.
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"

archive=${CERTIFICATE_BASE:-https://raw.githubusercontent.com/Deldor14/open-math-agents/6d79a1ea97e5a731ed89befca74c158718cfe3af/research/erdos142-parity/prime-cases}
checker=${DRAT_TRIM_SOURCE:-https://raw.githubusercontent.com/marijnheule/drat-trim/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c}
while read -r digest name; do
    case "$name" in
        drat-trim.c) url=$checker ;;
        *) url=$archive/$name ;;
    esac
    mkdir -p -- "$(dirname -- "$name")"
    curl --fail --silent --show-error --location --retry 3 "$url" --output "$name"
done < "$here/certificate-sha256.txt"
sha256sum --check "$here/certificate-sha256.txt"
cc -O2 -std=gnu11 drat-trim.c -o drat-trim
python3 -u verify.py --drat-trim "$work/drat-trim" 11 13 17 19 23 29 31 37
