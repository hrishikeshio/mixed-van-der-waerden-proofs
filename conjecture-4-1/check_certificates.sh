#!/bin/sh
# Fetch the original proof certificates and verifier, check their digests, and replay.
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"

archive=${CERTIFICATE_BASE:-https://raw.githubusercontent.com/HBreitkreutz/open-math-agents/72d259dc526d90fc2468217c22f93bedc6dd236d/research/erdos142/mixed-composite}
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
python3 -u verify.py 13 19 23
python3 -u verify_sparse.py --checker "$work/drat-trim" 31 37 43 47
