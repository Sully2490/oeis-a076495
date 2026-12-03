#!/bin/bash
# usage: run_job.sh TAG UEXP KMAX c1,c2,...   (env UFULL optional; N_CPU default 2 = max(1,nproc//3))
# Uses UNMODIFIED driver + unmodified sigma_linear_eq.sage ver. 20261029 (sha256 9a1be725...). Logs here.
W=${W:-$(cd "$(dirname "$0")" && pwd)}   # this directory (a2530/) by default
D=${D:-./sage-run/a076495-ext-1001-2000}   # path to the unmodified extension driver directory
TAG=$1; export UEXP=$2; export KMAX=$3; CL=$4
export N_CPU=${N_CPU:-2}
export CALIB_CAPTURE=$W/logs/.cap_${TAG}.txt
echo "START $(date '+%F %T %Z') shard=$TAG UEXP=$UEXP KMAX=$KMAX UFULL=${UFULL:-} N_CPU=$N_CPU cs=$CL"
${SAGE_RUNNER:-./sage-run/run_sage_20261029.sh} $D/driver/ext_driver.sage $CL
echo "END $(date '+%F %T %Z') rc=$?"
