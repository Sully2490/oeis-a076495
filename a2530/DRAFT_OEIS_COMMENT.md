# DRAFT — A076495 %C comment for a(2530)

Not submitted. Held until pending drafts #44–#47 on A076495 are approved.
Author line uses the real name `_Sean Edward Sullivan_`.

## Comment line (single `%C` line, to be appended after the existing comments)
```
a(2530) = 147573930848551960576 = 2^33*17179866653 (minimality for x <= 147573930848551960576 obtained with the software by Alekseyev (2026)). - _Sean Edward Sullivan_, <date of submission>
```

Optional Discussion note for the editor box:
```
sigma(2^33*17179866653) = (2^34-1)*(2^34-2530) = 2x+2530, 17179866653 = 2^34-2531 is prime. Exhaustive search with Max Alekseyev's unmodified sigma_linear_eq.sage ver. 20261029 (arXiv:2601.17832), k = 1..12 (sigma(x) = k*x + 2530), x <= 147573930848551960576: the only solution is x itself. Same family 2^(j-1)*(2^j-(c+1)) as a(898) and a(1510). a(2518) is still open, so the b-file cannot be extended past n = 2517. Logs: https://github.com/Sully2490/oeis-a076495/tree/main/a2530
```

Do not put a(2530) in DATA or the b-file (a(2518) is unresolved; the b-file must be contiguous).

## State of the entry at drafting time (2026-12-03 ~05:00 ET)
* Published revision #43 (Dec 02 2026). Pending drafts on the same entry: #44/#45 Sean Edward Sullivan (a(5) > 10^40, proposed 04:16:42 ET) and #46/#47 Michel Marcus (Pomerance link http→https, proposed 04:22:03 ET). Live b-file n = 1..2517.
* The `%C` comment is held so as not to add a further change to that shared draft while it is under review.
* Courtesy: Jeff Sponaugle's b-file stops at 2517, so he may be working on 2518 and later terms. Consider telling him before posting.
