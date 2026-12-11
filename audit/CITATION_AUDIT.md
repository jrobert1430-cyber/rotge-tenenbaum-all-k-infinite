# Citation Audit Report — DOI-83 (Rotgé & Tenenbaum Integral Boxes)

- **Manuscript Audited:** `paper/main.pdf` (13 pages, compiled `2026-12-10`)
- **Tooling:** `citation-checker` (`check_existence.py` against CrossRef + OpenAlex, schema-validated `extraction.json` + `verification.json`) + independent web verification
- **Total References:** `12` (`12 / 12` real and verified; `0` fabricated or major mismatches)

| Ref ID | BibTeX Key | Citation Summary | CrossRef / OpenAlex Status | Notes |
|---|---|---|---|---|
| `ref-1` | `dekoninck2020middle` | De Koninck & Razafindrasoanaivolala (2020), *Ann. Univ. Sci. Budapest. Sect. Comput.* 50, 113–126 | **CORRECT** (`W4409894874`, `10.71352/ac.50.113`) | Exact match across all fields |
| `ref-2` | `demoura2021lean4` | de Moura & Ullrich (2021), *CADE 28*, LNCS 12699, 625–635 | **CORRECT** (`W3178506813`, `10.1007/978-3-030-79876-5_37`) | Exact match across all fields |
| `ref-3` | `erdos1979propinquity` | Erdős & Hall (1979), *Bull. London Math. Soc.* 11(3), 304–307 | **CORRECT** (`W2062200881`, `10.1112/blms/11.3.304`) | Exact match across all fields |
| `ref-4` | `erdos1981structure` | Erdős & Tenenbaum (1981), *Ann. Inst. Fourier* 31(1), 17–37 | **CORRECT** (`W2318699950`, `10.5802/aif.815`) | Exact match across all fields |
| `ref-5` | `erdos1983diviseurs` | Erdős & Tenenbaum (1983), *Bull. Soc. Math. France* 111, 125–145 | **VERIFIED** (`W2585629010`, `10.24033/bsmf.1981`) | Exact DOI/title/authors/year/pages match; OpenAlex catalog lists legacy volume `79` instead of `111` (Numdam Tome 111 confirmed) |
| `ref-6` | `ford2008distribution` | Ford (2008), *Ann. of Math.* (2) 168(2), 367–433 | **CORRECT** (`W2159774990`, `10.4007/annals.2008.168.367`) | Exact match across all fields |
| `ref-7` | `hall1988divisors` | Hall & Tenenbaum (1988), *Divisors*, CUP, ISBN `978-0-521-34056-4` | **VERIFIED (Monograph)** | Book skipped by article API; ISBN & DOI `10.1017/CBO9780511566004` confirmed |
| `ref-8` | `hooley1979new` | Hooley (1979), *Proc. London Math. Soc.* (3) 38(1), 115–151 | **CORRECT** (`W1981136008`, `10.1112/plms/s3-38.1.115`) | Exact match across all fields |
| `ref-9` | `rotge2026integral` | Rotgé & Tenenbaum (2026), *J. Number Theory* 289, 85–95 (`arXiv:2602.02349`) | **CORRECT** (`W7164533670`, `10.1016/j.jnt.2026.05.006`) | Exact match across all fields (target paper) |
| `ref-10` | `tenenbaum1976deux` | Tenenbaum (1976), *J. London Math. Soc.* (2) 14(3), 521–526 | **CORRECT** (`W2019387672`, `10.1112/jlms/s2-14.3.521`) | Exact match across all fields |
| `ref-11` | `tenenbaum1984probabilite` | Tenenbaum (1984), *Compositio Math.* 51(2), 243–263 | **VERIFIED** (`W2744169115`) | Exact title/author/year/vol 51/pages 243–263 match; OpenAlex records Numdam repository as journal field |
| `ref-12` | `tenenbaum2015introduction` | Tenenbaum (2015), *Intro. Analytic & Probabilistic Number Theory*, 3rd ed., AMS | **VERIFIED (Monograph)** | Book skipped by article API; GSM Vol. 163, ISBN `978-0-8218-9854-3` confirmed |

## Verdict
**PASS (`12 / 12` verified, `0` fabricated, `0` unresolved errors).** Ready for *Journal of Number Theory* submission (subject only to final journal template formatting if Elsarticle class is requested at upload).
