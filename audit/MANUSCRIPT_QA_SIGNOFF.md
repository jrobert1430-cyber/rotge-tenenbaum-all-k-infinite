# Manuscript QA Signoff Report — DOI-83 (JNT Manuscript)

- **Target Manuscript:** `/home/jrob1/projects/rotge-tenenbaum-all-k-infinite/paper/main.tex` & `main.pdf` (`13` pages, A4)
- **Baseline Audit:** `/home/jrob1/projects/rotge-tenenbaum-all-k-infinite/audit/BLIND_CRITIC_AUDIT.md`
- **QA Date:** 2026-12-11
- **Reviewer Role:** Academic Exposition Studio Dual-Critic QA Referee (read-only over manuscript & code)
- **Verdict:** **`NEEDS_FIX`** (`0` P0 blockers, `2` P1 fixes required before JNT submission, `3` P2 visual/style polish items)

---

## 1. Check Summary

| QA Dimension | Status | Notes |
|---|---|---|
| **Rule 6 Prose & Voice Hygiene** | **PASS** | `0` stray `!` in prose; `0` banned cheerleading words; `0` internal workflow jargon (`DOI-59`, `DOI-83`, `Hop 2`, `PR #8687`); `0` unresolved `??` or `[?]` in `pdftotext`; `0` LaTeX log warnings or overfull boxes. |
| **Mathematical Rigor & Arithmetic** | **PASS (1 P1 notation slip)** | All displayed factorizations, matrix products ($M_0, M_{\mathrm{rec}}$), half-surface areas, reduced reciprocal sum ($115{,}931 / 250{,}341{,}630$), $N_3 \bmod 6521 = 6286$, AM–GM bounds, Case 1b ratios ($r_1 = 1\dots 9$), Case 2a 27-digit inequality, Case 2b ratio ($3.0434$), and volume ratios ($7.87\times 10^8$, $7.27\times 10^{11}$) independently verified in Python (`0` discrepancies). One undefined symbol `$\HS(B_1)$` on `main.tex:200` (P1-2). |
| **Audit Guardrail Closure (`BLIND_CRITIC_AUDIT.md`)** | **PASS** | All P1/P2 guardrails closed: homothetic vs. primitive scope separated (Abstract, Remark 1.4, Open Problem 5.2); Lean `>= 2` vs. strict-inequality exact multiplicity `2` distinguished (L114, Corollary 3.2, Proposition 4.2(2), L558); exact $k=3,4$-only boundary on $(N_3, 6521)$ and bracket $10^8 < n_{\min}(3) \le 278{,}129{,}550{,}930$ stated clearly (L157–161, Remark 3.3); unverified GitHub PR omitted. |
| **Visual PDF Spot-Check (`pp. 1, 4, 5, 6, 8, 10, 11`)** | **NEEDS_FIX (1 P1)** | Pages 1, 4, 8, 10 render cleanly with publication-grade typography. **Page 6 (Table 1)** has a concrete column-collision bug caused by `\newline` inside non-paragraph `c`/`r` columns (P1-1). |

---

## 2. Findings

### P0 — Blocking Mathematical / Soundness Defects
*None.* All theorems, lemmas, proofs, numerical identities, and scope boundaries are mathematically sound and faithful to the kernel-checked Lean 4.36.0 proofs and Python verifiers.

### P1 — Required Fixes Before JNT Submission
1. **P1-1 (Table 1 text collision due to `\newline` in non-paragraph `c`/`r` columns — `paper/main.tex:315–323`, PDF p. 6):**
   - **Defect:** Table 1 uses `\begin{tabularx}{\textwidth}{@{}l >{\raggedright\arraybackslash}X c r@{}}` and inserts `\newline` in columns 3 (`c`) and 4 (`r`). Because `c` and `r` are LR (non-paragraph) columns, LaTeX suppresses line breaks:
     - Column 3 (`\tau(n)` / Boxes) prints both numbers side-by-side without a separator (`384  2,188`, `768  27,563`, `576  4,376`, `1,152  68,779`).
     - Column 4 (`Min HS & Gap`) **collides with zero whitespace** in row 4 (`1,118,030,053,591(+144,896,620, +0.013%)`) and renders awkward stretched horizontal gaps in rows 1–3.
   - **Fix:** Wrap each two-line cell in columns 3 and 4 in a stacked `\begin{tabular}[t]{@{}c@{}}...\end{tabular}` / `\begin{tabular}[t]{@{}r@{}}...\end{tabular}` (or use `\makecell`), or convert columns 3 and 4 to fixed-width ragged/centered paragraph columns.
2. **P1-2 (Undefined symbol `$B_1$` in Section 2.1 — `paper/main.tex:200`, PDF p. 4):**
   - **Defect:** Line 200 writes `giving $\HS(B_1)/(3 n_0^{2/3}) \approx 1.014471$`, but `$B_1$` is never defined anywhere in `main.tex` (Theorem 1.2 and Lemma 2.1 denote the base $k=3$ minimal boxes for $n_0$ by $C_1(3)$ and $C_2(3)$, with half-surface $S_3$). This violates single-symbol-per-object consistency (Rule 6).
   - **Fix:** Replace `$\HS(B_1)/(3 n_0^{2/3})$` with `$S_3/(3 n_0^{2/3})$` (or `$\HS(C_1(3))/(3 n_0^{2/3})$`).

### P2 — Minor Visual & Formatting Polish (Optional)
1. **P2-1 (Figure 1 footer line wrap — `paper/main.tex:221`, PDF p. 5):** The bottom caption strip inside the box breaks mid-phrase (`Runner-up among` / `4,376 boxes: +22,220`). Putting the three summary clauses on a clean line break or tightening horizontal padding will center both lines cleanly.
2. **P2-2 (Table 3 caption spacing & tight `\code` gap — `paper/main.tex:540, 548`, PDF p. 11):** Justifying the caption around long monospace tokens (`ELAN_TOOLCHAIN=...`, `RotgeTenenbaumAllKInfinite.lean`) creates visibly stretched word spacing on lines 1 and 3; in row 1, `\neg\,\text{\code{UniqueMinBoxInDim}}\,k` leaves a very tight gap before `k` (use `\ ` or `\;`).
3. **P2-3 (Comma consistency in Table 1 — `paper/main.tex:319–322`):** Box edge lengths inside Table 1 omit thousands separators (`4776809`, `5555`), whereas Theorems 1.2 and 1.5 format them with `{,}` (`4{,}776{,}809`, `5{,}555`).

---

## 3. Signoff Gate
Once **P1-1** (Table 1 stacked cells) and **P1-2** (`B_1` $\to$ `S_3` or `C_1(3)`) are fixed and `main.pdf` page 6 is visually re-verified, the JNT manuscript is ready for **`PASS`** signoff.

---

## Post-Fix Verification Addendum (`2026-12-10`)

- **P1-1 (Table 1 stacked LR columns):** Resolved by converting Columns 3 and 4 to stacked `\begin{tabular}[t]` cells and normalizing thousands separators across all four rows; visually verified on rendered Page 6 (`doi83_p6-06.png`).
- **P1-2 (Undefined symbol `$B_1$`):** Resolved by replacing `\HS(B_1)` with `S_3` (`paper/main.tex`).
- **Final Rebuild:** `latexmk -pdf` exited `0`, `13` pages, `0` errors, `0` warnings, `0` overfull `\hbox`es.
- **Updated Verdict:** **`PASS`** (`0` P0, `0` P1).
