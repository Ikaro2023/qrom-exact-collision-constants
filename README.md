# Explicit Quantum Collision-Finding Constants in the Standard Bitstring XOR-QROM

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24871559.svg)](https://doi.org/10.5281/zenodo.24871559)
[![Lean 4](https://img.shields.io/badge/Lean-v4.16.0-blue.svg)](https://lean-lang.org/)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen.svg)](#verification--axiom-policy)
[![Forbidden Tokens](https://img.shields.io/badge/Forbidden%20Tokens-0%20%2F%2043%20Modules-brightgreen.svg)](#verification--axiom-policy)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](#license)

A self-contained, machine-checked **Lean 4** formalization (`leanprover/lean4:v4.16.0`, Mathlib `a6276f4c6097`) and accompanying LaTeX monograph (`paper.tex`) by **Robert Kadlec** (Masaryk University, Brno, Czech Republic; ORCID `0009-0003-9245-8130`) establishing explicit non-asymptotic and asymptotic constants for quantum collision finding in the **literal standard bitstring XOR-QROM** (`execStdBitstringXorQROM`, $|x\rangle|y\rangle \mapsto |x\rangle|y \oplus H(x)\rangle$ with $H : X \to \{0,1\}^n$ uniform random).

---

## Headline Formally Verified Results (Release v22.1)

All Lean-tagged theorems below are proved using **exclusively standard Lean 4 axioms** (`[propext, Classical.choice, Quot.sound]`), with **0** logical escapes (`sorry`, `admit`, `sorryAx`, `native_decide`, `ofReduceBool`, `trustCompiler`, `debug.skipKernelTC`, `unsafe`, `implemented_by`, `extern`, custom `axiom`) and **0** `maxHeartbeats`/`maxRecDepth` overrides across **all 43 registered top-level modules (+ 13 transitive helper modules = 56 `.lean` files, 57,676 lines)**.

| Result | Exact Formal Statement (Literal `execStdBitstringXorQROM`) | Exact Constant / Value | Verification Tier & Lean 4 Symbol |
| :--- | :--- | :--- | :--- |
| **Universal All-$T$ Upper Bound ($< 0.342$)** | $2^n P_{\mathrm{comp}}(T) \le c_{\mathrm{all}} T^3 + 2^{30} T^2$, and $P_{\mathrm{find}}(T) \le \bigl(\sqrt{(c_{\mathrm{all}} T^3 + 2^{30} T^2)/2^n} + \sqrt{2/2^n}\bigr)^2$ | $c_{\mathrm{all}} = \frac{40}{117\lambda^3} = \frac{29730794415063040}{86939303191301853} = 0.34197185\ldots < \frac{171}{500}$ ($\lambda = \frac{212973}{212992}$) | **Lean E2E** (Mod. 39b): `unconditional_std_bitstring_xor_qrom_all_T_lt_342` |
| **Zero-$O(T^2)$ All-$T$ Curve ($0.34465$)** | $P_{\mathrm{find}}(T) \le \bigl(\sqrt{(6893/20000)\,T^3/2^n} + \sqrt{2/2^n}\bigr)^2$ | $\frac{6893}{20000} = 0.344650$ (sharp $\sqrt{2}$ query-free readout) | **Lean E2E** (Mod. 30, 38): `unconditional_std_bitstring_xor_qrom_6893_20000_sharp_readout` |
| **Deep Regime 2 Breaks $40/117$ ($< 0.339$)** | $2^n P_{\mathrm{comp}}(T) \le c_{\mathrm{deep}} T^3 + 2^{30} T^2 + 144(2^n-1)T^3\bigl(\frac{4981}{5000}\bigr)^{\lfloor T/4000\rfloor}$ | $c_{\mathrm{deep}} = \frac{618700761229131776}{1825725367017338913} = 0.33887942\ldots < \frac{339}{1000} < \frac{40}{117}$ | **Lean E2E** (Mod. 39b): `unconditional_std_bitstring_xor_qrom_deep_regime2_lt_339` |
| **256-Bit Random Oracle: Every $T \le 2^{64}$** | At $n = 256$, EVERY $T \le 2^{64}$ (two-branch: all-$T$ on $T \le 2^{63}$, Deep R2 on $T > 2^{63}$): $P_{\mathrm{find}}(T) \le \frac{338885/1000000}{2^{64}}$ | $< \frac{0.338885}{2^{64}} < \frac{0.339}{2^{64}} < \frac{40/117}{2^{64}}$ (idealized QROM model of SHA-256) | **Lean E2E** (Mod. 39b): `concrete_256bit_qrom_2pow64_security_lt_339` |
| **256-Bit Random Oracle: Pure Cubic $\forall T \ge 2^{44}$** | At $n = 256$, EVERY $T \ge 2^{44}$ (all $O(T^2)$, tail, and $\sqrt{2}$ readout terms absorbed): $P_{\mathrm{find}}(T) \le \frac{339}{1000}\frac{T^3}{2^{256}}$ | Pure cubic $\frac{339}{1000} = 0.339 < \frac{40}{117}$ (zero lower-order terms!) | **Lean E2E** (Mod. 41): `concrete_256bit_qrom_pure_cubic_lt_339` |
| **Best-of-Three Regimes Bound** | Simultaneous $\min$ of zero-$O(T^2)$ ($0.34465$), universal all-$T$ ($< 0.342$), and Deep Regime 2 ($< 0.339$) for all $n, T \ge 0$ | Tightest across all budgets ($T < 2^{37.4}$ vs $T \ge 2^{37.4}$ at $n = 256$) | **Lean E2E** (Mod. 41): `unconditional_std_bitstring_xor_qrom_best_of_three` |
| **Exact Sharp Query-Free Readout** | $\sqrt{P_{\mathrm{find}}(\mathrm{out}, \psi)} \le \sqrt{P_{\mathrm{comp}}(\psi)} + \sqrt{2 / \lvert Y\rvert}$ | Exact constant $\sqrt{2}$ with **0 extra queries** (upgrades $\sqrt{12}$; matches Zhandry Lemma 5 without $+2$ queries) | **Lean E2E** (Mod. 38): `stdCollisionFindProb_sqrt_le_sqrt2` |
| **Exact Finite-$M$ Sign-Sensitive 4×4 Schur** | Retains exact hyperplane cancellation $r_+ - r_-$ at every finite $M = 2^n$ ($2r < M$) | $\bigl(\frac{r_+-r_-}{M\Delta V}\bigr)^2 \le \bigl(b - f' - \frac{r}{M\Delta V}\bigr)\bigl(f - b' - \frac{r}{M\Delta V}\bigr)$ | **Lean Finite-$M$** (Mod. 38): `physical_one_query_fixed_of_sign_sensitive_schur` |
| **Exact Scalar DRO Infimum** | Universal continuous free-$(F,V)$ scalar DRO infimum equals $2\times$ co-moving DDRA | $\frac{40}{117} = 0.34188034\ldots = 2 \cdot \frac{20}{117}$ | **Lean Exact** (Mod. 33): `scalar_dro_infimum_eq_twice_comoving_ddra` |
| **$\theta = 3/4$ Local Certificates & Variational Bracket** | Lean local polynomial/pointwise certificates + analytic continuous piecewise-smooth bracket | Outwardly rounded $[0.334821, 0.338516]$ from $\bigl(\frac{37032827}{64000000}\bigr)^2$ and $\frac{483744640055}{1429016150016}$ | **Lean Local Cert. + Analytic Bridge** (Mod. 40): `theta75_variational_upper_bound`, `theta75_variational_pointwise_lb_and_bracket` |
| **Explicit Standard-Model Lower Bounds** | Beats BHT ($4/27$) & subspace ($8/27$) via Coset Stack, literal $T=3$, literal $T=5$ | $C_{\mathrm{stack}}^* = 0.324267$, $T=3$: $> 8/27$, $T=5$: $P_{\mathrm{find}} \to 34/2^n$, $Y^*(5) \ge 36 - 4\sqrt{17}$ | **Lean E2E** (Mod. 24, 34, 35, 37, 40): `unconditional_literal_T3_all_n_ge_10_beats_8_27_and_3_10`, `unconditional_literal_T5_comp_approaches_36_sub_4sqrt17` |
| **$T=5$ $V_6$ Gram-Matrix Obstruction** | $1^\top(I_6 - g^2 G_A)1 = 6(2 - 4\sqrt{3})/9 < -3 < 0$ ($g = (2+\sqrt{3})/(3\sqrt{2})$) | Obstructs any lossless multi-branch merge ansatz (regardless of workspace size) | **Lean Algebraic + Analytic Bridge** (Mod. 40): `T5_V6_lossless_merge_gram_obstruction` |
| **Exact $L^2$-vs-$L^1$ Deficit & Regime-1 Linear Hyperplanes** | Exact pair-sum deficit identity $\ge 0$ & $r < n \Rightarrow \exists c \ne 0$ with all $\chi_c(v_i) = 1$ | Structural barriers behind $[C_{\mathrm{stack}}^*, c_{\mathrm{all}}]$ and Regime 1 vs Deep Regime 2 | **Lean Algebraic** (Mod. 40, 41): `coset_stack_L2_le_scalar_dro_L1`, `coset_stack_L2_vs_L1_exact_deficit`, `regime1_pure_sign_character_exists` |

---

## Repository & Package Layout

```text
qrom-exact-collision-constants/
├── LICENSE                                # MIT License (Lean 4 modules & verification scripts)
├── LICENSE-CC-BY-4.0.txt                  # CC-BY-4.0 notice (manuscript & documentation)
├── README.md                              # Repository overview & verification guide
├── CITATION.cff                           # Citation File Format metadata
├── lean4_formal/                          # Lean v4.16.0 + Mathlib project (56 .lean files)
│   ├── lean-toolchain                     # Pinned: leanprover/lean4:v4.16.0
│   ├── lakefile.toml                      # Lake project configuration
│   ├── lake-manifest.json                 # Pinned Mathlib commit: a6276f4c6097675b1cf5ebd49b1146b735f38c02
│   ├── QROMExactConstants.lean            # Master import index (43 top-level registered modules)
│   ├── audit_axioms.lean                  # Complete #print axioms audit script (339 unique directives)
│   └── QROMExactConstants/                # All 43 registered + 13 transitive helper Lean 4 files (57,676 lines)
└── publication_package/                   # Archival & submission bundle (Release v22.1)
    ├── paper.tex                          # Self-contained LaTeX preprint / monograph
    ├── paper.pdf                          # Compiled PDF manuscript
    ├── README.md                          # Package guide
    ├── CITATION.cff                       # Citation File Format metadata
    ├── zenodo_metadata.json               # Zenodo archival deposit metadata
    ├── verify_all.py                      # Hardened 6-check automated verification harness
    └── SHA256SUMS.txt                     # Cryptographic SHA-256 release manifest
```

---

## Verification & Axiom Policy

To independently reproduce the full Lean 4 build, pure-axiom audit, traceability cross-check, exact rational arithmetic check, and 0-forbidden-token verification (requires Lean `v4.16.0` via `elan` and Python 3.10+):

```bash
python publication_package/verify_all.py
```

Pass `--write-manifest` to regenerate `publication_package/SHA256SUMS.txt`. The harness automatically enforces six guarantees (verified output on Release v22.1):
1. Enumerates all **43 registered top-level modules** (+ 13 transitive helper modules = **56 `.lean` files**) and records exact `lean-toolchain` (`leanprover/lean4:v4.16.0`) and Mathlib commit (`a6276f4c6097`).
2. Strips Lean comments/strings and scans **57,676 lines** across all **56 `.lean` files** for **0** occurrences of logical escapes (`sorry`, `admit`, `sorryAx`, `native_decide`, `ofReduceBool`, `trustCompiler`, `debug.skipKernelTC`, `unsafe`, `implemented_by`, `extern`, custom `axiom`) and **0** build-hygiene overrides (`maxHeartbeats`, `maxRecDepth`).
3. Builds `lake build QROMExactConstants` cleanly with exit code `0`.
4. Executes `lake env lean audit_axioms.lean` and enforces a strict 1-to-1 match confirming all **339/339 (100%)** unique audited theorem directives depend exclusively on `[propext, Classical.choice, Quot.sound]` (or no axioms), with zero stray output.
5. Cross-checks that **21/21 (100%)** Lean theorem symbols listed in `paper.tex`'s traceability table (`Table 2`) belong to the pure-axiom audited set.
6. Independently recomputes `lam78`, `f(lam78)`, `cAll342`, `cDeep339`, and the $\theta = 3/4$ rational endpoints in exact Python `fractions.Fraction` arithmetic.

---

## Verification-Tier Discipline & Open Problems

We strictly distinguish verification tiers across `paper.tex` and this repository:
- **Lean E2E / Lean Finite-$M$ / Lean Exact / Lean Algebraic:** Directly proved in Lean 4 on `execStdBitstringXorQROM`, `singleSlotPotReal`, or exact matrix/rational identities.
- **Lean Local Cert. + Analytic Bridge:** Local algebraic certificates (`R75`, `J75`, pointwise Schur inequality; `I_6 - g^2 G_A` negativity) are proved in Lean 4; global variational integration and the lossless multi-branch merge Gram argument are analytic consequences stated separately in `paper.tex`.
- **Paper-Only:** The 1-query asymptotic $\sqrt{2}$ readout sharpness witness ($n \ge 1$) in Remark 3.2.
- **Genuinely open frontiers:**
  1. Narrowing the universal asymptotic interval $C^* \in [C_{\mathrm{stack}}^* = 0.324267,\; c_{\mathrm{all}} = 0.341972]$ (Regime 1 + Regime 2) — Module 40 proves no 1-slot angular cap $|\xi| < 1$ suffices in Regime 1 ($r < n$).
  2. Computing the exact unrestricted 5-query compressed optimum $Y^*(5) \in [36 - 4\sqrt{17} \approx 19.5076,\; 751351589/25000000 \approx 30.05406]$.
  3. Determining the exact continuous $\theta = 3/4$ variational infimum $C_{\mathrm{scalar}}(3/4) \in [0.334821, 0.338516]$ (deciding $0.335$).

---

## Author & License

- **Author:** Robert Kadlec, Masaryk University, Brno, Czech Republic (`kadlecr@mail.muni.cz`, ORCID `0009-0003-9245-8130`)
- **License:** MIT License for all Lean 4 formalizations and verification code; CC-BY-4.0 for the manuscript (`paper.tex`/`paper.pdf`) and documentation.
