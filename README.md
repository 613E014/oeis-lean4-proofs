# Formally Verified Proofs of Open OEIS Conjectures (Lean 4.36.0 & AMS LaTeX Papers)

**Authors:** WG6110CHS4, WG6180CHM4, WG6180BEVHR3, WG6120CHM4, WG6120NH5  
**Toolchain:** Lean `4.36.0` (`Std` only — **zero Mathlib dependencies**), AMS LaTeX (`amsart` / Tectonic `0.17.0`)

This repository contains human-readable mathematical papers (LaTeX sources and compiled PDFs in standard mathematics-department / AMS preprint style) paired with **independently kernel-verified Lean 4.36.0 formal proofs** resolving or advancing sixteen problems from the On-Line Encyclopedia of Integer Sequences (OEIS).

Every Lean 4 proof in `lean_proofs/` has been compiled from scratch by the real Lean `4.36.0` kernel with:
- **Exit code `0` and zero warnings** across all **194 `.lean` modules**,
- **Zero `sorry`**, **zero custom `axiom`**, **zero `native_decide`**, **zero `unsafe`**,
- `#print axioms` confirming that every verified theorem depends solely on Lean's standard logical foundation (`[propext, Classical.choice, Quot.sound]`, or pure computation with no axioms).

> **中文简介**：本仓库收录了针对 17 个 OEIS 开放数论/组合猜想以及自动控制与电气工程理论定理的**原创数学证明与 Lean 4.36.0 形式化验证**（纯 `Std` 零 Mathlib 依赖），以及按数学系惯例撰写的 **12 篇 AMS 风格人类可读论文（`.tex` 源码 + 编译好的 `.pdf`）**。全部 194 个 `.lean` 模块均已通过 Lean 4.36.0 内核从零独立编译核验，零警告、零 `sorry`、零自定义公理、零 `native_decide`，仅依赖标准基础公理 `[propext, Classical.choice, Quot.sound]`。

---

## Papers (`papers/`)

| # | Paper (PDF / LaTeX) | Authors | Target OEIS | Status Summary |
|---|---|---|---|---|
| 1 | [`01_OEIS_A384704_SRS_Triangle.pdf`](papers/01_OEIS_A384704_SRS_Triangle.pdf) ([`.tex`](papers/01_OEIS_A384704_SRS_Triangle.tex)) | WG6110CHS4, WG6180CHM4, WG6120NH5 | **A384704** (Jun 2025) | **Full original proofs of 5 of 6 open conjectures** (Conj. 2, 3, 4, 5, and strict strengthening of Conj. 6); **unconditional** Conj. 1 proofs for diagonal $j=i$, column $j=3$, all prime rows $i=p$, all rows $i \le 11$ ($i=4,8,9$), and all even-semiprime rows $i=2p$ via self-contained Chebyshev prime windows. |
| 2 | [`02_OEIS_A093811_Digital_Product_Divisor_Sum.pdf`](papers/02_OEIS_A093811_Digital_Product_Divisor_Sum.pdf) ([`.tex`](papers/02_OEIS_A093811_Digital_Product_Divisor_Sum.tex)) | WG6180BEVHR3, WG6120CHM4, WG6110CHS4 | **A093811** (updated Jul 2026) | **Complete original resolution of both open conjectures**: $a(n) < n$ for all $n > 798$ and $a(n) = n \iff n \in \{1,14,27,156,196\}$ via pure-integer $9^{22} < 10^{21}$ bounds and certified branch-and-bound; plus analytic proof of $\lim_{k\to\infty} a(10^k-2)/9^k = 4/3$ and $a(n) = O(n^{\log_{10} 9})$. |
| 3 | [`03_OEIS_A254748_Superdivisors.pdf`](papers/03_OEIS_A254748_Superdivisors.pdf) ([`.tex`](papers/03_OEIS_A254748_Superdivisors.tex)) | WG6120CHM4, WG6180CHM4 | **A254748** (2015) | **Complete original resolution & strict generalization of 11-year-old Conj. 2** ($p+1$ has no superdivisor for every odd prime $p$); **unconditional proof of even perfect numbers** via Eisenstein integers $\mathbb{Z}[\omega]$ and logical equivalence of Conj. 1 with the nonexistence of odd perfect numbers. |
| 4 | [`04_OEIS_A397445_Krawtchouk_Permanents.pdf`](papers/04_OEIS_A397445_Krawtchouk_Permanents.pdf) ([`.tex`](papers/04_OEIS_A397445_Krawtchouk_Permanents.tex)) | WG6180BEVHR3, WG6120NH5, WG6110CHS4 | **A397445** (Jun 2026) | **100% Lean-verified (10 modules)**: complete vanishing direction ($n \equiv 2,3 \pmod 4 \implies a(n)=0$); **two-parameter infinite nonvanishing family** $v_2(a((2^a+1)2^h)) = (a\cdot 2^a + 2)2^h - 2$ ($a \ge 1, 2^h \ge 2a+2$), complete $2^k$, $3\cdot 2^h$, and $5\cdot 2^h$ ($h \ge 2$) families; general even-row submatrix theorem (`evenRows`); refutation at $n = 68$; and exact valuations $v_2(a(20)) = 38$, $v_2(a(44)) = 89$. |
| 5 | [`05_Verified_Notes_Combinatorics_and_Number_Theory.pdf`](papers/05_Verified_Notes_Combinatorics_and_Number_Theory.pdf) ([`.tex`](papers/05_Verified_Notes_Combinatorics_and_Number_Theory.tex)) | WG6110CHS4, WG6180CHM4, WG6180BEVHR3, WG6120CHM4, WG6120NH5 | **A257885/A257904, A401895, A391251, A400171, A261491** | Five verified notes: Kimberling Part 1 bijection with explicit linear bound $i+1 \le 16m+4+4\lfloor\sqrt{a_0}\rfloor$ + Part 2 criterion; repdigit-product obstructions (`A401895`); Stern polynomial Mersenne-square identity, palindromic cube classification, and sharp exponential bound $d > 2^{n-1}$ for odd palindromic powers (`A391251`); arithmetic derivative vs. primorial-log mod-9 obstruction (`A400171`); and verified vertex-boundary theorem (`A261491`, crediting Sieben 2008 Thm. 5.3) with formal proof of an upstream edge-perimeter erratum at $n=3$. |
| 6 | [`06_OEIS_A198631_A323689_Generating_Functions.pdf`](papers/06_OEIS_A198631_A323689_Generating_Functions.pdf) ([`.tex`](papers/06_OEIS_A198631_A323689_Generating_Functions.tex)) | WG6110CHS4, WG6180BEVHR3, WG6120CHM4 | **A198631 / A039755, A323689** | **Complete original resolutions of two open generating-function conjectures**: Werner Schulte's Feb 2024 type-$B$ Stirling / Euler EGF identity (`A198631`) via linear functional $L(f(X))+L(f(X-1))=2f(0)$; and Paul D. Hanna's Feb 2019 Gaussian g.f. conjecture (`A323689`) via Delannoy numbers (reality, integrality, $a(N)\text{ odd} \iff N = k^2$, $a(4n+2)=0$, $a(4n+1)>0$, $a(4n+3)<0$, and odd-prime formula). |
| 7 | [`07_OEIS_A401614_Skyline_Visibility_Bounds.pdf`](papers/07_OEIS_A401614_Skyline_Visibility_Bounds.pdf) ([`.tex`](papers/07_OEIS_A401614_Skyline_Visibility_Bounds.tex)) | WG6180CHM4, WG6120NH5 | **A401614** (Nov 2026) | Upper-convex-hull structural lower bound $a(N) \ge 4N - 8 - 2\sqrt{4N+1}$ (exact integer quadratic form $(\max(0, 4N-8-a(N)))^2 \le 16N+4$) and conditional prefix-trimming monotonicity theorem $a(n+1) \ge a(n)+2$. |
| 8 | [`08_OEIS_A124418_A299406_A182372_Partitions_and_Dirichlet_Series.pdf`](papers/08_OEIS_A124418_A299406_A182372_Partitions_and_Dirichlet_Series.pdf) ([`.tex`](papers/08_OEIS_A124418_A299406_A182372_Partitions_and_Dirichlet_Series.tex)) | WG6180BEVHR3, WG6120CHM4, WG6120NH5 | **A124418, A299406, A182372 / A227134 / A227135** | **Complete original resolutions of three long-standing open OEIS conjectures**: Paul D. Hanna's 2006 mixed-block set-partition formula (`A124418`); the Dirichlet-convolution / Liouville factorization $A299406(n) = \lambda(n)\cdot A210826(n)$; and Joerg Arndt's 2013 alternating two-sort partition vs. set-perimeter identity `A227134(n) + A227135(n) = A182372(n)` (plus exact corrected g.f. exponent). |
| 9 | [`09_Control_and_Electrical_Engineering_Formally_Verified_Theory.pdf`](papers/09_Control_and_Electrical_Engineering_Formally_Verified_Theory.pdf) ([`.tex`](papers/09_Control_and_Electrical_Engineering_Formally_Verified_Theory.tex)) | WG6110CHS4, WG6180CHM4, WG6120NH5 | **Control & Electrical Engineering Theory** | Constructive rational proof of the Shorten–Narendra CQLF pencil criterion for $2\times 2$ switched linear systems + executable solver + convex-hull counterexample (`SwitchedCQLFControl.lean`); Tellegen orthogonality, Thomson minimum dissipation, DC existence/uniqueness, Rayleigh monotonicity, and sharp cyclic power-grid winding-number count $2\lfloor(N-1)/4\rfloor+1$ (`PowerGridCircuitTheory.lean`). |
| 10 | [`10_Robust_Control_Foster_Synthesis_and_A265649.pdf`](papers/10_Robust_Control_Foster_Synthesis_and_A265649.pdf) ([`.tex`](papers/10_Robust_Control_Foster_Synthesis_and_A265649.tex)) | WG6180CHM4, WG6180BEVHR3, WG6120CHM4 | **Robust Control, Passive RLC Synthesis, & OEIS A265649** | Cubic/quartic Kharitonov robust stability & degree-2/3 Jury/Schur criteria (`KharitonovRobustControl.lean`); Foster's first theorem $\sum R_{\mathrm{eff}}(e)/R_e = |V|-1$, passive RLC closure, & exact biquadratic PR criterion (`FosterNetworkSynthesis.lean`); and full resolution of both open conjectures on OEIS A265649 (`PolyTriangleA265649.lean`). |
| 11 | [`11_LQR_Riccati_Power_Converters_and_A397445_Odd.pdf`](papers/11_LQR_Riccati_Power_Converters_and_A397445_Odd.pdf) ([`.tex`](papers/11_LQR_Riccati_Power_Converters_and_A397445_Odd.tex)) | WG6110CHS4, WG6180CHM4, WG6120NH5 | **LQR/Riccati Control, DC-DC Power Converters, & A397445 Odd** | $2\times 2$ DARE/LQR Bellman optimality, closed-loop stability, & Kalman/Ackermann pole placement (`RiccatiControlTheory.lean`); Buck/Boost/Buck-Boost CCM balance, $K_{\mathrm{crit}}(D)$ (sharp $4/27$ Boost max), & RHP-zero obstruction (`PowerConverterTheory.lean`); and exact $v_2(a(5))=5, v_2(a(9))=16, v_2(a(17))=35$ (`KrawtchoukOddA397445.lean`). |
| 12 | [`12_SmallGain_Passivity_ThreePhase_and_A397445_Odd_Family.pdf`](papers/12_SmallGain_Passivity_ThreePhase_and_A397445_Odd_Family.pdf) ([`.tex`](papers/12_SmallGain_Passivity_ThreePhase_and_A397445_Odd_Family.tex)) | WG6110CHS4, WG6180BEVHR3, WG6120NH5 | **Small-Gain/Passivity Control, Three-Phase Power, & A397445 Odd Family** | Sharp finite-horizon $\ell_2$ Small-Gain, Passivity feedback + counterexample, & Lur'e Circle Criterion (`SmallGainPassivityControl.lean`); Eisenstein field $\mathbb{Q}(\omega)$, Fortescue symmetrical components decoupling & power invariance, & rational Clarke $\alpha\beta 0$ (`ThreePhasePowerTheory.lean`); and **full Lean 4 resolution of the infinite odd-order family $n=2^k+1$ ($k\ge 2$) of OEIS A397445** (`KrawtchoukOddFamilyA397445.lean`). |

---

## Master Verification Table (`lean_proofs/`)

| Problem | Main Lean File(s) | Key Verified Theorems | Category |
|---|---|---|---|
| **OEIS A384704** | `SRSTriangleA384704.lean` | `srs_miracle_formula`, `srs_odd_of_odd_div_count`, `splitting_lemma`, `exists_prime_in_quad_interval`, `conj2_A384704_full`, `conj2_A384704_half_odd`, `conj3_A384704_full`, `conj4_A384704_full`, `conj5_A384704_full`, `conj6_A384704_sharp`, `conj6_A384704_exact_oeis` | Full original solves (5/6 conjectures) |
| **OEIS A384704 (Conj. 1)** | `SRSTriangleConj1A384704.lean`, `SRSRowsR6.lean`, `SRSTriangleNaguraA384704.lean` | `obstruction`, `diagonal`, `third`, `primeCase`, `evenSize`, `row4_odd`, `row8_odd`, `row9_odd`, `Cheb.interval`, `windowsAll`, `doublePrime_unconditional` | Unconditional infinite families & rows $i \le 11$ |
| **OEIS A093811** | `DigProdDivA093811.lean` (+ 154 certified pure-`Nat` modules: `DigProdCoreR6`, `DChunksR6`, `DTightR6`, `DSmoothR6`, `DFiniteR6`, `DReductionR6`, `DPrefixR6_0..23`, `DRoughR6_*`, `DAssemblyR6`) | `DigProd.lt_self_of_gt_798`, `DigProd.eq_self_iff`, `DigProd.lastExcess` | Full original solves (Conj. 1 & 2) |
| **OEIS A254748** | `SuperdivisorA254748.lean` | `prime_succ_no_superdivisor`, `twin_prime_avg_no_superdivisor`, `even_perfect_no_superdivisor`, `odd_has_superdivisor` | Full original solve (Conj. 2+) & even-perfect / OPN equivalence (Conj. 1) |
| **OEIS A397445** | `KrawtchoukA397445.lean`, `KrawtchoukNonzeroA397445.lean`, `KrawtchoukSlopeR6.lean`, `KConvR6.lean`, `KRowsR6.lean`, `KrawtchoukMoreA397445.lean`, `KCheck44R6.lean`, `Krawtchouk44R6.lean`, `Krawtchouk20R7.lean`, `KrawtchoukFamily3A397445.lean` | `perm_zero_of_mod_four`, `powerValuation`, `evenRows`, `rowLawFails`, `triplePowerValuation`, `More.valuation44`, `More.valuation20`, `More.two_digit_valuation`, `twoDigitNonzero`, `fivePowerValuation`, `fivePowerNonzero` | Full vanishing half, **two-parameter** infinite nonvanishing family $(2^a+1)2^h$ ($2^k$, $3\cdot 2^h$, $5\cdot 2^h$), $n=68$ counterexample, & exact $v_2(a(20))=38$, $v_2(a(44))=89$ |
| **OEIS A198631 / A039755** | `EulerTypeBA198631.lean` | `EulerTypeB.r_recurrence`, `r_unique`, `r_egf`, `basis_value`, `moment_expansion`, `schulte`, `schulte_iff` | Full original solve of Werner Schulte's 2024 conjecture |
| **OEIS A323689** | `GaussianGfA323689.lean` | `GaussianGf.gf_coeff`, `real_integer`, `odd_iff_square`, `zero_4n2`, `positive_4n1`, `negative_4n3`, `odd_prime` | Full original solve of Paul D. Hanna's 2019 conjecture (both directions + signs + prime formula) |
| **OEIS A401614** | `SkylineA401614.lean` | `Skyline.chord_edges`, `endpoint_degrees`, `a_linear`, `a_lower`, `step_of_prefix` | Upper-hull lower bound $a(N) \ge 4N-8-2\sqrt{4N+1}$ & conditional one-step monotonicity |
| **OEIS A124418** | `MixedPartitionsA124418.lean` | `MixedPartitions.hanna`, `hanna_stirling`, `raw_eq`, `hanna_rgs` | Full original bijective solve of Paul D. Hanna's 2006 conjecture |
| **OEIS A299406** | `DirichletLiouvilleA299406.lean` | `DirichletLiouville.A_dirichlet`, `B_cube`, `conjecture`, `closed_form` | Full original solve of $A299406(n) = \lambda(n) \cdot A210826(n)$ |
| **OEIS A182372 / A227134 / A227135** | `AltPartitionsA182372.lean` | `AltPartitions.run_identity`, `arndt`, `length_terms`, `corrected_series` | Full original solve of Joerg Arndt's 2013 conjecture + corrected g.f. |
| **Control Theory (Switched CQLF)** | `SwitchedCQLFControl.lean` | `SwitchedCQLF.shorten_narendra`, `solve_sound`, `convex_hull_counterexample` | Constructive rational Shorten–Narendra CQLF theorem & convex-hull counterexample |
| **Electrical Engineering (Circuits & Grids)** | `PowerGridCircuitTheory.lean` | `tellegen`, `thomson_iff`, `dc_exists_iff`, `rayleigh_monotonicity`, `Ring.sharp_count` | Variational resistive network theory & sharp cyclic power-grid winding count |
| **OEIS A265649** | `PolyTriangleA265649.lean` | `PolyTriangleA265649.conjecture_one`, `conjecture_two` | Full original solves of both open polynomial-triangle conjectures |
| **Robust Control (Kharitonov & Jury)** | `KharitonovRobustControl.lean` | `Kharitonov.kharitonov3`, `kharitonov4`, `schur_iff_jury2`, `schur_iff_jury3` | Cubic/quartic Kharitonov theorem & degree-2/3 Jury/Schur equivalence |
| **Network Synthesis (Foster & PR)** | `FosterNetworkSynthesis.lean` | `Foster.foster_first`, `Impedance.rlc_passive`, `biquad_pr_iff` | Foster's first theorem, passive RLC closure, & biquadratic PR criterion |
| **OEIS A397445 (General Dyadic)** | `KrawtchoukFamily4A397445.lean` | `More.dyadic_valuation`, `sevenPowerValuation`, `sevenPowerNonzero` | General $m\cdot 2^h$ valuation theorem & complete $7\cdot 2^h$ ($h\ge 2$) family |
| **Modern Control (LQR / Riccati)** | `RiccatiControlTheory.lean` | 29 audited theorems (DARE Bellman optimality, Lyapunov stability, Ackermann) | Complete $2\times 2$ LQR & Kalman pole-placement theory |
| **Power Electronics (DC-DC)** | `PowerConverterTheory.lean` | 37 audited theorems (CCM balance, $K_{\mathrm{crit}}(D)$, $4/27$ Boost max, RHP zero) | Buck, Boost, and Buck-Boost converter theory |
| **OEIS A397445 (Odd Orders)** | `KrawtchoukOddA397445.lean`, `KrawtchoukOddFamilyA397445.lean` | 117 audited theorems (`odd_family`, `odd_family_nonzero`, `odd_family_direct`, `valuation33`) | **Full infinite odd-order family $n=2^k+1$ ($k\ge 2$)**: $\nu_2(a(2^k+1))=3\cdot 2^k-3Q-1$ ($k$ even) / $3\cdot 2^k-4Q$ ($k$ odd) |
| **Nonlinear Control (Small-Gain & Passivity)** | `SmallGainPassivityControl.lean` | 28 audited theorems (`small_gain`, `universal_gain_iff`, `passivity_unbounded`, `circle_passivity`, `circle_small_gain`) | Sharp $\ell_2$ small-gain, passivity feedback + counterexample, & Lur'e Circle Criterion |
| **Power Systems (Three-Phase)** | `ThreePhasePowerTheory.lean` | 46 audited theorems + 2 instances (`fortescue_inverse`, `balanced_decoupling`, `fortescue_power`, `clarke_power`, `clarke_fortescue`) | Eisenstein $\mathbb{Q}(\omega)$, Fortescue symmetrical components, & rational Clarke $\alpha\beta 0$ |
| **OEIS A257885 / A257904** | `KimberlingPart1.lean` | `Kimberling.Part1`, `Kimberling.positiveCriterion` | Full Part 1 bijection + explicit linear bound; Part 2 criterion |
| **OEIS A401895** | `RepdigitRevA401895.lean` | `Decimal.odd`, `Decimal.even`, `Decimal.stronger` | Odd-length elimination & mod-33 / mod-27 obstructions |
| **OEIS A391251** | `SternSquareA391251.lean`, `SternPowerR6.lean` | `Stern.even`, `Stern.odd`, `Stern.mersenne`, `Stern.square`, `Stern.cubePalindrome`, `Stern.oddPowerBound` | Semiring identity, cube classification, & sharp $d > 2^{n-1}$ bound for odd powers |
| **OEIS A400171** | `ArithDerivA400171.lean` | `ArithDeriv.obstruction`, `ArithDeriv.noNine` | Square-factor obstruction & elimination of multiples of 9 |
| **OEIS A261491** | `GoBoundaryA261491.lean` | `Go.A261491`, `Go.edgeBug`, `Go.edgeMinimumThree` | Verified formalization of Sieben (2008) Thm. 5.3 + upstream erratum |

---

## Reproducing the Lean 4.36.0 Verification

All proofs use **only Lean 4.36.0's built-in `Std` library** (no Mathlib download required).

1. Install Lean `4.36.0` via [`elan`](https://github.com/leanprover/elan) (`lean-toolchain` pins `leanprover/lean4:v4.36.0`).
2. Run the automated from-scratch verification script from the repository root:

```bash
python verify_all.py
```

On machines with limited RAM, keep `--workers 2` (the default; the largest certificate file `DRoughR6_6.lean` and `DAssemblyR6.lean` are automatically compiled single-threaded). The script:
1. Scans every `.lean` file in `lean_proofs/` to verify zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial`;
2. Rebuilds all 194 `.lean` modules from scratch into `build/` in dependency order;
3. Validates that every single compiler output line is strictly a `#print axioms` line using only `[propext, Classical.choice, Quot.sound]` (or no axioms at all).

---

## Attribution & Transparency Note

- **Novelty & Prior Literature**: Where a formally verified theorem reproduces a known published result (specifically `Go.A261491`, originally proved by N. Sieben, *European J. Combin.* **29** (2008), Thm. 5.3), the original source is explicitly credited in both this README and Paper 5.
- **Lean vs. Paper Scope**: Every main theorem across all 12 papers (**194 / 194 Lean modules**) is 100% independently kernel-checked from scratch in Lean 4.36.0 (`Std` only, zero warnings, zero errors, standard axioms only). One supplemental analytic result—Proposition 4.1 of Paper 2 ($\lim_{k\to\infty} a(10^k-2)/9^k = 4/3$ for A093811)—is explicitly labeled as a paper-level proof outside Lean (the general infinite odd-order $2^k + 1$ formula from Paper 11 is now 100% Lean-verified in Paper 12).
