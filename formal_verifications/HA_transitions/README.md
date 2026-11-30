# Lean 4 formalization of "Debt Overhang versus Liquidity: Equilibrium Transitions in Heterogeneous-Agent Economies"

This folder contains the Lean 4 formalization of the theoretical results in Abdoulaye Ndiaye,
"Debt Overhang versus Liquidity: Equilibrium Transitions in Heterogeneous-Agent Economies"
([paper](https://www.abdoulayendiaye.com/research/papers/HA_transitions.pdf)).
The Lean source code is on [GitHub](https://github.com/abdouecon/research/tree/gh-pages/formal_verifications/HA_transitions).

The notes below refer to the paper through its working drafts (`existence_v13`, `existence_v14`).
The numbering of results in those drafts is the numbering of the posted paper, and Section 5.3 and
Assumption 2 of the posted paper are as in `existence_v14`.

To build: install Lean with `elan`, then run `lake exe cache get` and `lake build` in this folder.
`lake env lean Audit.lean` prints the axioms each theorem uses.

---

# MFGExistence: Lean 4 formalization of parts of `existence_v13`

Lean 4.37.0-rc1 with Mathlib (tag `v4.37.0-rc1`). Build with `lake exe cache get` and then
`lake build`; `lake env lean Audit.lean` prints the axioms each theorem uses. The lakefile sets
`allowNonModules = true`: the files are not module-system files, and without that option Lake
repeats a warning once per import path and overflows its stack.

The package has no `sorry`. Besides Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), it uses three axioms in `MFGExistence/Standard.lean`, all
classical theorems that Mathlib does not contain: `schauder_tychonoff`, the Schauder–Tychonoff
fixed point theorem (Tychonoff 1935); `L1_dual_surjective`, the duality `(L¹)* = L∞` (F. Riesz;
Rudin, *Real and Complex Analysis*, Theorem 6.16); and `komlos`, Komlós's theorem on Cesàro
means of `L¹`-bounded sequences (Komlós 1967). Only Theorem 4 (`theorem4_existence`,
`theorem4_band`) and the existence statements built on it (`Model.theorem4_model`,
`Model.theorem5_model`, `Model.theorem8_model`, `Model.corollary6_model`,
`Model.corollary6_stationary`, `Model.corollary9_model`) use the first; only the
weak star compactness of the band (`Band.isCompact_bandW`) and the same existence statements use
the second; and only the existence of an optimal plan (`Model.exists_optI`, Lemma 19) and the
results that use it (the link to `J_r`, Lemma 21, the map Φ, Proposition 3, Lemma 13 and
Theorem 14 for maximizers of `J_r`, Proposition 11 (i) and (iii) through optimal plans from a
state, and Lemma 15, Proposition 16 and Theorem 17 for the model) use the third; Dynkin's formula
and Schwarz's theorem use none. No result of the paper is
stated as an axiom.

Where a proof in the paper uses a result that is not formalized here, that result enters as an
explicit hypothesis named after the paper's result, for example `lemma20_lower` or `lemma13_r1` in
the abstract versions of the theorems, which the `Model.` versions prove. Each Lean theorem
therefore proves the paper's argument from the stated inputs, and the table below says which
inputs remain unformalized. Section 5.3 follows v13: Lemma 15, Proposition 16 and Theorem 17 for
the model take only the hypotheses of the paper's statements, with Assumption 2 as v13 states it
plus the clause that v14 adds to its part (a) (see the section on Section 5.3 below and
`MFGExistence/PAPER_V14_NOTES.md`).

Numbering follows `existence_v13.pdf`, where all results share one counter (it is the numbering
of `existence_v12.pdf`; v13 changed only Section 5.3 and Appendix C).

| Paper result | Lean theorem | What is proved | Inputs not yet formalized |
|---|---|---|---|
| Lemma 2 (consumption out of wealth) | `Model.lemma2`, `Model.lemma2_aggregate_model` | for the optimal plan with logarithmic utility, `c(t) ≥ ρ a(t)` for almost every date of `[0, T]` and almost every household, by the scaling deviation with base 0; aggregated, `C_r(t) ≥ ρ W⁺(t)` for gross claims `W⁺(t) = E a(t)⁺` | stated for rate paths of the model, i.e. in a band below the debt service ceiling, as Definition 1 requires of an equilibrium (the paper's lemma allows any bounded path) |
| Proposition 3 (debt overhang) | `proposition3_creditors`, `proposition3_limit`, `no_clearing_of_floor`, `Model.proposition3_model`, `Model.proposition3_model_opt`, `no_clearing_pv`, `Model.debt_repay`, `Model.grossW_ge`, `Model.lemma20_log_aggregate_model` | the aggregate argument for both claims; for the model, with `u = log` and `B = 0`: if `ρ W⁺(0) > Y(0)` or `-ρ a̲ > Y(0)`, no plan that maximizes `J_r` clears the bond market at every date of `[0, T]` (for the optimal plan of the problem on `[0, ∞)`, not even on any interval `[0, t₁]`). Lemma 2 aggregated, the repayment speed of debtors and clearing in present value (`∫₀ᵗ e^{-R} (Y - C) = 0`, from the wealth formula) are derived | none for the `_model` versions, which hold for every rate path in every band below the debt service ceiling, the rate paths of Definition 1; there the second claim follows from (15) with base `a̲` and needs no mass of households at the limit, which the paper uses to rule out rates above the ceiling |
| Theorem 4 (existence, invariant band) | `theorem4_existence`, `theorem4_band`, `Band.isCompact_bandW`, `Band.convex_bandW`, `Band.bandW_nonempty`, `Model.theorem4_model`, `Model.PhiMap`, `Model.IsEquilibrium`, `Model.lemma21_PhiMap`, `Model.lemma18_equilibrium` | the Schauder–Tychonoff step; the band `𝒦 ⊆ L∞(0,T)` is nonempty, convex and compact in the weak star topology `σ(L∞, L¹)`, which is Hausdorff and locally convex. For the model: the map Φ of (4) on `L∞(0, T)` (`Model.PhiMap`: the rate path of `g` is its representative clipped to the band on `[0, T]` and `r∞` elsewhere, with the optimal plan of Lemma 19), Φ is weak star continuous on the band (`Model.lemma21_PhiMap`), its fixed points in the band are equilibria in the sense of Definition 1 (`Model.IsEquilibrium`), and `Model.theorem4_model`: if Φ maps the band into itself, an equilibrium exists whose rate path lies in the band | none for `Model.theorem4_model` |
| Theorem 5 (conditions, γ ≥ 1) | `theorem5_pointwise`, `theorem5_along_path`, `theorem5_maps_band`, `Model.theorem5_maps_band_model`, `Model.theorem5_model` | Φ(r)(t) ∈ [r̲, r̄] at almost every date, for every path in the band, with the bounds on m_r and human wealth proved; the `_model` versions discharge `lemma20` for the model's aggregate wealth and consumption (`Model.lemma20_aggregate`), and `Model.theorem5_model` concludes that an equilibrium exists in the band | none for the `_model` versions |
| Corollary 6 (log utility) | `Model.corollary6_stationary`, `Model.stationary_lemma20_model`, `Model.IsStationaryEq`, `corollary6_band`, `corollary6_maps_band`, `Model.corollary6_maps_band_model`, `Model.corollary6_model`, `PV_le_inv`, `PV_eq_integral` | in full for the model with the paper's hypotheses (`Model.corollary6_stationary`): `r∞` is a stationary equilibrium rate, and income shares start at their ergodic values, those of the stationary distribution `G∞`; for every horizon, Φ maps the band `[r̲_B, r̄_B]` into itself and an equilibrium exists in it. A stationary equilibrium (`Model.IsStationaryEq`) is a distribution `G∞` with mean `B` and an optimal plan of the stationary problem under which the state `(a(t), j(t))` keeps the law `G∞` at every date. The stationary version of Lemma 20 is proved from it (`Model.stationary_lemma20_model`: `Y + r∞ B ≥ ρ (B + |a̲|)`, from clearing at every date, the law of motion and the lower bound (15)). `Model.corollary6_model` takes that inequality as its hypothesis `stationary_lemma20` and applies whenever it holds | none for `Model.corollary6_stationary`; `G∞` has bounded support, as the initial distribution does in Assumption 1.E |
| Lemma 7 (bounds, γ ≤ 1) | `Model.lemma7`, `Model.tail_cm`, `Model.lemma7_aggregate` | in full for the optimal plan: `c ≥ m_r b (b/(a+H))^p ≥ m_r (b - p (H - |a̲|))` a.e.; the value of the future is at most that with complete markets (tangent line of `u`, budget, Markov property); the aggregate bound | none |
| Theorem 8 (conditions, γ ≤ 1) | `theorem8_pointwise`, `theorem8_along_path`, `theorem8_maps_band`, `Model.theorem8_maps_band_model`, `Model.theorem8_model` | Φ(r)(t) ∈ [r̲, r̄] at almost every date, for every path in the band, with the bounds on m_r and human wealth proved; the `_model` versions discharge `lemmas` (`Model.lemma7_aggregate`), and `Model.theorem8_model` concludes that an equilibrium exists in the band | none for the `_model` versions |
| Corollary 9 (elasticity in (1,2]) | `corollary9_conditions`, `corollary9_symmetric`, `corollary9_maps_band`, `Model.corollary9_maps_band_model`, `Model.corollary9_model`, `mConst_ge`, `mConst_le` | both parts in full; with (10) and (11), Φ maps the band into itself; the `_model` versions discharge Lemmas 7 and 20, and `Model.corollary9_model` concludes that an equilibrium exists in the band (with aggregate income constant on `[0, T]`, the corollary's assumption that income shares start at their ergodic values) | none for the `_model` versions |
| Remark 10 (elasticity ≥ 2) | `remark10` | in full | none |
| Proposition 11 (PDE system) | `Model.v_concave`, `Model.prop11_i_differentiable`, `Model.vderiv`, `Model.cfun`, `Model.foc_limit`, `Model.consumption_at_limit`, `Model.feedback_state`, `Model.feedback_pop`, `Model.proposition11_ii`, `Model.prop11_iii_dynkin`, `Model.prop11_iii_forward`, `Model.prop11_iii_feedback` | in full, for every `γ > 0` and rate path in the band. (i): `v_j(·, t)` is concave and nondecreasing on `[a̲, ∞)` (`Model.v_concave`, `Model.v_mono`); an optimal plan exists from every state (`Model.exists_optPlan_state`, through a shifted model and the Dirac law); `v_j(·, t)` is differentiable above the limit (`Model.prop11_i_differentiable`: a floor on consumption near the start from Lemmas 7 and 20, and the Benveniste–Scheinkman argument, `hasDerivAt_of_concave_minorant`), with `u'(c*(t)) = ∂ₐv` in the limit of short averages (`Model.foc_limit`); the optimal plan is generated by the feedback `c_j(a, t) = (u')⁻¹(∂ₐv_j(a, t))` above the limit, from a state (`Model.feedback_state`) and for every maximizer of `J_r` (`Model.feedback_pop`, through `Model.opt_household`: a maximizer is optimal for almost every household); at the limit, consumption equals income almost everywhere, so `c_j(a̲, t) ≤ y_j + r(t) a̲` and `s_j(a̲, t) ≥ 0` (`Model.consumption_at_limit`). (ii): every constrained viscosity solution in `𝒢` with terminal value `v∞` equals the value function at date zero prices (Lemma 25 and Corollary 24). (iii): Dynkin's formula for the process `(a(t), j(t))` of any plan with bounded consumption (`Model.prop11_iii_dynkin`, the compensator of the income switches and the chain rule along absolutely continuous wealth), the time-integrated measure-valued forward equation for its law (`Model.prop11_iii_forward`), and the same with the saving rule `s_j(a, t) = y_j + r(t) a - c_j(a, t)` of part (i) for the optimal plan (`Model.prop11_iii_feedback`) | none |
| Definition 12 (gross substitutes) | `IGS`, `Model.IGSModel` | stated as in the paper; `Model.IGSModel` states it for the model, for rate paths continuous on `[0, T]` (the continuity that Lemma 13 gives, since an equilibrium rate may jump to `r∞` at `T`) in the band of the primitives, with their optimal plans and the continuous versions of aggregate consumption | it is the hypothesis of Theorem 14 |
| Lemma 13 (continuous rates) | `Model.lemma13_equilibrium`, `Model.lemma13_Jr`, `Model.lemma13`, `Model.l13_step1`, `Model.l13_euler_ge`, `Model.l13_euler_le`, `Model.l13_essLim`, `Model.l13_aggC_continuous` | in full, with `a̲ = 0`: in every equilibrium in the sense of Definition 1, the rate path has a version `r̃` continuous on `[0, T]`, aggregate consumption has a version `C̃` continuous on `[0, T]`, and `C̃ = Y + r̃ B` at every date of `[0, T]`, with `Y` the aggregate income of Theorem 4 (`Model.l13_aggY_eq_aggY`). The four steps of the proof: the consumption floor `y₁ K^{-1/γ}` (reflected deviation); the Euler inequality along paths without an income switch, and the reverse inequality where wealth is at least `2η` (deviations on whole sets of dates and households and the Markov property at fixed dates, instead of Lebesgue points); a limit of consumption, along almost every path, at every date of `[0, T]` that is not a switch date; and aggregation by dominated convergence, with `C_r = Y + r B` a.e. from the law of motion | none |
| Theorem 14 (uniqueness) | `Model.theorem14_equilibrium`, `Model.theorem14_Jr`, `Model.theorem14_model`, `Model.theorem14_on`, `theorem14_uniqueness` | in full: with `a̲ = 0`, if aggregate consumption satisfies intertemporal gross substitutes (`Model.IGSModel`), there is at most one equilibrium in the sense of Definition 1 (`Model.theorem14_equilibrium`). Lemma 13 replaces each rate path by its continuous version, which leaves the household problem unchanged, and the paper's argument runs for rate paths continuous on `[0, T]` (`Model.theorem14_on`). `theorem14_uniqueness` is the abstract version, for rate paths continuous on ℝ | none for the `Model.` versions, whose hypothesis is Definition 12, as in the paper; `theorem14_uniqueness` keeps continuity and clearing at every date as hypotheses (`lemma13_r1`, `lemma13_r2`, `clear1`, `clear2`) |
| Lemma 15, Proposition 16 | `Model.lemma15`, `Model.prop16_model`, `Model.Assumption2`, `Model.Lemma15Concl`, `Model.Prop16Concl`, `Model.lemma15_of_dynkin`, `Model.dynkinAt_of_feedback`, `Model.zeta_repr`, `Model.kernel_props`, `Model.hjb_classical`, `Model.regular_of_A2`, `Model.mixedDeriv_of_A2`, `Model.thirdDeriv_of_A2`, `MFG.hasDerivAt_mixed_of_continuousAt`, `Model.prop16_of_lemma15`, `Model.prop16_near`, `Model.prop16_weak`, `Model.prop16_strict`, `Model.cfun_tendsto`, `prop16_of_kernel` | in full from Assumption 2 as stated in v13 (`Model.Assumption2`, parts (a) to (d)), with `a̲ = 0` and `γ ≤ 1`, the hypotheses of the paper's statements. Lemma 15 (`Model.lemma15`, conclusion `Model.Lemma15Concl`): for every continuous rate path, date `t ∈ [0, T)`, state `(a, j)` with `a > 0` and optimal plan from there, consumption responds to a direction `h` (bounded, continuous on `[0, T]`, zero after some `T' < T`) by `∫_t^T h(s) G_t(s) ds / u''(c_j(a, t))`, and `G_t(s) = E_t[e^{-∫_t^s ξ} N(s) 1{s < τ}]` is nonnegative, nonincreasing, and strictly decreasing on `[s, s']` when `ℙ_t(τ > s') > 0`. The steps follow the paper's proof: the classical HJB equation, the equations for `μ`, `ζ` and `N` (mixed derivatives by Schwarz's theorem), `ζ = 0` after `T'`, Dynkin's formula along the optimal path stopped at `τ_δ ∧ T'` (`Model.dynkinAt_of_feedback`), part (d) as `δ → 0`, and for `G_t` the drift of `e^{-∫ξ} N`, `N ≥ 0` and monotone convergence. Proposition 16 (`Model.prop16_model`, conclusion `Model.Prop16Concl`): for continuous rate paths with `R²(t₀, ·) ≥ R¹(t₀, ·)` on `[t₀, T]`, `c_j(a, t₀; r²) ≤ c_j(a, t₀; r¹)` at every state with `a > 0`, and at `a = 0` by continuity (`Model.prop16_model_limit`), strictly when `R²(t₀, t) > R¹(t₀, t)` at dates arbitrarily close to `t₀`: along the segment as in the paper for paths that coincide after some `T' < T` (`Model.prop16_near`), and for other paths by approximation and the continuity of consumption in the rate path (`Model.prop16_weak`, `Model.cfun_tendsto`, `Model.prop16_strict`), steps that v13's proof lacks (`PAPER_V14_NOTES.md`, items 2 and 3) | none |
| Theorem 17 (no ordered separation) | `Model.theorem17_model`, `Model.theorem17_of_prop16`, `Model.theorem17_models`, `Model.step1_pop`, `Model.step1_path`, `Model.step2_pos`, `Model.step2_zero`, `Model.corner_limit`, `Model.aggC_lim_zero`, `Model.cfun_corner_of_A2`, `Model.limit_foc`, `Model.limit_foc_pop`, `Model.limit_bad_null`, `nonneg_of_deriv_ge`, `theorem17_of_households` | in full for the model, with `a̲ = 0`, `γ ≤ 1` and Assumption 2 (`Model.theorem17_model`): two equilibria in the sense of Definition 1 with bond supply `B > 0` that coincide up to `t₀` and satisfy `R²(t₀, t) ≥ R¹(t₀, t)` on `[t₀, T]` are equal. Lemma 13 gives continuous rate paths. Step 1: at almost every date spent at the limit, `c_j(0⁺, t) ≥ y_j` (`Model.limit_foc`, by a deviation that consumes less on a short window at a density point of the dates at the limit, compared through dynamic programming and the concavity of `v`); with Proposition 16 at every date of `[0, t₀]`, the feedback rules and Grönwall's inequality on `d⁻`, wealth is higher under `r²` along every path, and clearing makes it equal (`Model.step1_pop`). Step 2 for `t₀ > 0` (`Model.step2_pos`): consumption then agrees before `t₀`, so at a household with positive wealth at `t₀` continuity of the consumption functions contradicts the strict Proposition 16; for `t₀ = 0` (`Model.step2_zero`): aggregate consumption just after `0` is the integral of `c_j(a, 0)` above the limit and of `min{y_j, c_j(0, 0)}` at it (`Model.corner_limit`), strictly lower under `r²`, while clearing and `r²(0) ≥ r¹(0)` make it weakly higher | none, with Assumption 2 read with the clause v14 adds to its part (a) (`PAPER_V14_NOTES.md`, item 5c) |
| Lemma 18 (fixed points are equilibria) | `lemma18_fixed_point_clears`, `lemma18_clearing_fixed_point`, `gronwall_zero`, `Model.lawOfMotion`, `Model.lemma18_model_iff`, `Model.lemma18_equilibrium` | both directions, including Gronwall; for the model, the law of motion `M_r(t) = ∫ a dG₀ + ∫₀ᵗ (Y + r M_r - C_r)` on `[0, T]` (budget constraint, Fubini and the product rule), `Φ(r) = r` if and only if the optimal plan clears the bond market at every date of `[0, T]`, and fixed points in the band are equilibria | none for the `Model.` versions |
| Bounds along a path (proofs of Theorems 5 and 8, Appendix B) | `PathBounds.mpc_bounds_of_one_le_gamma`, `PathBounds.mpc_bounds_of_gamma_le_one`, `PathBounds.pvIncome_le`, `PathBounds.humanWealth_le`, `PathBounds.humanWealth_two_state_le`, `PathBounds.mpc_log` | in full: m(r̲;t) ≤ m_r(t) ≤ m(r̄;t) when γ ≥ 1 and the reverse when γ ≤ 1; ∫_t^∞ e^{-R(t,s)} y(s) ds ≤ y₂ P(r̲;t) for 0 ≤ y ≤ y₂, and so 𝓗_r(t) ≤ y₂ P(r̲;t); m_r = ρ with log utility; all integrands integrable on (t, ∞) | none |
| Lemma 19 (household problem) | `Model.lemma19_i_path`, `Model.exists_optI`, `Model.optI_unique`, `Model.lemma19_ii`, `Model.Vr_eq_VI`, `Model.JI_le_Jr`, `Model.exists_ext_ge`, `Model.optr_of_optI` | part (i) along a path (`a(t) ≤ e^{r̂T}(Ā₀ + y₂T)`, `∫₀ᵀ e^{-R} c ≤ Ā₀ + e^{r̂T}(y₂T + |a̲|)`); part (ii) in full for the paper's objective `J_r` (horizon `T`, terminal value `v∞`): an optimal plan exists, its value is finite, any two agree a.e. on `[0, T]`, it is positive a.e. when `γ ≥ 1`, and it is the restriction of the optimal plan of the problem on `[0, ∞)` (Komlós's theorem, Fatou's lemma and the dual bound `u ≤ H̃(λ) + λc` for existence on `[0, ∞)`; the link at `T` by continuation plans, the Markov property, a stationary optimal plan for the law at `T` and a wealth grid) | part (iii), the Euler inequality (13), which the proofs of Lemmas 7 and 20 here do not need; the proof of Lemma 13 proves the consequence of (13) that it uses, along paths without an income switch (`Model.l13_euler_ge`) |
| Lemma 20 (consumption bounds) | `Model.lemma20_upper`, `Model.lemma20_lower`, `Model.lemma20_lower_log`, `Model.lemma20_aggregate` | in full for the optimal plan, at almost every date of `[0, T]` and almost every household: the upper bound (14) `c ≤ m_r (a + H_{j(t),r})` for every γ, and the lower bound (15) `c ≥ m_r (a - a̲)` for γ ≥ 1; and the aggregate bounds. The proofs use deviations on whole sets of dates and households instead of Lebesgue points (see below) | none |
| Lemma 21 (stability) | `Model.lemma21_stability`, `Model.lemma21_R_uniform`, `Model.lemma21_mr_uniform`, `Model.lemma21_cons_weakStar`, `Model.lemma21_cons_weak`, `Model.lemma21_wealth_uniform`, `Model.lemma21_PhiMap` | in sequence form, for rate paths `r_n → r` (`R_n(t) → R(t)` on `[0, T]`) with optimal plans `c_n`, `c`: `R_n → R` and `m_{r_n} → m_r` uniformly on `[0, T]`; `c_n → c` weakly star in `L∞([0, T] × Ω)`; aggregate consumption converges weakly and aggregate wealth uniformly on `[0, T]`. The proof follows the paper's Steps 1–6 with Komlós's theorem (Cesàro means) in place of weak star compactness of plans, and the reflected recovery plan of Step 4. The continuity of Φ on the band in the weak star topology (`Model.lemma21_PhiMap`, the hypothesis `lemma21` of `theorem4_band`) follows: the band lies in a closed ball of the dual of the separable space `L¹(0, T)`, which is metrizable, so sequences suffice, and testing with `1_{(0, t]}` gives `R_n(t) → R(t)` | uniform convergence of human wealth `𝓗_{r_n}`, which Theorem 4 does not use |
| Definition 22 (constrained viscosity solutions) | `Setup.IsSub`, `Setup.IsSuper`, `Setup.Growth` | stated as in the paper, at date zero prices, with `H̃` valued in extended reals | see the note below on the growth exponent |
| Theorem 23 (comparison) | `Setup.comparison` | in full: doubling of variables, inward shift, wealth penalty, terminal date, monotone Hamiltonian, cooperative coupling | none |
| Corollary 24 (uniqueness) | `Setup.uniqueness`, `Htilde_antitone` | in full; `H̃(μ) = sup_{c≥0}(u(c) - μc)` is nonincreasing for every utility `u` | none |
| Lemma 25 (the value function is a solution) | `Model.lemma25`, `Model.step1` to `Model.step5`, `Model.dpp_lower`, `Model.dpp_upper`, `Primitives.markov`, `Model.v_terminal`, `Skorokhod.runMax_eq_integral`, `Primitives.vinf_lip` | in full, for the household problem of Section 2 from a state `(a, j, t)` (see below): Step 1 (finite on `[a̲, ∞) × [0, T]`, growth with exponent `1 - γ` or `1/2`), Step 2 (nondecreasing and Lipschitz in wealth, uniformly in time, by the Skorokhod reflection on each path), Step 3 (dynamic programming (18) in both directions, from the Markov property of income), Step 4 (continuity on `[a̲, ∞) × [0, T]`, from Steps 1–3), Step 5 (both viscosity inequalities, including the subsolution inequality at the limit), the terminal condition `v(·,T) = v∞`, and for `v∞`: finite, nondecreasing, Lipschitz, sublinear growth | none; the route avoids Lemmas 19, 20 and 21 (see below) |

Lemma 21 is in `MFGExistence/Stability.lean`; it uses `komlos` through the Cesàro limits.

Notes on Lemmas 2, 7 and 20. The bounds are proved for the optimal plan `c` of the problem on
`[0, ∞)` (`Model.exists_optI`), which is the optimal plan of `J_r` on `[0, T]` (`Model.optr_of_optI`).
Instead of the paper's local deviations on `[t, t+h]` and limits at Lebesgue points, each bound
comes from one deviation that acts on a whole nonanticipating set `E` of dates in `[0, T]` and
households: for (14), save `ε c` on `E` and spend it along the profile `m_r(τ) ψ_τ` of a household
without income (`MFGExistence/UpperDev.lean`); for (15), Lemma 7 and Lemma 2, consume `ε (a - β)`
more on `E` and scale all later consumption by `1 - ε I`, where `I` is the time already spent in
`E` (`MFGExistence/LowerDev.lean`). The first order conditions follow from concavity bounds and
Fatou's lemma, with marginal utility valued in `[0, ∞]` (`u'(0) = ∞`). The value of the future is
bounded through two further arguments: switching at a date to the consumption of a household
without income (`γ > 1`, `Model.tail_switch`) and the complete markets bound by the tangent line of
`u` (`γ < 1`, `Model.tail_cm`). Realized income is replaced by human wealth `H_{j(t),r}(t)` through
the Markov property at a date (`Model.markov_pvInc`), and the propensity `m_r` is the
`PathBounds.mpc` of equation (3), written with `Θ(s) = (ρ s - (1-γ) R(s))/γ`.

## Section 5.3 and Assumption 2 (aligned with v13)

`Model.Assumption2` (in `MFGExistence/Assumption2.lean`) is Assumption 2 of v13, parts (a) to (d),
as one structure for the economy `P`, with the clause of item 5c of `PAPER_V14_NOTES.md` added to
part (a). For every continuous rate path that equals `r∞` after `T`
(every model with the economic primitives of `P`, in any band: `Primitives.SameEcon`) and each
income state `j`: (a) `∂ₐv_j`, `∂ₐ²v_j`, `∂ₐ³v_j`, `∂ₜv_j`, `∂ₜ∂ₐv_j` and `∂ₜ∂ₐ²v_j` exist and are
continuous on `(a̲, ∞) × [0, T)` (`deriv_a`, `cont_a`, `deriv_t`), and `∂ₐv_j` extends
continuously to `[a̲, ∞) × [0, T)` (`ext_a`, the clause v14 adds); (b) `∂ₐ²v_j < 0` there and
`c_j(·, t)` is concave (`neg_a2`, `concave`); (c) along `r + εh` (`Model.pert`), `μ_j`, `∂ₐμ_j` and
`∂ₜμ_j` are differentiable in `ε` at `0`, and the derivative `ζ_j` of `μ_j` is continuously
differentiable with partial derivatives equal to the derivatives in `ε` of `∂ₐμ_j` and `∂ₜμ_j`
(`rate`); (d) for every household and optimal plan,
`E_t[e^{-∫_t^{τ_δ} ξ} |ζ(τ_δ)| 1{τ_δ < T}] → 0` as `δ → 0` (`Model.limTerm`, in `rate`). Lemma 15,
Proposition 16 and Theorem 17 for the model take Assumption 2, `a̲ = 0` and `γ ≤ 1` and nothing
else. The facts the proofs use are derived (`MFGExistence/Assumption2Facts.lean`,
`Dynkin15.lean`, `Theorem17Limit.lean`, `Theorem17Model.lean`):

* the mixed derivatives `∂ₐ∂ₜv = ∂ₜ∂ₐv` and `∂ₐ∂ₜμ = ∂ₜ∂ₐμ`, by Schwarz's theorem in Rudin's form
  (Principles of Mathematical Analysis, Theorem 9.41), proved in `MFGExistence/Schwarz.lean`
  (`MFG.hasDerivAt_mixed_of_continuousAt`), and `v_j` continuously differentiable above the limit
  from its continuous partial derivatives (`MFG.contDiffOn_of_partials`);
* the HJB equation at every state above the limit before `T` (`Model.hjb_classical`, from the
  viscosity property of Lemma 25, with `v` its own test function);
* `ζ = 0` from the date after which a direction vanishes, because the value from a date depends
  only on the later rates (`Model.v_congr_tail`);
* Dynkin's formula along the optimal path, with killing at the rate `ξ`, stopped when wealth first
  reaches `δ` or at a date `T' < T` (`Model.dynkinAt_of_feedback`, in `MFGExistence/Dynkin15.lean`
  and `Dynkin15Path.lean`): the fundamental theorem of calculus between income switches for the
  absolutely continuous discounted path, and the compensator of the income jumps;
* `∂ₐc > 0` from `∂ₐ²v < 0` (`Model.cderiv_pos_of_A2`), which makes the drift of `e^{-∫ξ} N`
  negative and `G_t` strictly decreasing where the household is alive with positive probability;
  `G_t` is nonincreasing by `N ≥ 0` and monotone convergence, without part (d), as in v13.
* at almost every date at which a household is at the limit, `c_j(0⁺, t) ≥ y_j`
  (`Model.limit_foc`), which v13's Step 1 of Theorem 17 uses ("households leave it at once");
* consumption has a limit `c_j(0, 0)` at the corner (`Model.cfun_corner_of_A2`, from the added
  clause of part (a)), and a household that starts at the limit consumes, just after date `0`,
  close to `min{y_j, c_j(0, 0)}` (`Model.corner_limit`), which Step 2 of Theorem 17 uses when the
  paths separate at date `0`;
* Schwarz's theorem, Dynkin's formula and the comparison of wealth paths (Grönwall's inequality
  for the negative part, `nonneg_of_deriv_ge`) are proved in Lean, not cited.

Where the formal proof showed that a step of v13 is wrong or uses something it does not state,
`MFGExistence/PAPER_V14_NOTES.md` gives the problem and a proposed corrected wording, and the Lean
statements follow the proposed wording: the directions in part (c) must be continuous; Lemma 15's
response formula holds for directions that vanish before `T`, so Proposition 16 needs an
approximation step and the continuity of consumption in the rate path; Step 1 of Theorem 17 needs
the fact about households at the limit above; Step 2 for `t₀ > 0` is done household by household
just before `t₀`; and Step 2 for `t₀ = 0` needs the clause added to part (a) of Assumption 2. The same file lists where the Lean reading of Assumption 2 is weaker than
its words (so that the paper's assumption implies the Lean one).

Notes on Appendix E. The formal setting (`MFGExistence/ComparisonDefs.lean`) assumes only what
the proof uses: `ρ > 0`, `a̲ ≤ 0`, `0 ≤ y_j ≤ y₂`, `λ_j ≥ 0`, a nonincreasing `H̃`, and a
cumulative return `R` with `R(0) = 0` and `|R(t) - R(s)| ≤ r̂ |t - s|`, which holds for
`R(t) = ∫₀ᵗ r` whenever `|r| ≤ r̂`. The growth class requires `0 ≤ ϑ < 1`, as in Appendix E of
`existence_v13`; Lemma 25 delivers `ϑ ∈ (max{0, 1-γ}, 1)`.

Notes on Lemma 25. `MFGExistence/Household.lean` defines the household problem of Section 2 for a
household that starts from `(a, j)` at date `t`. The income chain is built on the canonical space
of holding times, `Path = ℕ → ℝ`, with `P j = Measure.infinitePi` of exponential laws whose rates
alternate between `λ_j` and `λ_{-j}`; no axiom is needed. A consumption plan is a nonnegative,
jointly measurable process whose value at a date depends only on the income history up to that
date (progressive measurability for the filtration of the income path). Wealth is equation (2),
a plan is feasible if wealth stays above `a̲` almost surely, the objective is `J_r` in the extended
sense (`-∞` unless the expectation is a real number), `v∞` is the value of the stationary problem
with rate `r∞`, and `v` the value with terminal value `v∞`. The rate path is a measurable
representative with `r_lo ≤ r ≤ r_hi` everywhere, which is no loss because the value depends on
`r` only through `R(t) = ∫₀ᵗ r`. `Model.setup` is the setting of Appendix E for this model, and
`Model.W` is `w_j(x,t) = v_j(e^{R(t)} x, t)`. As in Step 3 of the paper, plans are functions of
the path on the canonical space of income paths, which are piecewise constant: a plan's value at a
date depends only on the path up to that date for sequences of holding times that are positive and
whose jump dates go to infinity (`Nice`), which carry all the probability (`ae_nice`, by the
second Borel–Cantelli lemma).

Steps 1 and 2 are proved directly. Step 1 bounds the value from below by the plan that consumes
disposable income `y + r a̲ ≥ z̲ > 0`, which keeps the household at or above the limit, and from
above by the dual bound `u(c) ≤ H̃(ν) + ν c` and the budget along each path; optimizing over `ν`
gives the growth exponent. Step 2 uses the Skorokhod reflection on each path
(`Skorokhod.lean`, `Reflection.lean`): from `a`, a household can follow any plan of `a + Δ` and
cut consumption to disposable income when it sits at the limit; the cut adds up to the regulator,
which is at most `Δ`. This gives a Lipschitz bound, for `v∞` (with constant `z̲^{-γ}`, using
`ρ > r∞`) and for `v` (with constant `2 z̲^{-γ} e^{r̂T}`).

Step 5 follows a route that does not use Lemmas 19 or 20. The subsolution inequality is derived
from (18) with the reverse inequality applied to plans that are `h²`-optimal, which exist by the
definition of the value, rather than from an optimal plan with bounded consumption. Consumption
that lowers wealth by more than a fixed `δ` on `[t₀, t₀ + h]` is controlled by the monotonicity of
the value in wealth, and the dual bound `u(c) ≤ H̃(ν) + ν c` controls the rest. A zero marginal
value, possible only when `γ > 1`, is handled by monotonicity alone. The supersolution inequality
uses plans that consume a constant amount, which stay above the limit for a while from a point
above it.

Step 4 follows a route that does not use Lemma 21. Continuity in wealth, uniformly in time, is
Step 2. For continuity in time, (18) over a short interval `[t, t + τ]` compares `v(a, t)` with
the expected value at `t + τ`. From below, the household consumes disposable income on
`[t, t + τ]`; from above, an `ε`-optimal plan is split at `t + τ`, its utility on `[t, t + τ]` is
bounded with the dual bound and the budget, and the change in wealth is controlled by the
Lipschitz bound in wealth. The probability that income switches on `[t, t + τ]` is at most
`λ_j τ`, and the bound of Step 1 controls the value after a switch.

Step 3 follows the paper. The Markov property of income at a fixed date (`Primitives.markov`) is
proved on the canonical space: `P j` is the law of the path that follows the history of `ω` up to
`h` and continues with an independent chain started in the state at `h` (`glue`, with the path
after `h` given by `shift`). The proof splits the chain at its first jump and argues by induction
on the number of jumps by `h`, using that exponential holding times are memoryless. For (18) with
the reverse inequality (`dpp_upper`), the continuation of a plan given the path up to `t + h` is a
plan from date `t + h` that is feasible for almost every path, and its payoff is the conditional
payoff after `t + h`. For (18) (`dpp_lower`), the glued plan follows the given plan up to `t + h`
and then a plan that is `ε`-optimal from the grid point `b_k ≤ a_c(t + h)` of mesh `η` and the
state at `t + h`; wealth stays bounded on `[t, t + h]`, so finitely many grid points matter, and
Step 2 bounds the loss from rounding wealth down to the grid by `L η`.

