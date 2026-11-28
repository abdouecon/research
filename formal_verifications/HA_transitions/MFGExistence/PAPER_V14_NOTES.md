# Notes for v14: where the Lean proof of Section 5.3 needs a change to `existence_v13`

The Lean package now takes Assumption 2 exactly as v13 states it (parts (a) to (d), one structure,
`Model.Assumption2` in `MFGExistence/Assumption2.lean`) and proves Lemma 15, Proposition 16 and
Theorem 17 for the model (`Model.lemma15`, `Model.prop16_model`, `Model.theorem17_model`, in
`MFGExistence/Sec53Final.lean`) with no hypothesis beyond the paper's statements, with Assumption 2
read with the clause item 5c adds to its part (a). Where the formal proof showed that a v13
statement or proof step is wrong or uses something it does not state, this file gives the exact
problem and a proposed corrected wording; the Lean statements follow the proposed wording. Each
item says where in v13 it applies. Items 1, 2, 3, 5a, 5b and 5c need a change to the paper; item 4
is an optional clarification.

Notation: `R^i(t, s) = ∫_t^s r^i`, `Δ(s) = R²(t₀, s) − R¹(t₀, s)`, `c_j(0⁺, t) = lim_{a↓0} c_j(a, t)`.

---

## 1. Assumption 2 (c): the directions `h`

**Where.** Assumption 2, part (c): "for every bounded `h`, `μ_j`, `∂ₐμ_j` and `∂ₜμ_j` are
differentiable in `ε` at `ε = 0` along the rate paths `r + εh`".

**Problem.** If `h` is only bounded, `r + εh` is discontinuous where `h` jumps, and there `∂ₜμ`
need not exist: the equation for `μ` gives `∂ₜμ = (ρ − r)μ − s_j ∂ₐμ − λ_j(μ_{−j} − μ_j)`, which
jumps with `r`. So "`∂ₜμ_j` is differentiable in `ε`" has no meaning for such `h`. The proof of
Lemma 15 also differentiates the equation for `μ` along `r + εh`, which needs part (a) along
`r + εh`, that is, needs `r + εh` to be a continuous rate path.

**Proposed wording.** "(c) for every bounded `h` that is continuous on `[0, T]` and vanishes after
`T`, `μ_j`, `∂ₐμ_j` and `∂ₜμ_j` are differentiable in `ε` at `ε = 0` along the rate paths `r + εh`,
and …". Part (d) keeps "for every such `h`".

**Lean.** `Assumption2.rate` quantifies over `Direction M.T h` (measurable, bounded, continuous on
`[0, T]`, zero after `T`).

## 2. Lemma 15: the class of perturbations

**Where.** Statement of Lemma 15 ("the response of consumption to an increase of the rate
concentrated at `s`"), and the proof: "Perturb the rate path by `εh`, with `h` bounded and
supported in `[t, T']` for some `T' < T`."

**Problem.** For the equation for `μ` to hold along `r + εh`, `h` must be continuous (item 1). A
continuous `h` supported in `[t, T']` vanishes at `t`, which is harmless for "letting `h`
concentrate at `s`" but is not the class Proposition 16 uses (`h = r² − r¹`, which need not vanish
at `t₀`). Rates before `t` do not affect the problem from `t`, so only "zero after `T'`" matters.
The statement does not say for which perturbations the formula holds, and Proposition 16 needs it
for a specific direction (item 3).

**Proposed wording.** Proof: "Perturb the rate path by `εh`, with `h` bounded, continuous on
`[0, T]` and zero after some `T' < T`. Then `r + εh` is again a continuous rate path that equals
`r∞` after `T`, so the equation for `μ` holds along it; rates after `T'` do not change, so `ζ = 0`
at every date from `T'` on." Statement, after (eq:kernel): "that is, for every such `h`,
`(d/dε) c_j(a, t; r + εh)|_{ε=0} = ∫_t^T h(s) G_t(s) ds / u''(c_j(a, t))`."

**Lean.** `Model.Lemma15Concl` (in `Sec53Statements.lean`) states the response for every
`Direction` that vanishes after some `T' < T`; `Model.lemma15` proves it.

## 3. Proposition 16: the response along `r² − r¹`

**Where.** Proof of Proposition 16: "`d/dα c_j(a, t₀; r^α) = ∫_{t₀}^T K^α(s) dΔ(s)`".

**Problem.** This uses the response formula of Lemma 15 along the direction `h = r² − r¹`. Lemma 15's
proof stops the path at `τ_δ ∧ T'` and gives the response only for directions that vanish after
some `T' < T`; `r² − r¹` does not vanish near `T` in general. Part (c) gives directional derivatives
only, so the derivative along `h` is not the sum of derivatives along pieces of `h`, and near `T`
there is no bound on `ζ` or its derivatives (part (c) gives continuity on `[0, T)` only).

**Proposed proof** (replaces the proof's two paragraphs).

*Step 1 (paths that coincide near `T`).* Suppose first that `r¹ = r²` after some `T' < T`. Then
`r² − r¹` vanishes after `T'`, Lemma 15 applies along each `r^α`, and the argument of v13 gives the
weak inequality, and the strict one when `Δ > 0` at dates arbitrarily close to `t₀`. (The strict
derivative is needed at one `α` only, since `α ↦ c_j(a, t₀; r^α)` is nonincreasing.)

*Step 2 (the weak inequality).* Let `T_n = T − (T − t₀)/(n + 2)`. If `r²(T_n) < r¹(T_n)`, then
`Δ(T_n) > 0`, because `Δ ≥ 0` and `Δ'(T_n) < 0` rule out `Δ(T_n) = 0`. Choose
`η_n ∈ (0, (T − T_n)/2]` with `|r²(T_n) − r¹(T_n)| η_n ≤ Δ(T_n)` in that case, and let `r²_n` equal
`r²` on `[0, T_n]`, return linearly to `r¹` on `[T_n, T_n + η_n]` and equal `r¹` after. Then `r²_n` is
continuous, `R²_n(t₀, ·) ≥ R¹(t₀, ·)` on `[t₀, T]`, and `|R²_n(t₀, s) − R²(t₀, s)| ≤
2 sup|r² − r¹| (T − T_n) → 0`. Step 1 gives `c_j(a, t₀; r²_n) ≤ c_j(a, t₀; r¹)`, and consumption at
a state is continuous in the rate path under uniform convergence of the cumulative returns from
`t₀` (the next paragraph); let `n → ∞`.

*Continuity of consumption in the rate path.* "If `R_n(t₀, ·) → R(t₀, ·)` uniformly on `[t₀, T]`,
then `c_j(a, t₀; r_n) → c_j(a, t₀; r)` for `a > 0`: by the argument of Step 4 of the proof of
Lemma 21, a plan that keeps wealth nonnegative under one rate path keeps it nonnegative under
another from initial wealth `a + (e^ε − 1)(2Y + a)`, where `ε` bounds the difference of the
cumulative returns, and the payoff on `[0, ∞)` does not depend on the rate path. Hence
`v_j(a − δ, t₀; r) ≤ v_j(a, t₀; r_n) ≤ v_j(a + δ, t₀; r)` for large `n`, and `v` is continuous in
wealth (Lemma 25, Step 2), so `v_j(·, t₀; r_n) → v_j(·, t₀; r)`. These functions are concave, so
their derivatives converge where they are differentiable, and `c = (∂ₐv)^{−1/γ}`."

*Step 3 (the strict inequality).* Let `ψ` be continuously differentiable with `0 ≤ ψ ≤ 1`, `ψ = 1`
on `[t₀, s₁]` and `ψ = 0` after `s₂`, where `t₀ < s₁ < s₂ < T`, and let `r³ = r¹ + (Δψ)'` (and
`r³ = r²` before `t₀`). Then `r³` is continuous, equals `r¹` after `s₂`, and
`R³(t₀, ·) − R¹(t₀, ·) = Δψ ∈ [0, Δ]`, with `Δψ = Δ > 0` at dates arbitrarily close to `t₀`. Step 1
gives `c_j(a, t₀; r³) < c_j(a, t₀; r¹)`, and Step 2 applied to `(r³, r²)`, for which
`R²(t₀, ·) − R³(t₀, ·) = Δ(1 − ψ) ≥ 0`, gives `c_j(a, t₀; r²) ≤ c_j(a, t₀; r³)`.

**Also.** "at every state": the consumption function is defined above the limit only. Proposed:
"Then `c_j(a, t₀; r²) ≤ c_j(a, t₀; r¹)` at every state with `a > 0`."

**Lean.** `Model.prop16_near` (Step 1), `Model.prop16_weak` (Step 2), `Model.cfun_tendsto`
(continuity), `Model.prop16_strict` (Step 3), `Model.prop16_of_lemma15`.

## 4. Lemma 15: Dynkin's formula

**Where.** Proof of Lemma 15: "Between income switches, wealth follows `ȧ = s_j(a, σ)`, and the
fundamental theorem of calculus gives the change of `e^{-∫_t ξ} ζ` … the jumps less their
compensator … have mean zero, because the integrands are bounded."

**Status.** Correct as written; the formal proof (`Model.dynkinAt_of_feedback`, from
`Model.pathwise15` along one path and the compensator of the income switches) needed only two
facts the text leaves implicit. Optional clarifications:

1. Consumption is integrable, not continuous, so wealth is only absolutely continuous, and
   `ȧ = s_j(a, σ)` holds at almost every date, because the optimal plan follows the feedback rule
   at almost every date above the limit (Proposition 11 (i)). The fundamental theorem of calculus
   is the one for absolutely continuous functions; it applies because `ζ` and `N` are Lipschitz on
   `[δ, Ā] × [t, T']`, their partial derivatives being continuous on `(0, ∞) × [0, T)` (here the
   "`[0, T)`" of parts (a) and (c), including `t = 0`, is used). Proposed sentence: "Between income
   switches, wealth is absolutely continuous with `ȧ = s_j(a, σ)` at almost every date, by
   Proposition 11 (i), and since `ζ` is Lipschitz on `[δ, Ā] × [t, T']`, the fundamental theorem of
   calculus gives the change of `e^{-∫_t ξ} ζ` as the integral of
   `e^{-∫_t ξ}(∂_t ζ + s_j ∂_a ζ − ξ ζ)`."
2. The compensator identity needs the stopped jump integrand
   `1{σ ≤ τ_δ ∧ T'} e^{-∫_t^σ ξ} (ζ_{−j} − ζ_j)(a(σ), σ)` to be predictable and bounded. It is:
   `τ_δ` is the first date a continuous process reaches `δ`, so `{σ ≤ τ_δ}` is determined by the
   path strictly before `σ`, and before `τ_δ ∧ T'` the state stays in the compact set above.

**Lean.** `Model.dynkinAt_of_feedback` (`Dynkin15.lean`, `Dynkin15Path.lean`); its hypotheses on
`f` (continuity of `f`, `∂ₐf`, `∂ₜf` on `(0, ∞) × [0, T)`, Fréchet differentiability above the
limit before `T`) hold for `f = ζ` and `f = N` under Assumption 2.

## 5. Theorem 17

### 5a. Step 1: households at the limit

**Where.** Proof of Theorem 17, Step 1: "Nothing is lost by taking them nondecreasing at the limit
too. Where `c_j(0⁺,t) ≥ y_j`, consumption at the limit is at most `y_j ≤ c_j(0⁺,t)`. Where
`c_j(0⁺,t) < y_j`, saving is positive near the limit, so households leave it at once and spend a
null set of dates there, and the value of the feedback at the limit does not matter."

**Problem.** A household *at* the limit consumes `y_j` (Proposition 11 (i)); it does not follow the
feedback, which is defined above the limit only. "Saving is positive near the limit" concerns
households with `a > 0` and does not say why a household at the limit leaves it: nothing in the
argument rules out a household that stays at the limit consuming `y_j` while `c_j(0⁺, t) < y_j`.
At a date where `a² = 0 < a¹`, the comparison then needs `y_j ≤ c_j(a¹, t; r¹)`, which can fail.

**What is true, and proved.** At almost every date at which a household is at the limit,
`c_j(0⁺, t) ≥ y_j`. This is an optimality fact, proved by a deviation.

**Proposed wording** (replaces the three sentences): "Nothing is lost by taking them nondecreasing
at the limit too, because at almost every date at which a household is at the limit,
`c_j(0⁺, t) ≥ y_j`. Otherwise, at such a date `s`, consuming `ε` less on `(s, s + h]` would cost about
`εh u'(y_j)` and leave wealth of about `εh`, worth at least `εh ∂ₐv_j(b, s + h) = εh u'(c_j(b, s + h))`
for small `b > 0`, because `v` is concave; with `c_j(b, s) < y_j` and `c_j(b, ·)` continuous
(Assumption 2 (a)), the gain exceeds the cost for small `h`, which contradicts optimality. So at
almost every date at the limit, consumption is `y_j ≤ c_j(0⁺, t) ≤ c_j(a, t)` for every `a > 0`."
With this, at almost every date of `[0, t₀]` at which `d < 0`: if `a² > 0`,
`c_j(a², t; r²) ≤ c_j(a², t; r¹) ≤ c_j(a¹, t; r¹)`; if `a² = 0`,
`y_j ≤ c_j(0⁺, t; r²) ≤ c_j(a¹, t; r²) ≤ c_j(a¹, t; r¹)`; in both cases `ḋ ≥ r d`.

**Lean.** `Model.limit_bad_null`, `Model.limit_foc` (one household), `Model.limit_foc_pop`
(a maximizer of `J_r`), `Model.step1_path`, `Model.step1_pop`, `nonneg_of_deriv_ge` (Grönwall on
`d⁻`).

### 5b. Step 2 when `t₀ > 0`

**Where.** Step 2: "by Proposition 11(i) and Lemma 13 aggregate consumption at `t₀` is the integral
of `c_j(a,t₀;r^i)` over it … Proposition 16 then makes consumption at `t₀` weakly lower under `r²`
at every state and strictly lower at every state with positive wealth."

**Problem.** For households at the limit at `t₀`, `c_j(0, t₀; r^i)` is not defined, and Proposition
16 (states with `a > 0`) does not order their consumption at `t₀`. For `t₀ > 0` the step can be done
without them, and without aggregate consumption at `t₀`.

**Proposed wording** (for `t₀ > 0`): "Step 1 gives more than equal distributions at `t₀`: wealth
coincides household by household on `[0, t₀]`, so consumption is weakly lower under `r²` at almost
every date of `[0, t₀]` (by Proposition 16 above the limit, and equal to `y_j` at the limit), while
aggregate consumption `C = Y + rB` is the same in both economies there. Hence consumption coincides
at almost every date of `[0, t₀]` for almost every household. Take a household with positive wealth
`a` at `t₀` and no income switch at `t₀`; a positive mass of them exists, because mean wealth is
`B > 0`. Just before `t₀` its consumption is `c_j(a(t), t; r¹) = c_j(a(t), t; r²)`, and since the
consumption functions are continuous (Assumption 2 (a)) and wealth is continuous,
`c_j(a, t₀; r¹) = c_j(a, t₀; r²)`, which contradicts the strict inequality of Proposition 16 at
`t₀`."

**Lean.** `Model.step2_pos`.

### 5c. Step 2 when `t₀ = 0`: households at the limit at date 0 (resolved by adding to Assumption 2 (a))

**Where.** Step 2: "If `t₀=0`, … `r²(0)−r¹(0)=Δ′(0)≥0` … aggregate consumption at `t₀` is the
integral of `c_j(a,t₀;r^i)` … weakly lower under `r²` at every state."

**Problem.** Households at the limit at date 0 consume, right after 0, `y_j` while they stay at the
limit and `c_j(a(t), t)` once they leave it, and under v13's Assumption 2 `c_j(a, t)` need not have
a limit as `(a, t) → (0⁺, 0)` (`c_j(0⁺, t) = inf_{a>0} c_j(a, t)` is only upper semicontinuous in
`t`). Proposition 16 orders `c_j(·, 0; r^i)` above the limit at date 0 only, which does not order
the consumption of these households right after 0, and at `t₀ = 0` there is no earlier interval on
which the economies agree, so the argument of item 5b is not available.

**Decision (the user chose this option).** Keep Theorem 17 as v13 states it and add one clause to
part (a) of Assumption 2.

**Proposed wording, Assumption 2 (a).** "(a) the derivatives `∂ₐv_j`, `∂ₐ²v_j`, `∂ₐ³v_j`, `∂ₜv_j`,
`∂ₜ∂ₐv_j` and `∂ₜ∂ₐ²v_j` exist and are continuous on `(0,∞)×[0,T)`, and `∂ₐv_j` extends
continuously to `[0,∞)×[0,T)`;". The discussion after the assumption can add: "The last clause
makes the consumption function `c_j = (u')^{-1}(∂ₐv_j)` continuous up to the limit, with
`c_j(0, t) = lim_{a↓0} c_j(a, t)`; Theorem 17 uses it for households that start at the limit."

**Proposed proof sentence, Step 2 for `t₀ = 0`** (replaces "and by Proposition 11(i) and Lemma 13
aggregate consumption at `t₀` is the integral of `c_j(a,t₀;r^i)` over it" and the comparison that
follows, in the case `t₀ = 0`): "If `t₀ = 0`, both economies start from `G₀`. Just after date 0, a
household with initial wealth `a > 0` consumes close to `c_j(a, 0; r^i)`, by continuity of the
consumption function, and a household that starts at the limit consumes close to
`min{y_j, c_j(0, 0; r^i)}`: if `c_j(0, 0) < y_j`, consumption is below income near the corner, and
since at almost every date spent at the limit `c_j(0⁺, t) ≥ y_j` (Step 1), the household leaves the
limit at once and consumes `c_j(a(t), t) → c_j(0, 0)`; if `c_j(0, 0) > y_j`, saving is negative
near the corner and the household cannot leave the limit, so it consumes `y_j`; if
`c_j(0, 0) = y_j`, both give `y_j`. By Lemma 13 and dominated convergence, aggregate consumption at
date 0 is the integral of these limits over `G₀`. Proposition 16 gives
`c_j(a, 0; r²) < c_j(a, 0; r¹)` for `a > 0`, and by continuity `c_j(0, 0; r²) ≤ c_j(0, 0; r¹)`, so
consumption just after 0 is weakly lower under `r²` for every household and strictly lower for
those with positive wealth, a positive mass of them, since `∫ a dG₀ = B > 0`. Hence
`C_{r²}(0) < C_{r¹}(0)`, while market clearing gives `C_{r²}(0) = Y(0) + r²(0)B ≥ C_{r¹}(0)`, a
contradiction."

**Lean.** `Model.Assumption2.ext_a` (the added clause), `Model.cfun_corner_of_A2` (consumption has
a limit at the corner), `Model.corner_limit` (consumption just after 0 of a household that starts
at the limit tends to `min{y_j, c_j(0, 0)}`), `Model.aggC_lim_zero`, `Model.step2_zero`,
`Model.theorem17_of_prop16`, `Model.theorem17_model` (no proviso).

### 5d. The date `t₀`

Lean takes any date `t₀` up to which the paths coincide (almost everywhere) and from which the
cumulative returns are ordered, and passes to the last such date inside the proof; this is
equivalent to the paper's "the last date up to which they coincide". No change is needed.

## 6. Where the Lean statements differ from the paper's, in hypotheses

- **Assumption 2, read more weakly than its words** (so the Lean hypothesis follows from the
  paper's): rate paths are models with the economic primitives of `P` in any band (every bounded
  path lies in some band); in part (a) the derivatives in `t` are asked to exist for `t ∈ (0, T)`
  and to extend continuously to `t = 0` (the paper's one-sided derivatives at `t = 0` are such
  extensions); in part (c) `∂ₜμ` is differentiated in `ε` at `t ∈ (0, T)` only, and the directions
  are those of item 1; in part (d) the expectation is a Bochner integral (it would be `0` if the
  integrand were not integrable; in the proof the integrand is bounded, because `ζ = 0` after
  `T'`). With `a̲ = 0`, `(a̲, ∞) = (0, ∞)` as in the paper.
- **`a̲ = 0` and `γ ≤ 1`**: hypotheses of Lemma 15, Proposition 16 and Theorem 17 in the paper as in
  Lean; no further restriction.
- **Lemma 15**: stated for an optimal plan from the state (the paper's "the household's path"), and
  for the perturbations of item 2.
- **Proposition 16**: at states with `a > 0` (item 3).
- **Assumption 2 (a)**: the Lean structure has the clause "`∂ₐv_j` extends continuously to
  `[0, ∞) × [0, T)`" (field `ext_a`), which v13 lacks and item 5c proposes for v14; Theorem 17 for
  `t₀ = 0` uses it. Lemma 15 and Proposition 16 do not use it.
- **Theorem 17**: no hypothesis beyond the paper's statement (with Assumption 2 as in item 5c).
- **The Lean proofs use no fact beyond Assumption 2** for Section 5.3: the mixed derivatives
  (Schwarz's theorem, Rudin 9.41, proved in Lean), `∂ₐ³v`, the classical HJB equation, Dynkin's
  formula, the strict decrease of `G_t` (`∂ₐc > 0` from `∂ₐ²v < 0`) and the monotonicity of `G_t`
  without part (d) (`N ≥ 0`) are all derived.

---

## Remaining differences with v14

Checked sentence by sentence against `existence_v14.tex` (Section 5.3: the introduction,
Assumption 2 and the paragraph after it, Lemma 15, Proposition 16, Theorem 17; Appendix C: the
proofs of Lemma 13, Theorem 14, Lemma 15, Proposition 16 and Theorem 17). The proofs of Lemma 13
and Theorem 14 are word for word those of v12, which the Lean proofs follow. Every hypothesis of
v14's statements is a hypothesis of the Lean statements, and conversely (Lean reads Assumption 2
slightly more weakly, as item 6 lists). Every step of v14's proofs of Lemma 15, Proposition 16 and
Theorem 17 has a Lean counterpart: Assumption 2 is `Model.Assumption2` with the clause `ext_a`;
Lemma 15 is `Model.lemma15`; Proposition 16 is `Model.prop16_model`, with
`Model.prop16_model_limit` for "and by continuity at `a = 0`"; Theorem 17 is
`Model.theorem17_model`. Four wording points remain. None changes a hypothesis or a step of a
proof.

1. **Lemma 15, statement**: "Fix a continuous rate path, a date `t`, a state `(a,j)` and a later
   date `s∈(t,T)`." The proof fixes `δ ∈ (0, a)`, so it needs `a > 0`, and Lean states the lemma
   for `a > 0`. Proposed: "a state `(a,j)` with `a > 0`".
2. **The paragraph after Assumption 2**: "They are exactly what the proofs of Lemma 15 and
   Proposition 16 use: part (d) enters only the formula for the response, and parts (a) to (c) the
   rest." With the clause added to part (a), Theorem 17 also uses the assumption: the continuity
   of the consumption functions in Step 2, and the continuity of `∂ₐv` at the limit for
   households that start at the limit; Proposition 16 uses that clause only at `a = 0`. Proposed:
   "They are exactly what the proofs of Lemma 15, Proposition 16 and Theorem 17 use: part (d)
   enters only the formula for the response, the continuity of `∂ₐv` at the limit only the
   statements about households at the limit (Proposition 16 at `a = 0` and Theorem 17 when
   `t₀ = 0`), and parts (a) to (c) the rest."
3. **`N` positive**: "concavity of the consumption function is what makes `N … positive`" (after
   Assumption 2) and "The function `N` is positive by Lemma A.6" (proof of Lemma 15). The proofs
   use only `N ≥ 0`, which is what concavity and `γ ≤ 1` give in Lean (`Model.Nfun_nonneg`); the
   proof of Lemma 15 itself says "nonnegative because `N ≥ 0`". Optional: "nonnegative".
4. **Theorem 17, Step 2 for `t₀ = 0`**: "A household at the limit consumes, right after zero,
   `min{y_j,c_j(0,0;r^i)}`: it leaves the limit at once if `c_j(0,0;r^i)<y_j`, by Step 1, and
   cannot leave it if `c_j(0,0;r^i)>y_j`, because saving is negative near `(0,0)`." The case
   `c_j(0,0;r^i) = y_j` is not covered by the two cases (in Lean both branches tend to `y_j`).
   Proposed: "A household at the limit consumes, as `t ↓ 0`, a value that tends to
   `min{y_j,c_j(0,0;r^i)}`: it leaves the limit at once if `c_j(0,0;r^i)<y_j`, by Step 1, cannot
   leave it if `c_j(0,0;r^i)>y_j`, because saving is negative near `(0,0)`, and its consumption
   tends to `y_j` either way if `c_j(0,0;r^i)=y_j`."

Routes that differ from v14's text without a difference in what is assumed (no change needed):
- Lemma 15: Lean passes to the limit `δ → 0` in the representation of `ζ` by dominated convergence
  in time, with the bound `0 ≤ G^δ_t ≤ N_j(a, t)` from Dynkin's formula for `N`, where v14 uses
  monotone convergence on the positive and negative parts of `h`; and it obtains the monotonicity
  of `G_t` from Dynkin's formula from `t` to `s` and from `t` to `s'`, where v14 applies it between
  `s` and `s'`.
- Proposition 16, Step 1: Lean extends the segment to `α ∈ (−1, 2)`, so that the derivatives at
  `α = 0` and `α = 1` are two sided, and uses the strict derivative at one `α`, where v14 says "at
  every `α`" (also true).
- Theorem 17, Step 1: Lean proves that wealth agrees at every date of `[0, t₀]` (clearing at every
  date), which Step 2 for `t₀ > 0` uses, as v14's text says ("wealth coincides household by
  household on `[0, t₀]`").
