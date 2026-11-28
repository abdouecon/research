import MFGExistence.Uniqueness

/-!
# Lemma 15, Proposition 16 and Theorem 17: the steps that do not differentiate equations

Section 5.3 proves Lemma 15 (the response of consumption to the rate at a later date `s` is
`G_t(s)/u''(c)`, with `G_t ≥ 0` nonincreasing in `s`) by differentiating the Hamilton–Jacobi–Bellman
equation in wealth and in the rate path, under Assumption 2. Proposition 16 follows from Lemma 15
by an integration by parts and an integration over the segment `r^α = r¹ + α (r² - r¹)`, and the
final step of Theorem 17 aggregates Proposition 16 over the distribution at `t₀`.

This file formalizes the parts of these proofs that do not differentiate partial differential
equations, for abstract data:

* `lemmaA6_pos`: the factor `N = u'(c) + a u''(c) ∂ₐc` is positive when consumption is concave in
  wealth with `c(0) > 0` and the elasticity of substitution is at least one (`γ ≤ 1`). This is
  Lemma A.6 of Achdou et al. (2022), which the proof of Lemma 15 cites for `G_t ≥ 0`.
* `lemma15_drift`: the algebraic identity in the proof of Lemma 15 that signs the drift of
  `e^{-∫ξ} N` along the household's path,
  `(r - ∂ₐc) μ + s ∂ₐμ - r N = -∂ₐc · u'(c)/(IES · c) · (y + (IES - 1) c)`.
* `integral_kernel_nonpos`, `integral_kernel_neg`: for a kernel `K ≤ 0` that is nondecreasing on
  `[t₀, T]` and `Δ(s) = ∫_{t₀}^s h ≥ 0`, `∫_{t₀}^T K h ≤ 0`, strictly when `K` strictly increases
  between two dates where `Δ > 0`. This is the integration by parts of the proof of Proposition 16,
  `∫ K dΔ = K(T) Δ(T) - ∫ Δ dK`, done with the second mean value theorem for integrals.
* `prop16_of_kernel`: **Proposition 16 from the conclusion of Lemma 15.** If consumption at a
  state, `F(α) = c_j(a, t₀; r^α)`, has derivative `∫_{t₀}^T K^α(s) (r²(s) - r¹(s)) ds` along the
  segment (Lemma 15 and the differentiability in the rate path of Assumption 2), with `K^α ≤ 0`
  nondecreasing on `[t₀, T]` (Lemma 15), and `R²(t₀, ·) ≥ R¹(t₀, ·)`, then `F(1) ≤ F(0)`, strictly
  under the condition of the paper.
* `theorem17_of_households`: the final step of Theorem 17 from household consumption functions at
  `t₀` that Proposition 16 orders, aggregated over a common distribution at `t₀`.
-/

namespace MFG

open MeasureTheory Set intervalIntegral

/-! ## Lemma 15: the two facts about `N` -/

/-- **Lemma A.6 of Achdou et al. (2022).** With an elasticity of substitution of at least one
(`0 < γ ≤ 1`), if consumption is concave in wealth on `[0, ∞)` with `c(0) > 0`, then at every
`a > 0` where it is differentiable, with derivative `c'`,
`N = u'(c) + a u''(c) c' > 0`, for `u'(c) = c^{-γ}` and `u''(c) = -γ c^{-γ-1}`. -/
lemma lemmaA6_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {c : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) c)
    (hc0 : 0 < c 0) {a c' : ℝ} (ha : 0 < a) (hca : 0 < c a) (hd : HasDerivAt c c' a) :
    0 < c a ^ (-γ) + a * (-γ * c a ^ (-γ - 1)) * c' := by
  -- the tangent line at `a` lies above the chord from `0`: `a c' ≤ c(a) - c(0) < c(a)`
  have hslope := hc.le_slope_of_hasDerivAt (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) ha hd
  rw [slope_def_field, sub_zero] at hslope
  have hac : a * c' < c a := by
    have := (le_div_iff₀ ha).mp hslope
    linarith [mul_comm a c']
  have hγac : γ * (a * c') < c a := by
    rcases le_or_gt (a * c') 0 with h | h
    · nlinarith
    · calc γ * (a * c') ≤ 1 * (a * c') := mul_le_mul_of_nonneg_right hγ1 h.le
        _ = a * c' := one_mul _
        _ < c a := hac
  have hpow : c a ^ (-γ - 1) = c a ^ (-γ) / c a := Real.rpow_sub_one hca.ne' (-γ)
  have hpos : 0 < c a ^ (-γ) := Real.rpow_pos_of_pos hca _
  rw [hpow]
  have e : c a ^ (-γ) + a * (-γ * (c a ^ (-γ) / c a)) * c' =
      c a ^ (-γ) / c a * (c a - γ * (a * c')) := by
    field_simp
    ring
  rw [e]
  exact mul_pos (div_pos hpos hca) (by linarith)

/-- **The drift identity in the proof of Lemma 15.** With `μ = u'(c)`, `∂ₐμ = u''(c) ∂ₐc`,
`N = μ + a ∂ₐμ`, saving `s = y + r a - c`, and `u''(c) = -u'(c)/(IES · c)`,
`(r - ∂ₐc) μ + s ∂ₐμ - r N = -∂ₐc · u'(c)/(IES · c) · (y + (IES - 1) c)`. With an elasticity of
at least one and positive income the last factor is positive, which makes `G_t` nonincreasing. -/
lemma lemma15_drift (r a y c c' u1 ies : ℝ) (hc : c ≠ 0) (hies : ies ≠ 0) :
    (r - c') * u1 + (y + r * a - c) * (-u1 / (ies * c) * c') -
        r * (u1 + a * (-u1 / (ies * c) * c')) =
      -c' * (u1 / (ies * c)) * (y + (ies - 1) * c) := by
  field_simp
  ring

/-! ## Integration against a monotone kernel -/

/-- The product of a function monotone on `[t₀, T]` with an integrable function is integrable. -/
lemma intervalIntegrable_monotoneOn_mul {t0 T : ℝ} (hT : t0 ≤ T) {K h : ℝ → ℝ}
    (hK : MonotoneOn K (Icc t0 T)) (hh : IntervalIntegrable h volume t0 T) :
    IntervalIntegrable (fun s => K s * h s) volume t0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hh ⊢
  have hm : AEMeasurable K (volume.restrict (Ioc t0 T)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (hK.mono Ioc_subset_Icc_self)
  refine hh.bdd_mul hm.aestronglyMeasurable (c := max |K t0| |K T|) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs => ?_)
  have h1 := hK ⟨le_rfl, hT⟩ (Ioc_subset_Icc_self hs) hs.1.le
  have h2 := hK (Ioc_subset_Icc_self hs) ⟨hT, le_rfl⟩ hs.2
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have := neg_abs_le (K t0); have := le_max_left |K t0| |K T|; linarith
  · have := le_abs_self (K T); have := le_max_right |K t0| |K T|; linarith

/-- **Integration against a nondecreasing nonpositive kernel.** If `K ≤ 0` is nondecreasing on
`[t₀, T]` and `Δ(s) = ∫_{t₀}^s h ≥ 0` on `[t₀, T]`, then `∫_{t₀}^T K h ≤ 0`. By the second mean
value theorem, `∫ (-K) h = -K(t₀) Δ(ξ)` for some `ξ ∈ [t₀, T]`. -/
lemma integral_kernel_nonpos {t0 T : ℝ} (hT : t0 ≤ T) {K h : ℝ → ℝ}
    (hK : MonotoneOn K (Icc t0 T)) (hK0 : ∀ s ∈ Icc t0 T, K s ≤ 0)
    (hh : IntervalIntegrable h volume t0 T) (hΔ : ∀ s ∈ Icc t0 T, 0 ≤ ∫ u in t0..s, h u) :
    ∫ s in t0..T, K s * h s ≤ 0 := by
  obtain ⟨ξ, hξ, e⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (f := fun s => -K s) (g := h) hT (by simpa using hK0 T ⟨hT, le_rfl⟩)
    (fun x hx y hy hxy => neg_le_neg (hK hx hy hxy)) hh
  have e' : ∫ s in t0..T, K s * h s = -∫ s in t0..T, -K s * h s := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
  rw [e', e]
  have h1 : 0 ≤ -K t0 := by linarith [hK0 t0 ⟨le_rfl, hT⟩]
  nlinarith [mul_nonneg h1 (hΔ ξ hξ)]

/-- The clamp `x ↦ max (-δ) (min 0 x)` is nondecreasing and moves by at most the change of its
argument. -/
private lemma clamp_sub_le {δ x x' : ℝ} (hx : x ≤ x') :
    max (-δ) (min 0 x') - max (-δ) (min 0 x) ≤ x' - x ∧
      max (-δ) (min 0 x) ≤ max (-δ) (min 0 x') := by
  have hmin : min 0 x' - min 0 x ≤ x' - x := by
    rcases le_total x 0 with h | h
    · rw [min_eq_right h]; linarith [min_le_right 0 x']
    · rw [min_eq_left h, min_eq_left (le_trans h hx)]; linarith
  have hmm : min 0 x ≤ min 0 x' := min_le_min le_rfl hx
  have hmax : max (-δ) (min 0 x') ≤ max (-δ) (min 0 x) + (min 0 x' - min 0 x) :=
    max_le (by linarith [le_max_left (-δ) (min 0 x)])
      (by linarith [le_max_right (-δ) (min 0 x)])
  exact ⟨by linarith, max_le_max le_rfl hmm⟩

/-- **Strictly negative** when, in addition, `K` strictly increases between two dates `s₁ < s₂`
of `[t₀, T]` and `Δ > 0` on `[s₁, s₂]`. The kernel splits into a nondecreasing nonpositive part
and the clamp `max (-δ) (min 0 (K - K(s₂)))` with `δ = K(s₂) - K(s₁)`, which is `-δ` before `s₁`
and `0` after `s₂`; on `[s₁, s₂]` the second mean value theorem gives the clamp's integral as
`-δ Δ(ξ)` with `ξ ∈ [s₁, s₂]`. -/
lemma integral_kernel_neg {t0 T : ℝ} {K h : ℝ → ℝ}
    (hK : MonotoneOn K (Icc t0 T)) (hK0 : ∀ s ∈ Icc t0 T, K s ≤ 0)
    (hh : IntervalIntegrable h volume t0 T) (hΔ : ∀ s ∈ Icc t0 T, 0 ≤ ∫ u in t0..s, h u)
    {s1 s2 : ℝ} (hs1 : t0 ≤ s1) (hs12 : s1 < s2) (hs2 : s2 ≤ T) (hKs : K s1 < K s2)
    (hpos : ∀ s ∈ Icc s1 s2, 0 < ∫ u in t0..s, h u) :
    ∫ s in t0..T, K s * h s < 0 := by
  have hT : t0 ≤ T := by linarith
  set δ := K s2 - K s1 with hδ
  have hδ0 : 0 < δ := by linarith
  -- the clamp and the remainder
  set Kb : ℝ → ℝ := fun s => max (-δ) (min 0 (K s - K s2)) with hKb
  set Ka : ℝ → ℝ := fun s => K s - Kb s with hKa
  have hKbmono : MonotoneOn Kb (Icc t0 T) := fun x hx y hy hxy =>
    (clamp_sub_le (δ := δ) (sub_le_sub_right (hK hx hy hxy) (K s2))).2
  have hKamono : MonotoneOn Ka (Icc t0 T) := fun x hx y hy hxy => by
    have := (clamp_sub_le (δ := δ) (sub_le_sub_right (hK hx hy hxy) (K s2))).1
    change K x - max (-δ) (min 0 (K x - K s2)) ≤ K y - max (-δ) (min 0 (K y - K s2))
    linarith
  have hKa0 : ∀ s ∈ Icc t0 T, Ka s ≤ 0 := fun s hs => by
    have h0 := hK0 s hs
    have h2 := hK0 s2 ⟨by linarith, hs2⟩
    have hm := le_max_right (-δ) (min 0 (K s - K s2))
    have hle : K s - min 0 (K s - K s2) ≤ 0 := by
      rcases le_total (K s - K s2) 0 with h | h
      · rw [min_eq_right h]; linarith
      · rw [min_eq_left h]; linarith
    change K s - max (-δ) (min 0 (K s - K s2)) ≤ 0
    linarith
  -- the clamp is `-δ` up to `s₁` and `0` from `s₂`
  have hKb1 : ∀ s ∈ Icc t0 s1, Kb s = -δ := fun s hs => by
    have := hK ⟨hs.1, le_trans hs.2 (by linarith)⟩ ⟨hs1, by linarith⟩ hs.2
    simp only [hKb]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hKb2 : ∀ s ∈ Icc s2 T, Kb s = 0 := fun s hs => by
    have := hK ⟨by linarith [hs.1], le_trans hs2 le_rfl⟩ ⟨le_trans (by linarith) hs.1, hs.2⟩ hs.1
    simp only [hKb]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  -- integrability on the pieces
  have hia := intervalIntegrable_monotoneOn_mul hT hKamono hh
  have hib := intervalIntegrable_monotoneOn_mul hT hKbmono hh
  have hsplit : ∫ s in t0..T, K s * h s =
      (∫ s in t0..T, Ka s * h s) + ∫ s in t0..T, Kb s * h s := by
    rw [← intervalIntegral.integral_add hia hib]
    congr 1; ext s; simp only [hKa]; ring
  have hA := integral_kernel_nonpos hT hKamono hKa0 hh hΔ
  -- the clamp's integral is `-δ Δ(ξ)` with `ξ ∈ [s₁, s₂]`
  have hsub : ∀ {u v : ℝ}, t0 ≤ u → u ≤ v → v ≤ T →
      IntervalIntegrable (fun s => Kb s * h s) volume u v := fun hu huv hv =>
    hib.mono_set (by rw [uIcc_of_le hT, uIcc_of_le huv]; exact Icc_subset_Icc hu hv)
  have hhsub : ∀ {u v : ℝ}, t0 ≤ u → u ≤ v → v ≤ T → IntervalIntegrable h volume u v :=
    fun hu huv hv => hh.mono_set (by rw [uIcc_of_le hT, uIcc_of_le huv]; exact Icc_subset_Icc hu hv)
  have e1 : ∫ s in t0..s1, Kb s * h s = -δ * ∫ s in t0..s1, h s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hs1] at hs
    simp only [hKb1 s hs]
  have e3 : ∫ s in s2..T, Kb s * h s = 0 := by
    rw [← intervalIntegral.integral_zero (a := s2) (b := T) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hs2] at hs
    simp only [hKb2 s hs, zero_mul]
  obtain ⟨ξ, hξ, e2⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (f := fun s => -Kb s) (g := h) hs12.le
    (by simp only [hKb2 s2 ⟨le_rfl, hs2⟩, neg_zero, le_refl])
    (fun x hx y hy hxy => neg_le_neg (hKbmono ⟨by linarith [hx.1], le_trans hx.2 hs2⟩
      ⟨by linarith [hy.1], le_trans hy.2 hs2⟩ hxy)) (hhsub hs1 hs12.le hs2)
  have e2' : ∫ s in s1..s2, Kb s * h s = -δ * ((∫ u in t0..ξ, h u) - ∫ u in t0..s1, h u) := by
    have : ∫ s in s1..s2, Kb s * h s = -∫ s in s1..s2, -Kb s * h s := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
    rw [this, e2, hKb1 s1 ⟨hs1, le_rfl⟩, intervalIntegral.integral_interval_sub_left
      (hhsub le_rfl (le_trans hs1 hξ.1) (le_trans hξ.2 hs2)) (hhsub le_rfl hs1 (by linarith))]
    ring
  have hB : ∫ s in t0..T, Kb s * h s = -δ * ∫ u in t0..ξ, h u := by
    have i1 := hsub le_rfl hs1 (by linarith : s1 ≤ T)
    have i2 := hsub hs1 (by linarith : s1 ≤ T) le_rfl
    have i3 := hsub hs1 hs12.le hs2
    have i4 := hsub (by linarith : t0 ≤ s2) hs2 le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      ← intervalIntegral.integral_add_adjacent_intervals i3 i4, e1, e2', e3]
    ring
  have hξpos := hpos ξ hξ
  rw [hsplit, hB]
  nlinarith

/-! ## Proposition 16 -/

/-- **Proposition 16 from the conclusion of Lemma 15.** Let `h = r² - r¹` with
`Δ(s) = ∫_{t₀}^s h = R²(t₀, s) - R¹(t₀, s) ≥ 0` on `[t₀, T]`, and let `F(α)` be consumption at a
fixed state at `t₀` under `r^α = r¹ + α h`. If, for every `α ∈ [0, 1]`, `F` has derivative
`∫_{t₀}^T K^α h` at `α` (the response of consumption to the rate path, Lemma 15, and its
differentiability, Assumption 2), with `K^α ≤ 0` nondecreasing on `[t₀, T]` (Lemma 15:
`K^α = G/u''(c)` with `G ≥ 0` nonincreasing), then `F(1) ≤ F(0)`: consumption at `t₀` is weakly
lower under `r²`. It is strictly lower if, for some `α`, `K^α` strictly increases between two
dates where `Δ > 0`. -/
theorem prop16_of_kernel {t0 T : ℝ} (hT : t0 ≤ T) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume t0 T) (hΔ : ∀ s ∈ Icc t0 T, 0 ≤ ∫ u in t0..s, h u)
    {F : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (lemma15 : ∀ α ∈ Icc (0 : ℝ) 1, HasDerivAt F (∫ s in t0..T, K α s * h s) α)
    (hKmono : ∀ α ∈ Icc (0 : ℝ) 1, MonotoneOn (K α) (Icc t0 T))
    (hKnonpos : ∀ α ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc t0 T, K α s ≤ 0) :
    F 1 ≤ F 0 ∧
      ((∃ α ∈ Icc (0 : ℝ) 1, ∃ s1 s2 : ℝ, t0 ≤ s1 ∧ s1 < s2 ∧ s2 ≤ T ∧ K α s1 < K α s2 ∧
          ∀ s ∈ Icc s1 s2, 0 < ∫ u in t0..s, h u) → F 1 < F 0) := by
  have hderiv : ∀ α ∈ Icc (0 : ℝ) 1, ∫ s in t0..T, K α s * h s ≤ 0 := fun α hα =>
    integral_kernel_nonpos hT (hKmono α hα) (hKnonpos α hα) hh hΔ
  have hanti : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun α hα => (lemma15 α hα).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun α hα => (lemma15 α (Ioo_subset_Icc_self hα)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro α hα
      rw [(lemma15 α (Ioo_subset_Icc_self hα)).deriv]
      exact hderiv α (Ioo_subset_Icc_self hα)
  have h01 : F 1 ≤ F 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  refine ⟨h01, fun ⟨α, hα, s1, s2, hs1, hs12, hs2, hKs, hpos⟩ => ?_⟩
  by_contra hlt
  have heq : F 1 = F 0 := le_antisymm h01 (not_lt.mp hlt)
  -- `F` is constant on `[0, 1]`, so its derivative at `α` within `[0, 1]` is zero
  have hconst : ∀ x ∈ Icc (0 : ℝ) 1, F x = F 0 := fun x hx =>
    le_antisymm (hanti ⟨le_rfl, zero_le_one⟩ hx hx.1)
      (heq ▸ hanti hx ⟨zero_le_one, le_rfl⟩ hx.2)
  have hd0 : HasDerivWithinAt F 0 (Icc 0 1) α :=
    (hasDerivWithinAt_const α (Icc (0 : ℝ) 1) (F 0)).congr (fun x hx => hconst x hx)
      (hconst α hα)
  have huniq := (uniqueDiffOn_Icc zero_lt_one α hα).eq_deriv _
    (lemma15 α hα).hasDerivWithinAt hd0
  have hneg := integral_kernel_neg (hKmono α hα) (hKnonpos α hα) hh hΔ hs1 hs12 hs2 hKs hpos
  linarith

/-! ## Theorem 17, final step -/

/-- **Theorem 17, final step, from household consumption functions.** Suppose both economies
reach `t₀` with the same distribution `G` of households, where consumption is `c₁` and `c₂`,
that Proposition 16 orders them (`c₂ ≤ c₁` at every state), strictly on a set of positive mass
unless the rate paths agree, that the rates coincide at `t₀` (continuity, Lemma 13) and that both
markets clear at `t₀`. Then the rate paths agree. -/
theorem theorem17_of_households {Ω : Type*} [MeasurableSpace Ω] {G : Measure Ω}
    [IsProbabilityMeasure G] {c1 c2 : Ω → ℝ} (hc1 : Integrable c1 G) (hc2 : Integrable c2 G)
    {C1 C2 Y r1 r2 : ℝ → ℝ} {B t0 : ℝ}
    (lemma13 : r1 t0 = r2 t0)
    (clear1 : C1 t0 = Y t0 + r1 t0 * B) (clear2 : C2 t0 = Y t0 + r2 t0 * B)
    (agg1 : C1 t0 = ∫ x, c1 x ∂G) (agg2 : C2 t0 = ∫ x, c2 x ∂G)
    (paths_agree : Prop)
    (prop16 : ∀ x, c2 x ≤ c1 x)
    (prop16_strict : ¬ paths_agree → G {x | c2 x < c1 x} ≠ 0) : paths_agree := by
  refine theorem17_ordered lemma13 clear1 clear2 paths_agree fun hne => ?_
  rw [agg1, agg2]
  have hle : c2 ≤ᵐ[G] c1 := ae_of_all _ prop16
  have hnn : 0 ≤ᵐ[G] fun x => c1 x - c2 x := hle.mono fun x hx => sub_nonneg.mpr hx
  have hpos : 0 < ∫ x, (c1 x - c2 x) ∂G := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hc1.sub hc2)]
    have : Function.support (fun x => c1 x - c2 x) = {x | c2 x < c1 x} := by
      ext x; simp [sub_ne_zero, lt_iff_le_and_ne, prop16 x, eq_comm]
    rw [this]
    exact pos_iff_ne_zero.mpr (prop16_strict hne)
  rw [integral_sub hc1 hc2] at hpos
  linarith

end MFG
