import Mathlib

/-!
# Schwarz's theorem and continuous partial derivatives

Two facts of real analysis for functions of two real variables, used to derive the mixed and
third derivatives of the value function from part (a) of Assumption 2.

* `hasDerivAt_mixed_of_continuousAt`: **Schwarz's theorem** in the form of Rudin, *Principles of
  Mathematical Analysis*, Theorem 9.41. If `∂₁f`, `∂₂f` and `∂₂∂₁f` exist on an open set and
  `∂₂∂₁f` is continuous at `p`, then `∂₁∂₂f(p)` exists and equals `∂₂∂₁f(p)`.
* `hasFDerivAt_of_partials`, `contDiffOn_of_partials`: if both partial derivatives exist and are
  continuous on an open set, the function is (Fréchet) differentiable there, with derivative
  `(h, k) ↦ ∂₁f h + ∂₂f k`, and continuously differentiable (Mathlib's
  `hasStrictFDerivAt_uncurry_coprod`).
-/

namespace MFG

open Set Filter Topology Metric

/-- **Schwarz's theorem** (Rudin, Theorem 9.41). Let `f` have partial derivatives `f1 = ∂₁f` and
`f2 = ∂₂f` on an open set `U`, and let `f1` have a partial derivative `f12 = ∂₂∂₁f` on `U` that
is continuous at `p ∈ U`. Then `f2` has a partial derivative in the first variable at `p`, equal
to `f12 p`: `∂₁∂₂f(p) = ∂₂∂₁f(p)`. -/
theorem hasDerivAt_mixed_of_continuousAt {f f1 f2 f12 : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ U)
    (h1 : ∀ q ∈ U, HasDerivAt (fun x => f x q.2) (f1 q.1 q.2) q.1)
    (h2 : ∀ q ∈ U, HasDerivAt (fun y => f q.1 y) (f2 q.1 q.2) q.2)
    (h12 : ∀ q ∈ U, HasDerivAt (fun y => f1 q.1 y) (f12 q.1 q.2) q.2)
    (hc : ContinuousAt (fun q : ℝ × ℝ => f12 q.1 q.2) p) :
    HasDerivAt (fun x => f2 x p.2) (f12 p.1 p.2) p.1 := by
  obtain ⟨a, b⟩ := p
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set m := f12 a b with hm
  -- a box around `(a, b)` inside `U` on which `f12` stays within `ε` of `m`
  have hev : ∀ᶠ q in 𝓝 (a, b), q ∈ U ∧ |f12 q.1 q.2 - m| ≤ ε := by
    refine (hU.eventually_mem hp).and ?_
    have h := hc.eventually (Metric.closedBall_mem_nhds (f12 a b) hε)
    filter_upwards [h] with q hq
    rw [Real.dist_eq] at hq
    exact hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hbox : ∀ x y, x ∈ ball a δ → y ∈ ball b δ → (x, y) ∈ U ∧ |f12 x y - m| ≤ ε := by
    intro x y hx hy
    apply hball
    rw [Prod.dist_eq]
    exact max_lt hx hy
  have hshift : ∀ (c k : ℝ), k ∈ ball (0 : ℝ) δ → c + k ∈ ball c δ := by
    intro c k hk
    rw [mem_ball, Real.dist_eq] at hk ⊢
    simpa using hk
  -- Step A: the mean value inequality in the second variable for `f1 - m y`
  have stepA : ∀ x ∈ ball a δ, ∀ k ∈ ball (0 : ℝ) δ,
      |f1 x (b + k) - f1 x b - m * k| ≤ ε * |k| := by
    intro x hx k hk
    have hderiv : ∀ y ∈ ball b δ, HasDerivWithinAt (fun y => f1 x y - m * y) (f12 x y - m)
        (ball b δ) y := by
      intro y hy
      have hd := h12 (x, y) (hbox x y hx hy).1
      have hl : HasDerivAt (fun y : ℝ => m * y) m y := by
        simpa using (hasDerivAt_id y).const_mul m
      exact (hd.sub hl).hasDerivWithinAt
    have hbound : ∀ y ∈ ball b δ, ‖f12 x y - m‖ ≤ ε := fun y hy => by
      rw [Real.norm_eq_abs]; exact (hbox x y hx hy).2
    have h := (convex_ball b δ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (mem_ball_self hδ) (hshift b k hk)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at h
    have e : f1 x (b + k) - m * (b + k) - (f1 x b - m * b) = f1 x (b + k) - f1 x b - m * k := by
      ring
    rwa [e] at h
  -- Step B: the mean value inequality in the first variable for the difference in `y`
  have stepB : ∀ h ∈ ball (0 : ℝ) δ, ∀ k ∈ ball (0 : ℝ) δ,
      |(f (a + h) (b + k) - f (a + h) b - f a (b + k) + f a b) - m * k * h| ≤
        ε * |k| * |h| := by
    intro h hh k hk
    have hbk := hshift b k hk
    have hb : b ∈ ball b δ := mem_ball_self hδ
    have hderiv : ∀ x ∈ ball a δ, HasDerivWithinAt
        (fun x => f x (b + k) - f x b - m * k * x) (f1 x (b + k) - f1 x b - m * k)
        (ball a δ) x := by
      intro x hx
      have hA := h1 (x, b + k) (hbox x (b + k) hx hbk).1
      have hB := h1 (x, b) (hbox x b hx hb).1
      have hl : HasDerivAt (fun x : ℝ => m * k * x) (m * k) x := by
        simpa using (hasDerivAt_id x).const_mul (m * k)
      exact ((hA.sub hB).sub hl).hasDerivWithinAt
    have hbound : ∀ x ∈ ball a δ, ‖f1 x (b + k) - f1 x b - m * k‖ ≤ ε * |k| := fun x hx => by
      rw [Real.norm_eq_abs]; exact stepA x hx k hk
    have h' := (convex_ball a δ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (mem_ball_self hδ) (hshift a h hh)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at h'
    have e : f (a + h) (b + k) - f (a + h) b - m * k * (a + h) - (f a (b + k) - f a b - m * k * a) =
        (f (a + h) (b + k) - f (a + h) b - f a (b + k) + f a b) - m * k * h := by ring
    rwa [e] at h'
  -- Step C: let `k → 0`
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with h hh
  have hah := hshift a h hh
  have hb : b ∈ ball b δ := mem_ball_self hδ
  have hlim : Tendsto (fun k => k⁻¹ * (f (a + h) (b + k) - f (a + h) b - f a (b + k) + f a b))
      (𝓝[≠] 0) (𝓝 (f2 (a + h) b - f2 a b)) := by
    have hA := (h2 (a + h, b) (hbox (a + h) b hah hb).1).tendsto_slope_zero
    have hB := (h2 (a, b) hp).tendsto_slope_zero
    refine (hA.sub hB).congr' (Eventually.of_forall fun k => ?_)
    simp only [smul_eq_mul]
    ring
  have hbd : ∀ᶠ k in 𝓝[≠] (0 : ℝ),
      |k⁻¹ * (f (a + h) (b + k) - f (a + h) b - f a (b + k) + f a b) - m * h| ≤ ε * |h| := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hδ)]
      with k hk0 hk
    have hk0' : k ≠ 0 := hk0
    have hkpos : 0 < |k| := abs_pos.mpr hk0'
    have hB := stepB h hh k hk
    have e : k⁻¹ * (f (a + h) (b + k) - f (a + h) b - f a (b + k) + f a b) - m * h =
        k⁻¹ * ((f (a + h) (b + k) - f (a + h) b - f a (b + k) + f a b) - m * k * h) := by
      field_simp
    rw [e, abs_mul, abs_inv]
    rw [inv_mul_le_iff₀ hkpos]
    calc |(f (a + h) (b + k) - f (a + h) b - f a (b + k) + f a b) - m * k * h|
        ≤ ε * |k| * |h| := hB
      _ = |k| * (ε * |h|) := by ring
  have hcont : Continuous fun z : ℝ => |z - m * h| := continuous_abs.comp
    (continuous_id.sub continuous_const)
  have hfin := le_of_tendsto (hcont.continuousAt.tendsto.comp hlim) hbd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have e : f2 (a + h) b - f2 a b - h * m = f2 (a + h) b - f2 a b - m * h := by ring
  rw [e]
  exact hfin

/-- **Continuous partial derivatives give the derivative.** If `f` has partial derivatives `f1`
and `f2` on an open set `U`, both continuous on `U`, then at every `p ∈ U` it is differentiable,
with derivative `(h, k) ↦ f1 p h + f2 p k`. -/
theorem hasFDerivAt_of_partials {f f1 f2 : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h1 : ∀ q ∈ U, HasDerivAt (fun x => f x q.2) (f1 q.1 q.2) q.1)
    (h2 : ∀ q ∈ U, HasDerivAt (fun y => f q.1 y) (f2 q.1 q.2) q.2)
    (hc1 : ContinuousOn (fun q : ℝ × ℝ => f1 q.1 q.2) U)
    (hc2 : ContinuousOn (fun q : ℝ × ℝ => f2 q.1 q.2) U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2)
      (f1 p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  have hU' : U ∈ 𝓝 p := hU.mem_nhds hp
  have hS : Continuous (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have hcf1 : ContinuousAt
      (fun q : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (f1 q.1 q.2)) p :=
    hS.continuousAt.comp (f := fun q : ℝ × ℝ => f1 q.1 q.2) (hc1.continuousAt hU')
  have hcf2 : ContinuousAt
      (fun q : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (f2 q.1 q.2)) p :=
    hS.continuousAt.comp (f := fun q : ℝ × ℝ => f2 q.1 q.2) (hc2.continuousAt hU')
  have key := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := f)
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (f1 x y))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (f2 x y))
    (Filter.eventually_of_mem hU' fun v hv => (h1 v hv).hasFDerivAt)
    (Filter.eventually_of_mem hU' fun v hv => (h2 v hv).hasFDerivAt) hcf1 hcf2
  have e : (ContinuousLinearMap.toSpanSingleton ℝ (f1 p.1 p.2)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (f2 p.1 p.2)) =
      f1 p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    simp
    ring
  have h : HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (f1 p.1 p.2)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (f2 p.1 p.2))) p := key.hasFDerivAt
  rw [e] at h
  exact h

/-- **Continuous partial derivatives give a `C¹` function** on an open set. -/
theorem contDiffOn_of_partials {f f1 f2 : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h1 : ∀ q ∈ U, HasDerivAt (fun x => f x q.2) (f1 q.1 q.2) q.1)
    (h2 : ∀ q ∈ U, HasDerivAt (fun y => f q.1 y) (f2 q.1 q.2) q.2)
    (hc1 : ContinuousOn (fun q : ℝ × ℝ => f1 q.1 q.2) U)
    (hc2 : ContinuousOn (fun q : ℝ × ℝ => f2 q.1 q.2) U) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => f q.1 q.2) U := by
  have hd : ∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2)
      (f1 p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := fun p hp => hasFDerivAt_of_partials hU h1 h2 hc1 hc2 hp
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine contDiffOn_zero.mpr ?_
  have hcont : ContinuousOn (fun p : ℝ × ℝ =>
      f1 p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      U :=
    (hc1.smul continuousOn_const).add (hc2.smul continuousOn_const)
  exact hcont.congr fun p hp => (hd p hp).fderiv

end MFG
