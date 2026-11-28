import Mathlib

/-!
# Lemma 18 (fixed points are equilibria)

The household layer supplies the law of motion of aggregate wealth,
`M(t) = B + ∫₀ᵗ (Y + r M - C)`, which the paper derives from the budget constraint and
Fubini's theorem. Given it, this file proves both directions of Lemma 18: a fixed point of
the map (4) keeps aggregate wealth at `B` (Gronwall), and aggregate wealth equal to `B`
makes the rate path a fixed point almost everywhere.
-/

namespace MFG

open Set MeasureTheory intervalIntegral

/-- Gronwall in integral form: a continuous `D` with `D(t) = ∫₀ᵗ k D` and `|k| ≤ L`
vanishes on `[0,T]`. -/
theorem gronwall_zero {T L : ℝ} {k D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 T)) (hkL : ∀ s, |k s| ≤ L)
    (hint : ∀ t ∈ Icc 0 T, D t = ∫ s in (0:ℝ)..t, k s * D s) :
    ∀ t ∈ Icc 0 T, D t = 0 := by
  have hL : 0 ≤ L := le_trans (abs_nonneg _) (hkL 0)
  by_cases hT : T < 0
  · intro t ht; exact absurd (le_trans ht.1 ht.2) (not_le.mpr hT)
  push Not at hT
  obtain ⟨S, hS⟩ : ∃ S, ∀ t ∈ Icc (0:ℝ) T, |D t| ≤ S := by
    obtain ⟨S, hS⟩ := (isCompact_Icc.image_of_continuousOn hD.abs).isBounded.bddAbove
    exact ⟨S, fun t ht => hS ⟨t, ht, rfl⟩⟩
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0 ⟨le_refl 0, hT⟩)
  have step : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) T, |D t| ≤ S * (L * t) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hS t ht
    | succ n ih =>
      intro t ht
      rw [hint t ht]
      have hbound : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 t →
          ‖k s * D s‖ ≤ L * (S * (L * s) ^ n / n.factorial) := by
        refine Filter.Eventually.of_forall (fun s hs => ?_)
        have hsI : s ∈ Icc (0:ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hkL s) (ih s hsI) (abs_nonneg _) hL
      have hg : IntervalIntegrable (fun s => L * (S * (L * s) ^ n / n.factorial)) volume 0 t :=
        (by fun_prop : Continuous fun s : ℝ => L * (S * (L * s) ^ n / n.factorial)).intervalIntegrable _ _
      have h := norm_integral_le_of_norm_le ht.1 hbound hg
      rw [Real.norm_eq_abs] at h
      refine le_trans h (le_of_eq ?_)
      have e : (fun s : ℝ => L * (S * (L * s) ^ n / n.factorial))
          = fun s => (L * S * L ^ n / n.factorial) * s ^ n := by
        ext s; rw [mul_pow]; ring
      rw [e, intervalIntegral.integral_const_mul, integral_pow]
      rw [Nat.factorial_succ]; push_cast
      field_simp
      ring
  intro t ht
  have hlim : Filter.Tendsto (fun n : ℕ => S * ((L * t) ^ n / n.factorial)) Filter.atTop
      (nhds (S * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (L * t)).const_mul S
  rw [mul_zero] at hlim
  have hle : |D t| ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => by
    have := step n t ht; rwa [mul_div_assoc] at this)
  exact abs_nonpos_iff.mp hle

/-- **Lemma 18, fixed points are equilibria.** If aggregate wealth follows the law of motion
and `Φ(r) = r` almost everywhere, with `r` and `m_r` bounded, then `M_r ≡ B`. -/
theorem lemma18_fixed_point_clears
    {T B L : ℝ} (hB : 0 < B) {r m C Y M : ℝ → ℝ}
    (hrm : ∀ s, |r s - m s| ≤ L)
    (hM : ContinuousOn M (Icc 0 T))
    (lawOfMotion : ∀ t ∈ Icc 0 T, M t = B + ∫ s in (0:ℝ)..t, (Y s + r s * M s - C s))
    (hfix : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 T →
      r s = (C s - Y s - m s * (M s - B)) / B) :
    ∀ t ∈ Icc 0 T, M t = B := by
  have hD : ContinuousOn (fun t => M t - B) (Icc 0 T) := hM.sub continuousOn_const
  have key := gronwall_zero (k := fun s => r s - m s) hD hrm (fun t ht => by
    rw [lawOfMotion t ht, add_sub_cancel_left]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfix] with s hs hsI
    rw [uIoc_of_le ht.1] at hsI
    have hsT : s ∈ Ioc 0 T := ⟨hsI.1, le_trans hsI.2 ht.2⟩
    have h := hs hsT
    rw [eq_div_iff hB.ne'] at h
    linarith [h])
  intro t ht; linarith [key t ht]

/-- **Lemma 18, equilibria are fixed points.** If aggregate wealth stays at `B` on `[0,T]`,
then `C = Y + r B` almost everywhere on `[0,T]`, so the map (4) returns `r`. -/
theorem lemma18_clearing_fixed_point
    {T B : ℝ} (hB : 0 < B) {r m C Y M : ℝ → ℝ}
    (hint : IntervalIntegrable (fun s => Y s + r s * M s - C s) volume 0 T)
    (lawOfMotion : ∀ t ∈ Icc 0 T, M t = B + ∫ s in (0:ℝ)..t, (Y s + r s * M s - C s))
    (hclear : ∀ t ∈ Icc 0 T, M t = B) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo 0 T →
      r s = (C s - Y s - m s * (M s - B)) / B := by
  have hT0 : ∀ t ∈ Icc 0 T, ∫ s in (0:ℝ)..t, (Y s + r s * M s - C s) = 0 := fun t ht => by
    have := lawOfMotion t ht; rw [hclear t ht] at this; linarith
  filter_upwards [hint.ae_hasDerivAt_integral] with s hs hsI
  have hsI' : s ∈ Icc 0 T := ⟨hsI.1.le, hsI.2.le⟩
  have hd := hs (by rw [uIcc_of_le (le_trans hsI.1.le hsI.2.le)]; exact hsI')
    0 (by rw [uIcc_of_le (le_trans hsI.1.le hsI.2.le)]; exact ⟨le_refl 0, (le_trans hsI.1.le hsI.2.le)⟩)
  have hzero : HasDerivAt (fun x => ∫ t in (0:ℝ)..x, (Y t + r t * M t - C t)) 0 s := by
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with x hx
    exact hT0 x ⟨hx.1.le, hx.2.le⟩
  have h := hd.unique hzero
  rw [hclear s hsI'] at h
  rw [hclear s hsI', sub_self, mul_zero, sub_zero, eq_div_iff hB.ne']
  linarith

end MFG
