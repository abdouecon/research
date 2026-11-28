import Mathlib

/-!
# The Skorokhod reflection on one path (the core of Step 2 of the proof of Lemma 25)

Let `G(σ) = G₀ + ∫₀^σ φ` with `G₀ ≤ 0` and `φ` integrable on `[0, S]`, and let
`ℓ(σ) = sup_{τ ∈ [0, σ]} max(G(τ), 0)` be the running maximum of its positive part. In Step 2,
`G = g - x^Δ + Δ` is the distance by which the shifted path falls below the limit, and `ℓ` is the
regulator, so that `x̃ = x^Δ - Δ + ℓ` stays above the limit.

* `runMax_ge`: `ℓ ≥ G`, so the reflected path stays above the limit.
* `runMax_le_of_le`: if `G ≤ B` then `ℓ ≤ max(B, 0)`, so `ℓ ≤ Δ`.
* `runMax_eq_integral`: `ℓ(σ) = ∫₀^σ 𝟙{ℓ = G} φ⁺`: the regulator increases only when the
  reflected path is at the limit, at the rate `φ⁺`. In Step 2 this rate is the cut in
  consumption at the limit, so the reflected plan consumes `min(c, y + r a̲)` there.
-/

namespace MFG.Skorokhod

open MeasureTheory Set Real Filter Topology

/-- Absolute continuity is inherited from a function whose increments are larger. -/
lemma ac_of_dist_le {f g : ℝ → ℝ} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  unfold AbsolutelyContinuousOnInterval at *
  refine squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg)
    ?_ hg
  rw [eventually_inf_principal]
  exact Eventually.of_forall fun E hE =>
    Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2

/-- The running maximum of the positive part on `[0, σ]`. -/
noncomputable def runMax (G : ℝ → ℝ) (σ : ℝ) : ℝ := sSup ((fun τ => max (G τ) 0) '' Icc 0 σ)

variable {G : ℝ → ℝ} {S : ℝ}

lemma bdd_image (hG : ContinuousOn G (Icc 0 S)) {σ : ℝ} (hσ : σ ≤ S) :
    BddAbove ((fun τ => max (G τ) 0) '' Icc 0 σ) :=
  (isCompact_Icc.image_of_continuousOn
    (ContinuousOn.sup (hG.mono (Icc_subset_Icc le_rfl hσ)) continuousOn_const)).bddAbove

lemma le_runMax (hG : ContinuousOn G (Icc 0 S)) {σ τ : ℝ} (hσ : σ ≤ S) (hτ : τ ∈ Icc 0 σ) :
    max (G τ) 0 ≤ runMax G σ :=
  le_csSup (bdd_image hG hσ) ⟨τ, hτ, rfl⟩

lemma runMax_le {σ B : ℝ} (hσ : 0 ≤ σ) (h : ∀ τ ∈ Icc 0 σ, max (G τ) 0 ≤ B) :
    runMax G σ ≤ B :=
  csSup_le ⟨_, ⟨0, ⟨le_rfl, hσ⟩, rfl⟩⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact h τ hτ)

lemma runMax_nonneg (hG : ContinuousOn G (Icc 0 S)) {σ : ℝ} (hσ : 0 ≤ σ) (hσS : σ ≤ S) :
    0 ≤ runMax G σ :=
  le_trans (le_max_right _ _) (le_runMax hG hσS ⟨le_rfl, hσ⟩)

/-- The regulator keeps the reflected path above the limit. -/
lemma runMax_ge (hG : ContinuousOn G (Icc 0 S)) {σ : ℝ} (hσ : 0 ≤ σ) (hσS : σ ≤ S) :
    G σ ≤ runMax G σ :=
  le_trans (le_max_left _ _) (le_runMax hG hσS ⟨hσ, le_rfl⟩)

/-- The regulator is at most the largest shortfall. -/
lemma runMax_le_of_le {σ B : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B) (h : ∀ τ ∈ Icc 0 σ, G τ ≤ B) :
    runMax G σ ≤ B :=
  runMax_le hσ fun τ hτ => max_le (h τ hτ) hB

lemma runMax_mono (hG : ContinuousOn G (Icc 0 S)) {σ σ' : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ σ')
    (hS : σ' ≤ S) : runMax G σ ≤ runMax G σ' :=
  runMax_le h0 fun _ hτ => le_runMax hG hS ⟨hτ.1, le_trans hτ.2 h⟩

lemma runMax_zero (hG : ContinuousOn G (Icc 0 S)) (hS : 0 ≤ S) :
    runMax G 0 = max (G 0) 0 := by
  apply le_antisymm
  · exact runMax_le le_rfl fun _ hτ => by rw [show _ = (0:ℝ) from le_antisymm hτ.2 hτ.1]
  · exact le_runMax hG hS ⟨le_rfl, le_rfl⟩

section Integral

variable {G0 : ℝ} {φ : ℝ → ℝ}

/-- `G(σ) = G₀ + ∫₀^σ φ`. -/
noncomputable def prim (G0 : ℝ) (φ : ℝ → ℝ) (σ : ℝ) : ℝ := G0 + ∫ s in (0:ℝ)..σ, φ s

lemma continuousOn_prim (hφ : IntervalIntegrable φ volume 0 S) :
    ContinuousOn (prim G0 φ) (Icc 0 S) := by
  have h0 : (0:ℝ) ∈ uIcc 0 S := left_mem_uIcc
  have := (hφ.absolutelyContinuousOnInterval_intervalIntegral h0).continuousOn
  have hsub : Icc 0 S ⊆ uIcc 0 S := Icc_subset_uIcc
  exact continuousOn_const.add (this.mono hsub)

lemma intervalIntegrable_sub {a : ℝ} (hφ : IntervalIntegrable φ volume 0 S) (ha : a ∈ Icc 0 S) :
    IntervalIntegrable φ volume 0 a := by
  refine hφ.mono_set ?_
  rw [uIcc_of_le ha.1, uIcc_of_le (le_trans ha.1 ha.2)]
  exact Icc_subset_Icc le_rfl ha.2

lemma prim_sub {a b : ℝ} (hφ : IntervalIntegrable φ volume 0 S) (ha : a ∈ Icc 0 S)
    (hb : b ∈ Icc 0 S) : prim G0 φ b - prim G0 φ a = ∫ s in a..b, φ s := by
  unfold prim
  have h1 := intervalIntegrable_sub hφ ha
  have h2 := intervalIntegrable_sub hφ hb
  rw [← intervalIntegral.integral_interval_sub_left h2 h1]; ring

lemma intervalIntegrable_pos (hφ : IntervalIntegrable φ volume 0 S) :
    IntervalIntegrable (fun s => max (φ s) 0) volume 0 S := by
  have : (fun s => max (φ s) 0) = fun s => (|φ s| + φ s) / 2 := by
    funext s; rcases le_total 0 (φ s) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [this]
  exact (hφ.abs.add hφ).div_const 2

/-- The increment of the regulator over `[a, b]` is at most `∫ₐᵇ φ⁺`. -/
lemma runMax_sub_le (hφ : IntervalIntegrable φ volume 0 S) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ S) :
    runMax (prim G0 φ) b ≤ runMax (prim G0 φ) a + ∫ s in a..b, max (φ s) 0 := by
  have hG := continuousOn_prim (G0 := G0) hφ
  have hpos := intervalIntegrable_pos hφ
  have hsub : uIcc a b ⊆ uIcc 0 S := by
    rw [uIcc_of_le hab, uIcc_of_le (le_trans (le_trans ha hab) hb)]
    exact Icc_subset_Icc ha hb
  have hI0 : 0 ≤ ∫ s in a..b, max (φ s) 0 :=
    intervalIntegral.integral_nonneg hab fun s _ => le_max_right _ _
  have hra := runMax_nonneg hG ha (le_trans hab hb)
  refine runMax_le (le_trans ha hab) fun τ hτ => ?_
  by_cases hτa : τ ≤ a
  · exact le_trans (le_runMax hG (le_trans hab hb) ⟨hτ.1, hτa⟩) (by linarith)
  · push Not at hτa
    have hτS : τ ∈ Icc 0 S := ⟨hτ.1, le_trans hτ.2 hb⟩
    have haS : a ∈ Icc 0 S := ⟨ha, le_trans hab hb⟩
    have h1 := prim_sub (G0 := G0) hφ haS hτS
    have h2 : ∫ s in a..τ, φ s ≤ ∫ s in a..b, max (φ s) 0 := by
      calc ∫ s in a..τ, φ s ≤ ∫ s in a..τ, max (φ s) 0 :=
            intervalIntegral.integral_mono_on hτa.le (hφ.mono_set (by
              rw [uIcc_of_le hτa.le]; exact le_trans (Icc_subset_Icc le_rfl hτ.2)
                (by rw [← uIcc_of_le hab]; exact hsub)))
              (hpos.mono_set (by
              rw [uIcc_of_le hτa.le]; exact le_trans (Icc_subset_Icc le_rfl hτ.2)
                (by rw [← uIcc_of_le hab]; exact hsub)))
              fun s _ => le_max_left _ _
        _ ≤ ∫ s in a..b, max (φ s) 0 := by
            have e := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := τ) (c := b)
              (μ := volume) (f := fun s => max (φ s) 0)
              (hpos.mono_set (by
                rw [uIcc_of_le hτa.le]; exact le_trans (Icc_subset_Icc le_rfl hτ.2)
                  (by rw [← uIcc_of_le hab]; exact hsub)))
              (hpos.mono_set (by
                rw [uIcc_of_le hτ.2]; exact le_trans (Icc_subset_Icc hτa.le le_rfl)
                  (by rw [← uIcc_of_le hab]; exact hsub)))
            have : 0 ≤ ∫ s in τ..b, max (φ s) 0 :=
              intervalIntegral.integral_nonneg hτ.2 fun s _ => le_max_right _ _
            linarith
    have hGa := runMax_ge hG ha (le_trans hab hb)
    exact max_le (by linarith) (by linarith)

/-- The regulator is absolutely continuous on `[0, S]`. -/
lemma ac_runMax (hφ : IntervalIntegrable φ volume 0 S) (hS : 0 ≤ S) :
    AbsolutelyContinuousOnInterval (runMax (prim G0 φ)) 0 S := by
  have hpos := intervalIntegrable_pos hφ
  have hF := hpos.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  refine ac_of_dist_le hF fun x hx y hy => ?_
  rw [uIcc_of_le hS] at hx hy
  rw [Real.dist_eq, Real.dist_eq]
  have key : ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S, y ≤ x →
      |runMax (prim G0 φ) x - runMax (prim G0 φ) y| ≤
        |(∫ v in (0:ℝ)..x, max (φ v) 0) - ∫ v in (0:ℝ)..y, max (φ v) 0| := by
    intro x hx y hy hxy
    have h1 := runMax_sub_le (G0 := G0) hφ hy.1 hxy hx.2
    have h2 := runMax_mono (continuousOn_prim (G0 := G0) hφ) hy.1 hxy hx.2
    have h3 : (∫ v in (0:ℝ)..x, max (φ v) 0) - ∫ v in (0:ℝ)..y, max (φ v) 0 =
        ∫ v in y..x, max (φ v) 0 :=
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_sub hpos hx)
        (intervalIntegrable_sub hpos hy)
    have h4 : 0 ≤ ∫ v in y..x, max (φ v) 0 :=
      intervalIntegral.integral_nonneg hxy fun _ _ => le_max_right _ _
    rw [h3, abs_of_nonneg (by linarith), abs_of_nonneg h4]
    linarith
  rcases le_total y x with hxy | hxy
  · exact key x hx y hy hxy
  · rw [abs_sub_comm, abs_sub_comm (∫ v in (0:ℝ)..x, max (φ v) 0)]
    exact key y hy x hx hxy

/-- Off the contact set the regulator is constant to the right. -/
lemma runMax_eventually_const (hG : ContinuousOn G (Icc 0 S)) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσS : σ < S) (hlt : G σ < runMax G σ) :
    ∀ᶠ τ in 𝓝[>] σ, runMax G τ = runMax G σ := by
  have hc : ContinuousWithinAt G (Icc 0 S) σ := hG σ ⟨hσ0, hσS.le⟩
  have hev : ∀ᶠ τ in 𝓝[Icc 0 S] σ, G τ < runMax G σ := hc.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hr0 := runMax_nonneg hG hσ0 hσS.le
  filter_upwards [Ioo_mem_nhdsGT (show σ < min (σ + ε) S from lt_min (by linarith) hσS)]
    with τ hτ
  have hτS : τ ≤ S := le_trans hτ.2.le (min_le_right _ _)
  apply le_antisymm
  · refine runMax_le (by linarith [hτ.1]) fun s hs => ?_
    by_cases hsσ : s ≤ σ
    · exact le_runMax hG hσS.le ⟨hs.1, hsσ⟩
    · push Not at hsσ
      have hsS : s ∈ Icc 0 S := ⟨hs.1, le_trans hs.2 hτS⟩
      have hd : dist s σ < ε := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have := lt_of_le_of_lt hs.2 (lt_of_lt_of_le hτ.2 (min_le_left _ _))
        linarith
      exact max_le (hball hd hsS).le hr0
  · exact runMax_mono hG hσ0 hτ.1.le hτS

/-- The derivative of the regulator: `φ⁺` on the contact set `{ℓ = G}`, and `0` off it. -/
lemma deriv_runMax_ae (hφ : IntervalIntegrable φ volume 0 S) (hS : 0 ≤ S) :
    ∀ᵐ σ, σ ∈ Ioo 0 S → deriv (runMax (prim G0 φ)) σ =
      if runMax (prim G0 φ) σ = prim G0 φ σ then max (φ σ) 0 else 0 := by
  have hG := continuousOn_prim (G0 := G0) hφ
  filter_upwards [(ac_runMax (G0 := G0) hφ hS).ae_differentiableAt, hφ.ae_hasDerivAt_integral]
    with σ hdiff hderG hσ
  have hσu : σ ∈ uIcc 0 S := by rw [uIcc_of_le hS]; exact ⟨hσ.1.le, hσ.2.le⟩
  have hℓ := (hdiff hσu).hasDerivAt
  have hGd : HasDerivAt (prim G0 φ) (φ σ) σ := by
    have := (hderG hσu 0 left_mem_uIcc).const_add G0
    exact this
  set ℓ := runMax (prim G0 φ)
  -- slopes of `ℓ` to the right of `σ` are nonnegative
  have hslope := hℓ.tendsto_slope_zero_right
  split_ifs with hc
  · have hmin : IsLocalMin (fun τ => ℓ τ - prim G0 φ τ) σ := by
      filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with τ hτ
      simp only [hc, sub_self]
      have := runMax_ge hG hτ.1.le hτ.2.le
      linarith
    have h0 := hmin.hasDerivAt_eq_zero (hℓ.sub hGd)
    have hnn : 0 ≤ deriv ℓ σ := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < S - σ by linarith [hσ.2]), self_mem_nhdsWithin]
        with t ht htpos
      have := runMax_mono hG hσ.1.le (show σ ≤ σ + t by linarith [ht.1]) (by linarith [ht.2])
      simp only [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (by linarith)
    rw [max_eq_left (by linarith)]
    linarith
  · have hlt : prim G0 φ σ < ℓ σ :=
      lt_of_le_of_ne (runMax_ge hG hσ.1.le hσ.2.le) (Ne.symm hc)
    have hconst : ∀ᶠ τ in 𝓝[>] σ, ℓ τ = ℓ σ := runMax_eventually_const hG hσ.1.le hσ.2 hlt
    have hzero : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (ℓ (σ + t) - ℓ σ) = 0 := by
      have hmap : Tendsto (fun t => σ + t) (𝓝[>] (0:ℝ)) (𝓝[>] σ) := by
        have h1 : Tendsto (fun t => σ + t) (𝓝 (0:ℝ)) (𝓝 σ) :=
          (continuous_const.add continuous_id : Continuous fun t : ℝ => σ + t).tendsto' 0 σ
            (by simp)
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (h1.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [mem_Ioi] at ht ⊢; linarith
      filter_upwards [hmap.eventually hconst] with t ht
      rw [ht, sub_self, smul_zero]
    exact tendsto_nhds_unique hslope (tendsto_const_nhds.congr' (hzero.mono fun t ht => ht.symm))

/-- **The Skorokhod identity.** The regulator increases only on the contact set `{ℓ = G}`, at the
rate `φ⁺`: `ℓ(σ) = ∫₀^σ 𝟙{ℓ = G} φ⁺` for `σ ∈ [0, S]`, when `G₀ ≤ 0`. -/
theorem runMax_eq_integral (hφ : IntervalIntegrable φ volume 0 S) (hS : 0 ≤ S) (hG0 : G0 ≤ 0)
    {σ : ℝ} (hσ : σ ∈ Icc 0 S) :
    runMax (prim G0 φ) σ = ∫ τ in (0:ℝ)..σ,
      (if runMax (prim G0 φ) τ = prim G0 φ τ then max (φ τ) 0 else 0) := by
  have hac := (ac_runMax (G0 := G0) hφ hS).mono (c := 0) (d := σ) (by
    rw [uIcc_of_le hσ.1, uIcc_of_le hS]; exact Icc_subset_Icc le_rfl hσ.2)
  have hftc := hac.integral_deriv_eq_sub
  have h0 : runMax (prim G0 φ) 0 = 0 := by
    rw [runMax_zero (continuousOn_prim hφ) hS]
    simp [prim, hG0]
  rw [h0, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  have hS' : ∀ᵐ x : ℝ, x ≠ S := by simp [ae_iff, measure_singleton]
  filter_upwards [deriv_runMax_ae (G0 := G0) hφ hS, hS'] with x hx hxS hxI
  rw [uIoc_of_le hσ.1] at hxI
  exact hx ⟨hxI.1, lt_of_le_of_ne (le_trans hxI.2 hσ.2) hxS⟩

end Integral

end MFG.Skorokhod
