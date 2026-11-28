import MFGExistence.Prop16Band
import MFGExistence.Prop16

/-!
# Proposition 16 (gross substitutes at the starting date), for the model

`Model.prop16_of_lemma15`: with `a̲ = 0`, Proposition 16 (`Prop16Stmt`) follows from Lemma 15
(`Lemma15Stmt`). For continuous rate paths `r¹` and `r²` with `R²(t₀, t) ≥ R¹(t₀, t)` on
`[t₀, T]`, consumption at every state with `a > 0` at `t₀` is weakly lower under `r²`, and strictly
lower if `R²(t₀, t) > R¹(t₀, t)` at dates `t` arbitrarily close to `t₀`.

The paper differentiates consumption along the segment `r^α = r¹ + α (r² - r¹)` with the response
of Lemma 15. The proof of Lemma 15 gives the response for directions that vanish after some date
`T' < T` (it stops the household's path at `T'`), while `r² - r¹` need not vanish near `T`. The
proof here therefore has three steps:

* `prop16_near`: the paper's argument, for paths that coincide after some `T' < T`: along the
  segment, consumption has derivative `∫ K^α (r² - r¹)` with `K^α = G^α/u''(c^α) ≤ 0`
  nondecreasing (Lemma 15), and `prop16_of_kernel` integrates by parts; strictly, because `G` is
  strictly decreasing near `t₀`, where the household is above the limit.
* `prop16_weak`: the weak inequality for general paths, from paths `r²ₙ` that coincide with `r²`
  up to `Tₙ → T`, return to `r¹` linearly after `Tₙ` (slowly enough that `R²ₙ(t₀, ·) ≥ R¹(t₀, ·)`),
  and have `R²ₙ(t₀, ·) → R²(t₀, ·)` uniformly, and the continuity of consumption in the rate path
  (`cfun_tendsto`).
* `prop16_strict`: the strict inequality for general paths, through the path `r³` with
  `R³(t₀, ·) - R¹(t₀, ·) = ψ (R²(t₀, ·) - R¹(t₀, ·))` for a smooth cutoff `ψ` that is `1` near `t₀`
  and `0` before `T`: `c(r²) ≤ c(r³)` by `prop16_weak` and `c(r³) < c(r¹)` by `prop16_near`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

/-- **Proposition 16 for rate paths that coincide after some `T' < T`.** -/
theorem prop16_near {P : Primitives} (habar : P.abar = 0) (L15 : Lemma15Stmt P)
    {M1 M2 : Model} (h1 : M1.toPrimitives.SameEcon P) (h2 : M2.toPrimitives.SameEcon P)
    (hc1 : M1.ContPath) (hc2 : M2.ContPath) {T' : ℝ} (hT' : T' < P.T)
    (heq : ∀ s, T' ≤ s → M1.r s = M2.r s) {t0 : ℝ} (ht0 : t0 ∈ Ico 0 P.T)
    (hΔ : ∀ s ∈ Icc t0 P.T, ∫ u in t0..s, M1.r u ≤ ∫ u in t0..s, M2.r u) :
    Prop16Concl M1 M2 t0 := by
  have hT1 : M1.T = P.T := h1.2.2.2.2.2.2
  have hT2 : M2.T = P.T := h2.2.2.2.2.2.2
  have hrinf1 : M1.rinf = P.rinf := h1.2.2.2.2.2.1
  have hrinf2 : M2.rinf = P.rinf := h2.2.2.2.2.2.1
  have hT0 : t0 ≤ P.T := ht0.2.le
  -- the direction `h = r² - r¹`
  obtain ⟨h, hdef⟩ : ∃ h : ℝ → ℝ, h = fun s => M2.r s - M1.r s := ⟨_, rfl⟩
  have hhm : Measurable h := by rw [hdef]; exact M2.hr_meas.sub M1.hr_meas
  set H := M1.rhat + M2.rhat with hHdef
  have hH : ∀ s, |h s| ≤ H := fun s => by
    have e1 := M1.abs_r_le s; have e2 := M2.abs_r_le s
    rw [hdef]
    calc |M2.r s - M1.r s| ≤ |M2.r s| + |M1.r s| := abs_sub _ _
      _ ≤ H := by rw [hHdef]; linarith
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0)
  have hzero : ∀ s, T' ≤ s → h s = 0 := fun s hs => by rw [hdef]; simp only [heq s hs, sub_self]
  have c1 : ContinuousOn M1.r (Icc 0 P.T) := by rw [← hT1]; exact hc1.2
  have c2 : ContinuousOn M2.r (Icc 0 P.T) := by rw [← hT2]; exact hc2.2
  have hhc : ContinuousOn h (Icc 0 P.T) := by rw [hdef]; exact c2.sub c1
  have hhI : IntervalIntegrable h volume t0 P.T := intervalIntegrable_of_bdd_meas hhm hH _ _
  have hΔ' : ∀ s ∈ Icc t0 P.T, 0 ≤ ∫ u in t0..s, h u := fun s hs => by
    rw [hdef, intervalIntegral.integral_sub (M2.intervalIntegrable_r _ _)
      (M1.intervalIntegrable_r _ _)]
    linarith [hΔ s hs]
  -- the band of the segment
  set B := M1.rhat + 2 * H + |P.rinf| + 1 with hBdef
  have hB : |P.rinf| ≤ B := by have := M1.rhat_nonneg; rw [hBdef]; linarith
  have hseg_b : ∀ β ∈ Icc (-1 : ℝ) 2, ∀ s, |M1.r s + β * h s| ≤ B := fun β hβ s => by
    have h1s := M1.abs_r_le s
    have hβ' : |β| ≤ 2 := abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩
    have hhs := hH s
    calc |M1.r s + β * h s| ≤ |M1.r s| + |β| * |h s| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ M1.rhat + 2 * H := by nlinarith [abs_nonneg β, abs_nonneg (h s)]
      _ ≤ B := by rw [hBdef]; linarith [abs_nonneg P.rinf]
  -- the segment `r^β = r¹ + β (r² - r¹)`
  obtain ⟨seg, hseg⟩ : ∃ seg : ℝ → Model, seg = fun β =>
      ofRate P habar B hB (fun s => M1.r s + β * h s) (M1.hr_meas.add (measurable_const.mul hhm)) :=
    ⟨_, rfl⟩
  have hseg_r : ∀ β ∈ Icc (-1 : ℝ) 2, (seg β).r = fun s => M1.r s + β * h s := fun β hβ => by
    rw [hseg]; exact ofRate_r (hseg_b β hβ)
  have hseg_P : ∀ β, (seg β).toPrimitives.SameEcon P := fun β => by
    rw [hseg]; exact ofRate_sameEcon _ _ _ _ _ _
  have hseg_T : ∀ β, (seg β).T = P.T := fun β => by rw [hseg]; rfl
  have hseg_abar : ∀ β, (seg β).abar = 0 := fun β => by rw [hseg]; exact habar
  have hseg_rinf : ∀ β, (seg β).rinf = P.rinf := fun β => by rw [hseg]; rfl
  have hseg_γ : ∀ β, (seg β).γ = P.γ := fun β => by rw [hseg]; rfl
  have hseg_rlo : ∀ β, (seg β).rlo = -B := fun β => by rw [hseg]; rfl
  have hseg_rhi : ∀ β, (seg β).rhi = B := fun β => by rw [hseg]; rfl
  have hseg_cont : ∀ β ∈ Icc (-1 : ℝ) 2, (seg β).ContPath := fun β hβ => by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [hseg_T] at hs
      rw [hseg_r β hβ, hseg_rinf]
      have e1 : M1.r s = P.rinf := by rw [← hrinf1]; exact hc1.1 s (by rw [hT1]; exact hs)
      have e2 : M2.r s = P.rinf := by rw [← hrinf2]; exact hc2.1 s (by rw [hT2]; exact hs)
      simp only [hdef, e1, e2, sub_self, mul_zero, add_zero]
    · rw [hseg_r β hβ, hseg_T]
      exact c1.add (continuousOn_const.mul hhc)
  have hF0 : (seg 0).cfun = M1.cfun := by
    refine cfun_congr_econ ((hseg_P 0).trans h1.symm) ?_
    rw [hseg_r 0 ⟨by norm_num, by norm_num⟩]
    funext s; simp
  have hF1 : (seg 1).cfun = M2.cfun := by
    refine cfun_congr_econ ((hseg_P 1).trans h2.symm) ?_
    rw [hseg_r 1 ⟨by norm_num, by norm_num⟩]
    funext s; simp [hdef]
  -- the kernel argument at a state
  have key : ∀ j a, 0 < a → (seg 1).cfun j a t0 ≤ (seg 0).cfun j a t0 ∧
      ((∀ η > 0, ∃ s ∈ Ioo t0 (t0 + η), 0 < ∫ u in t0..s, h u) →
        (seg 1).cfun j a t0 < (seg 0).cfun j a t0) := by
    intro j a ha
    set F : ℝ → ℝ := fun β => (seg β).cfun j a t0 with hF
    have hderiv : ∀ α ∈ Icc (0 : ℝ) 1, ∃ K : ℝ → ℝ,
        HasDerivAt F (∫ s in t0..P.T, K s * h s) α ∧ MonotoneOn K (Icc t0 P.T) ∧
          (∀ s ∈ Icc t0 P.T, K s ≤ 0) ∧
          ∃ τ > 0, ∀ s1 s2, t0 ≤ s1 → s1 < s2 → s2 ≤ t0 + τ → s2 < P.T → K s1 < K s2 := by
      intro α hα
      have hα' : α ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
      obtain ⟨Mα, hMα⟩ : ∃ Mα, Mα = seg α := ⟨_, rfl⟩
      have hPα : Mα.toPrimitives.SameEcon P := hMα ▸ hseg_P α
      have hTα : Mα.T = P.T := hMα ▸ hseg_T α
      have habarα : Mα.abar = 0 := hMα ▸ hseg_abar α
      have hγα : Mα.γ = P.γ := hMα ▸ hseg_γ α
      have hcα : Mα.ContPath := hMα ▸ hseg_cont α hα'
      have hrα : Mα.r = fun s => M1.r s + α * h s := hMα ▸ hseg_r α hα'
      have hrloα : Mα.rlo = -B := hMα ▸ hseg_rlo α
      have hrhiα : Mα.rhi = B := hMα ▸ hseg_rhi α
      have ht0α : t0 < Mα.T := by rw [hTα]; exact ht0.2
      have haα : Mα.abar < a := by rw [habarα]; exact ha
      obtain ⟨c', hc'P, -, -, -, hcF, hcO, τ₀, -, -, hτ₀, -, -, -, -, -, hfloor⟩ :=
        Mα.opt_state_floor ht0α haα j
      obtain ⟨hD, hG0, hGanti, hGstrict⟩ := L15 Mα hPα hcα t0 ⟨ht0.1, ht0α⟩ a ha j
        (sec c' (a, j)) (hc'P.isPlan_sec _) hcF hcO
      set c := sec c' (a, j) with hc
      -- the direction `h` from `Mα`
      have hdir : Direction Mα.T h := by
        refine ⟨hhm, ⟨H, hH⟩, by rw [hTα]; exact hhc, fun s hs => ?_⟩
        rw [hTα] at hs
        exact hzero s (hT'.trans hs).le
      have hDα := hD h hdir ⟨T', by rw [hTα]; exact hT', hzero⟩
      -- `u''` at the state
      set u2 := -Mα.γ * Mα.cfun j a t0 ^ (-Mα.γ - 1) with hu2
      have hcpos : 0 < Mα.cfun j a t0 := Mα.cfun_pos ht0.1 ht0α haα j
      have hu2neg : u2 < 0 := by
        have := rpow_pos_of_pos hcpos (-Mα.γ - 1)
        have hγ : 0 < Mα.γ := Mα.hγ
        rw [hu2]; nlinarith
      -- the perturbation of `Mα` in the direction `h` moves along the segment
      have hev : (fun ε => (Mα.pert h hdir.meas ε).cfun j a t0) =ᶠ[𝓝 0] fun ε => F (α + ε) := by
        filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
          (show (0 : ℝ) < 1 by norm_num)] with ε hε
        have hβ : α + ε ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hα.1, hε.1], by linarith [hα.2, hε.2]⟩
        have hr : (Mα.pert h hdir.meas ε).r = (seg (α + ε)).r := by
          rw [hseg_r _ hβ]
          funext s
          have hw := Mα.wband_pos
          have hb := abs_le.mp (hseg_b _ hβ s)
          change max (Mα.rlo - Mα.wband) (min (Mα.rhi + Mα.wband) (Mα.r s + ε * h s)) = _
          rw [hrα, hrloα, hrhiα]
          have e : M1.r s + α * h s + ε * h s = M1.r s + (α + ε) * h s := by ring
          simp only [e]
          exact clip_eq (by linarith [hb.1]) (by linarith [hb.2])
        have hP' : (Mα.pert h hdir.meas ε).toPrimitives.SameEcon (seg (α + ε)).toPrimitives :=
          (Mα.widen_sameEcon.trans hPα).trans (hseg_P (α + ε)).symm
        simp only [hF]
        rw [cfun_congr_econ hP' hr]
      have hFα : HasDerivAt F ((∫ s in t0..P.T, h s * Mα.Gker t0 a j c (s - t0)) / u2) α := by
        have hshift : HasDerivAt (fun ε => F (α + ε))
            ((∫ s in t0..P.T, h s * Mα.Gker t0 a j c (s - t0)) / u2) (α - α) := by
          rw [sub_self, ← hTα]
          exact hDα.congr_of_eventuallyEq hev.symm
        have := hshift.comp_sub_const α α
        simp only [add_sub_cancel] at this
        exact this
      -- the wealth of the household stays above `a / 2` on `[0, τ₀]`
      have halive : ∀ σ' ∈ Icc 0 τ₀, 0 < Mα.P j {ω | Mα.Alive t0 a j c σ' ω} := by
        intro σ' hσ'
        have hae : ∀ᵐ ω ∂(Mα.P j), ω ∈ {ω | Mα.Alive t0 a j c σ' ω} := by
          filter_upwards [hfloor] with ω hω u hu
          have := hω u ⟨hu.1, hu.2.trans hσ'.2⟩
          change Mα.abar < wealth Mα.y (Mα.Dt t0) a j c u ω
          rw [habarα] at this ⊢
          linarith
        refine pos_iff_ne_zero.mpr fun h0 => ?_
        have hnot := measure_eq_zero_iff_ae_notMem.mp h0
        obtain ⟨ω, hω1, hω2⟩ := (hae.and hnot).exists
        exact hω2 hω1
      -- the kernel, extended by `0` at `T`
      set K : ℝ → ℝ := fun s => if s < P.T then Mα.Gker t0 a j c (s - t0) / u2 else 0 with hK
      have hGI : ∀ s ∈ Ico t0 P.T, s - t0 ∈ Ico 0 (Mα.T - t0) := fun s hs =>
        ⟨by linarith [hs.1], by rw [hTα]; linarith [hs.2]⟩
      refine ⟨K, ?_, ?_, ?_, τ₀, hτ₀, fun s1 s2 hs1 hs12 hs2 hs2T => ?_⟩
      · refine hFα.congr_deriv ?_
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume P.T] with s hne hs
        rw [uIoc_of_le hT0] at hs
        have hlt : s < P.T := lt_of_le_of_ne hs.2 hne
        simp only [hK, ite_eq_left hlt]
        ring
      · intro x hx y hy hxy
        simp only [hK]
        by_cases hyT : y < P.T
        · have hxT : x < P.T := lt_of_le_of_lt hxy hyT
          rw [ite_eq_left hxT, ite_eq_left hyT]
          have hGx := hGanti (hGI x ⟨hx.1, hxT⟩) (hGI y ⟨hy.1, hyT⟩) (by linarith)
          exact div_le_div_of_nonpos_of_le hu2neg.le hGx
        · rw [ite_eq_right hyT]
          split_ifs with hxT
          · exact div_nonpos_of_nonneg_of_nonpos (hG0 _ (hGI x ⟨hx.1, hxT⟩)) hu2neg.le
          · exact le_rfl
      · intro s hs
        simp only [hK]
        split_ifs with hsT
        · exact div_nonpos_of_nonneg_of_nonpos (hG0 _ (hGI s ⟨hs.1, hsT⟩)) hu2neg.le
        · exact le_rfl
      · have hs1T : s1 < P.T := lt_trans hs12 hs2T
        simp only [hK, ite_eq_left hs1T, ite_eq_left hs2T]
        have hlt := hGstrict (s1 - t0) (s2 - t0) (by linarith) (by linarith)
          (by rw [hTα]; linarith) (halive _ ⟨by linarith, by linarith⟩)
        exact div_lt_div_of_neg_of_lt hu2neg hlt
    choose K hKd hKm hKn hKs using hderiv
    set K' : ℝ → ℝ → ℝ := fun α => if hα : α ∈ Icc (0 : ℝ) 1 then K α hα else fun _ => 0
      with hK'
    obtain ⟨hle, hlt⟩ := prop16_of_kernel (F := F) (K := K') hT0 hhI hΔ'
      (fun α hα => by simp only [K', dite_eq_left hα]; exact hKd α hα)
      (fun α hα => by simp only [K', dite_eq_left hα]; exact hKm α hα)
      (fun α hα => by simp only [K', dite_eq_left hα]; exact hKn α hα)
    refine ⟨hle, fun hpos => hlt ?_⟩
    -- strictness at `α = 0`
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨τ, hτ, hKτ⟩ := hKs 0 h01
    set η := min τ ((P.T - t0) / 2) with hη
    have hη0 : 0 < η := lt_min hτ (by linarith [ht0.2])
    obtain ⟨s, hs, hspos⟩ := hpos η hη0
    have hΔc : Continuous fun x => ∫ u in t0..x, h u := continuous_primitive' hhm hH t0
    obtain ⟨δ, hδ, hδΔ⟩ := Metric.continuous_iff.mp hΔc s _ hspos
    set e := min (δ / 2) (min ((s - t0) / 2) ((t0 + η - s) / 2)) with he
    have he0 : 0 < e := lt_min (by linarith) (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
    have he1 : e ≤ δ / 2 := min_le_left _ _
    have he2 : e ≤ (s - t0) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have he3 : e ≤ (t0 + η - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hητ : η ≤ τ := min_le_left _ _
    have hηT : η ≤ (P.T - t0) / 2 := min_le_right _ _
    refine ⟨0, h01, s - e, s + e, by linarith, by linarith, by linarith [ht0.2], ?_,
      fun u hu => ?_⟩
    · simp only [K', dite_eq_left h01]
      exact hKτ (s - e) (s + e) (by linarith) (by linarith) (by linarith) (by linarith [ht0.2])
    · have hdu : dist u s < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have := hδΔ u hdu
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
  refine ⟨fun j a ha => ?_, fun hpos j a ha => ?_⟩
  · have := (key j a ha).1
    rwa [hF0, hF1] at this
  · have hpos' : ∀ η > 0, ∃ s ∈ Ioo t0 (t0 + η), 0 < ∫ u in t0..s, h u := fun η hη => by
      obtain ⟨s, hs, hlt⟩ := hpos η hη
      refine ⟨s, hs, ?_⟩
      rw [hdef, intervalIntegral.integral_sub (M2.intervalIntegrable_r _ _)
        (M1.intervalIntegrable_r _ _)]
      linarith
    have := (key j a ha).2 hpos'
    rwa [hF0, hF1] at this

/-- `R(t, t + σ)` as an integral of the rate path. -/
lemma Dt_eq_int (M : Model) (t σ : ℝ) : M.Dt t σ = ∫ u in t..(t + σ), M.r u := by
  unfold Dt; exact M.R_sub (t + σ) t

/-- **The weak inequality of Proposition 16, for general rate paths.** The path `r²` is the limit
of paths `r²ₙ = r¹ + hₙ` that coincide with `r²` up to `Tₙ = T - (T - t₀)/(n + 2)`, return
linearly to `r¹` on `[Tₙ, Tₙ + ηₙ]` and coincide with `r¹` after, with `ηₙ` small enough that
`R²ₙ(t₀, ·) ≥ R¹(t₀, ·)`; their cumulative returns converge uniformly. -/
theorem prop16_weak {P : Primitives} (habar : P.abar = 0) (L15 : Lemma15Stmt P)
    {M1 M2 : Model} (h1 : M1.toPrimitives.SameEcon P) (h2 : M2.toPrimitives.SameEcon P)
    (hc1 : M1.ContPath) (hc2 : M2.ContPath) {t0 : ℝ} (ht0 : t0 ∈ Ico 0 P.T)
    (hΔ : ∀ s ∈ Icc t0 P.T, ∫ u in t0..s, M1.r u ≤ ∫ u in t0..s, M2.r u)
    (j : Bool) {a : ℝ} (ha : 0 < a) : M2.cfun j a t0 ≤ M1.cfun j a t0 := by
  have hT1 : M1.T = P.T := h1.2.2.2.2.2.2
  have hT2 : M2.T = P.T := h2.2.2.2.2.2.2
  have hrinf1 : M1.rinf = P.rinf := h1.2.2.2.2.2.1
  have hT0 : t0 ≤ P.T := ht0.2.le
  have hTt : 0 < P.T - t0 := by linarith [ht0.2]
  obtain ⟨h, hdef⟩ : ∃ h : ℝ → ℝ, h = fun s => M2.r s - M1.r s := ⟨_, rfl⟩
  have hhm : Measurable h := by rw [hdef]; exact M2.hr_meas.sub M1.hr_meas
  set H := M1.rhat + M2.rhat with hHdef
  have hH : ∀ s, |h s| ≤ H := fun s => by
    have e1 := M1.abs_r_le s; have e2 := M2.abs_r_le s
    rw [hdef]
    calc |M2.r s - M1.r s| ≤ |M2.r s| + |M1.r s| := abs_sub _ _
      _ ≤ H := by rw [hHdef]; linarith
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0)
  have c1 : ContinuousOn M1.r (Icc 0 P.T) := by rw [← hT1]; exact hc1.2
  have c2 : ContinuousOn M2.r (Icc 0 P.T) := by rw [← hT2]; exact hc2.2
  have hhc : ContinuousOn h (Icc 0 P.T) := by rw [hdef]; exact c2.sub c1
  set Δ : ℝ → ℝ := fun s => ∫ u in t0..s, h u with hΔdef
  have hΔ' : ∀ s ∈ Icc t0 P.T, 0 ≤ Δ s := fun s hs => by
    simp only [hΔdef]
    rw [hdef, intervalIntegral.integral_sub (M2.intervalIntegrable_r _ _)
      (M1.intervalIntegrable_r _ _)]
    linarith [hΔ s hs]
  -- the dates `Tₙ`
  set Tn : ℕ → ℝ := fun n => P.T - (P.T - t0) / (n + 2) with hTndef
  have hTn : ∀ n, t0 < Tn n ∧ Tn n < P.T := fun n => by
    have hn : (1 : ℝ) < n + 2 := by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith
    have hq : 0 < (P.T - t0) / (n + 2) := div_pos hTt (by linarith)
    have hq' : (P.T - t0) / (n + 2) < P.T - t0 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    simp only [hTndef]; constructor <;> linarith
  -- the length `ηₙ` of the return to `r¹`
  have hηex : ∀ n, ∃ η, 0 < η ∧ η ≤ (P.T - Tn n) / 2 ∧
      (h (Tn n) < 0 → |h (Tn n)| * η ≤ Δ (Tn n)) := by
    intro n
    obtain ⟨ht1, ht2⟩ := hTn n
    by_cases hneg : h (Tn n) < 0
    · -- `Δ(Tₙ) > 0`, or `Tₙ` would be an interior minimum of `Δ ≥ 0` with `Δ'(Tₙ) < 0`
      have hΔpos : 0 < Δ (Tn n) := by
        by_contra hle
        push Not at hle
        have h0 : Δ (Tn n) = 0 := le_antisymm hle (hΔ' _ ⟨ht1.le, ht2.le⟩)
        have hmin : IsLocalMin Δ (Tn n) := by
          filter_upwards [Ioo_mem_nhds ht1 ht2] with x hx
          rw [h0]; exact hΔ' x ⟨hx.1.le, hx.2.le⟩
        have hca : ContinuousAt h (Tn n) :=
          hhc.continuousAt (Icc_mem_nhds (by linarith [ht0.1]) ht2)
        have hd := hasDerivAt_primitive hhm hH t0 hca
        have := hmin.hasDerivAt_eq_zero hd
        linarith
      have habs : 0 < |h (Tn n)| := abs_pos.mpr hneg.ne
      refine ⟨min ((P.T - Tn n) / 2) (Δ (Tn n) / |h (Tn n)|),
        lt_min (by linarith) (div_pos hΔpos habs), min_le_left _ _, fun _ => ?_⟩
      have hm := min_le_right ((P.T - Tn n) / 2) (Δ (Tn n) / |h (Tn n)|)
      calc |h (Tn n)| * min ((P.T - Tn n) / 2) (Δ (Tn n) / |h (Tn n)|)
          ≤ |h (Tn n)| * (Δ (Tn n) / |h (Tn n)|) := mul_le_mul_of_nonneg_left hm habs.le
        _ = Δ (Tn n) := by field_simp
    · exact ⟨(P.T - Tn n) / 2, by linarith, le_rfl, fun h' => absurd h' hneg⟩
  choose η hη0 hηT hηΔ using hηex
  have hTn' : ∀ n, Tn n + η n < P.T := fun n => by linarith [hηT n, (hTn n).2]
  -- the approximating directions `hₙ`
  set φ : ℕ → ℝ → ℝ := fun n s => max 0 (min 1 (1 - (s - Tn n) / η n)) with hφdef
  have hφ01 : ∀ n s, 0 ≤ φ n s ∧ φ n s ≤ 1 := fun n s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ1 : ∀ n s, s ≤ Tn n → φ n s = 1 := fun n s hs => by
    simp only [hφdef]
    have : (s - Tn n) / η n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hη0 n).le
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hφ0 : ∀ n s, Tn n + η n ≤ s → φ n s = 0 := fun n s hs => by
    simp only [hφdef]
    have : 1 ≤ (s - Tn n) / η n := by rw [le_div_iff₀ (hη0 n)]; linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hφc : ∀ n, Continuous (φ n) := fun n =>
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_id.sub continuous_const).div_const _)))
  set hn : ℕ → ℝ → ℝ := fun n s => h (min s (Tn n)) * φ n s with hhndef
  have hn_eq : ∀ n s, s ≤ Tn n → hn n s = h s := fun n s hs => by
    simp only [hhndef, min_eq_left hs, hφ1 n s hs, mul_one]
  have hn_zero : ∀ n s, Tn n + η n ≤ s → hn n s = 0 := fun n s hs => by
    simp only [hhndef, hφ0 n s hs, mul_zero]
  have hn_tail : ∀ n s, Tn n ≤ s → hn n s = h (Tn n) * φ n s := fun n s hs => by
    simp only [hhndef, min_eq_right hs]
  have hn_bd : ∀ n s, |hn n s| ≤ H := fun n s => by
    simp only [hhndef]
    rw [abs_mul, abs_of_nonneg (hφ01 n s).1]
    have e1 := hH (min s (Tn n)); have e2 := hφ01 n s
    nlinarith [abs_nonneg (h (min s (Tn n)))]
  have hn_meas : ∀ n, Measurable (hn n) := fun n =>
    (hhm.comp (measurable_id.min measurable_const)).mul (hφc n).measurable
  have hn_cont : ∀ n, ContinuousOn (hn n) (Icc 0 P.T) := fun n => by
    have hmaps : MapsTo (fun s => min s (Tn n)) (Icc 0 P.T) (Icc 0 P.T) := fun s hs =>
      ⟨le_min hs.1 (by linarith [ht0.1, (hTn n).1]), (min_le_left _ _).trans hs.2⟩
    exact (hhc.comp (continuous_id.min continuous_const).continuousOn hmaps).mul
      (hφc n).continuousOn
  have hIn : ∀ n x y, IntervalIntegrable (hn n) volume x y := fun n =>
    intervalIntegrable_of_bdd_meas (hn_meas n) (hn_bd n)
  -- the band and the models
  set B := M1.rhat + H + |P.rinf| + 1 with hBdef
  have hB : |P.rinf| ≤ B := by have := M1.rhat_nonneg; rw [hBdef]; linarith
  have hb_n : ∀ n s, |M1.r s + hn n s| ≤ B := fun n s => by
    have e1 := M1.abs_r_le s; have e2 := hn_bd n s
    calc |M1.r s + hn n s| ≤ |M1.r s| + |hn n s| := abs_add_le _ _
      _ ≤ B := by rw [hBdef]; linarith [abs_nonneg P.rinf]
  have hb_inf : ∀ s, |M1.r s + h s| ≤ B := fun s => by
    have e1 := M1.abs_r_le s; have e2 := hH s
    calc |M1.r s + h s| ≤ |M1.r s| + |h s| := abs_add_le _ _
      _ ≤ B := by rw [hBdef]; linarith [abs_nonneg P.rinf]
  obtain ⟨N, hN⟩ : ∃ N : ℕ → Model, N = fun n => ofRate P habar B hB
      (fun s => M1.r s + hn n s) (M1.hr_meas.add (hn_meas n)) := ⟨_, rfl⟩
  obtain ⟨Ni, hNi⟩ : ∃ Ni : Model,
      Ni = ofRate P habar B hB (fun s => M1.r s + h s) (M1.hr_meas.add hhm) := ⟨_, rfl⟩
  have hNr : ∀ n, (N n).r = fun s => M1.r s + hn n s := fun n => by
    rw [hN]; exact ofRate_r (hb_n n)
  have hNir : Ni.r = fun s => M1.r s + h s := by rw [hNi]; exact ofRate_r hb_inf
  have hNP : ∀ n, (N n).toPrimitives.SameEcon P := fun n => by
    rw [hN]; exact ofRate_sameEcon _ _ _ _ _ _
  have hNiP : Ni.toPrimitives.SameEcon P := by rw [hNi]; exact ofRate_sameEcon _ _ _ _ _ _
  have hNprim : ∀ n, (N n).toPrimitives = Ni.toPrimitives := fun n => by rw [hN, hNi]; rfl
  have hNT : ∀ n, (N n).T = P.T := fun n => by rw [hN]; rfl
  have hNiT : Ni.T = P.T := by rw [hNi]; rfl
  have hNrinf : ∀ n, (N n).rinf = P.rinf := fun n => by rw [hN]; rfl
  have hNiabar : Ni.abar = 0 := by rw [hNi]; exact habar
  have hNcont : ∀ n, (N n).ContPath := fun n => by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [hNT] at hs
      rw [hNr, hNrinf]
      have e1 : M1.r s = P.rinf := by rw [← hrinf1]; exact hc1.1 s (by rw [hT1]; exact hs)
      have hs' : Tn n + η n ≤ s := by linarith [hTn' n]
      simp only [e1, hn_zero n s hs', add_zero]
    · rw [hNr, hNT]; exact c1.add (hn_cont n)
  have hNicfun : Ni.cfun = M2.cfun :=
    cfun_congr_econ (hNiP.trans h2.symm) (by rw [hNir]; funext s; simp [hdef])
  have hNeq : ∀ n s, Tn n + η n ≤ s → M1.r s = (N n).r s := fun n s hs => by
    rw [hNr]; simp [hn_zero n s hs]
  -- `R²ₙ(t₀, ·) ≥ R¹(t₀, ·)`
  have hΔn : ∀ n, ∀ s ∈ Icc t0 P.T, ∫ u in t0..s, M1.r u ≤ ∫ u in t0..s, (N n).r u := by
    intro n s hs
    rw [hNr, intervalIntegral.integral_add (M1.intervalIntegrable_r _ _) (hIn n _ _)]
    suffices 0 ≤ ∫ u in t0..s, hn n u by linarith
    rcases le_or_gt s (Tn n) with hsT | hsT
    · have : ∫ u in t0..s, hn n u = Δ s := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hs.1] at hu
        exact hn_eq n u (hu.2.trans hsT)
      rw [this]; exact hΔ' s hs
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hIn n t0 (Tn n))
        (hIn n (Tn n) s)
      have e1 : ∫ u in t0..(Tn n), hn n u = Δ (Tn n) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le (hTn n).1.le] at hu
        exact hn_eq n u hu.2
      have e2 : ∫ u in (Tn n)..s, hn n u = h (Tn n) * ∫ u in (Tn n)..s, φ n u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hsT.le] at hu
        exact hn_tail n u hu.1
      have hφI : ∀ x y, IntervalIntegrable (φ n) volume x y := fun x y =>
        (hφc n).intervalIntegrable x y
      have hI0 : 0 ≤ ∫ u in (Tn n)..s, φ n u :=
        intervalIntegral.integral_nonneg hsT.le fun u _ => (hφ01 n u).1
      have hIη : ∫ u in (Tn n)..s, φ n u ≤ η n := by
        rcases le_or_gt s (Tn n + η n) with hs2 | hs2
        · calc ∫ u in (Tn n)..s, φ n u ≤ ∫ u in (Tn n)..s, (1 : ℝ) :=
                intervalIntegral.integral_mono_on hsT.le (hφI _ _) intervalIntegrable_const
                  fun u _ => (hφ01 n u).2
            _ = s - Tn n := by simp
            _ ≤ η n := by linarith
        · have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
            (hφI (Tn n) (Tn n + η n)) (hφI (Tn n + η n) s)
          have e3 : ∫ u in (Tn n + η n)..s, φ n u = 0 := by
            rw [← intervalIntegral.integral_zero (a := Tn n + η n) (b := s) (μ := volume)]
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [uIcc_of_le hs2.le] at hu
            exact hφ0 n u hu.1
          have e4 : ∫ u in (Tn n)..(Tn n + η n), φ n u ≤
              ∫ u in (Tn n)..(Tn n + η n), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith [hη0 n]) (hφI _ _)
              intervalIntegrable_const fun u _ => (hφ01 n u).2
          simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
            add_sub_cancel_left] at e4
          rw [← hsplit2, e3, add_zero]
          exact e4
      rw [← hsplit, e1, e2]
      have hΔT := hΔ' (Tn n) ⟨(hTn n).1.le, (hTn n).2.le⟩
      by_cases hneg : h (Tn n) < 0
      · have hb := hηΔ n hneg
        rw [abs_of_neg hneg] at hb
        nlinarith
      · push Not at hneg
        have := mul_nonneg hneg hI0
        linarith
  -- uniform convergence of the cumulative returns
  have hconv : ∀ δ > 0, ∀ᶠ n in atTop, ∀ σ ∈ Icc 0 (Ni.T - t0),
      |(N n).Dt t0 σ - Ni.Dt t0 σ| ≤ δ := by
    intro δ hδ
    have htend : Tendsto (fun n : ℕ => 2 * H * (P.T - Tn n)) atTop (𝓝 0) := by
      have hc := (tendsto_const_div_atTop_nhds_zero_nat (2 * H * (P.T - t0))).comp
        (tendsto_add_atTop_nat 2)
      refine hc.congr fun n => ?_
      simp only [Function.comp, hTndef]
      push_cast
      ring
    filter_upwards [htend.eventually (ge_mem_nhds hδ)] with n hnδ σ hσ
    rw [hNiT] at hσ
    rw [Dt_eq_int, Dt_eq_int, ← intervalIntegral.integral_sub ((N n).intervalIntegrable_r _ _)
      (Ni.intervalIntegrable_r _ _)]
    have e : ∀ u, (N n).r u - Ni.r u = hn n u - h u := fun u => by rw [hNr, hNir]; ring
    simp only [e]
    have hgI : ∀ x y, IntervalIntegrable (fun u => hn n u - h u) volume x y := fun x y =>
      (hIn n x y).sub (intervalIntegrable_of_bdd_meas hhm hH x y)
    have hg0 : ∀ u, u ≤ Tn n → hn n u - h u = 0 := fun u hu => by rw [hn_eq n u hu, sub_self]
    have hgb : ∀ u, ‖hn n u - h u‖ ≤ 2 * H := fun u => by
      rw [Real.norm_eq_abs]
      calc |hn n u - h u| ≤ |hn n u| + |h u| := abs_sub _ _
        _ ≤ 2 * H := by linarith [hn_bd n u, hH u]
    have hs : t0 + σ ≤ P.T := by linarith [hσ.2]
    rcases le_or_gt (t0 + σ) (Tn n) with hsT | hsT
    · have : ∫ u in t0..(t0 + σ), (hn n u - h u) = 0 := by
        rw [← intervalIntegral.integral_zero (a := t0) (b := t0 + σ) (μ := volume)]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le (by linarith [hσ.1])] at hu
        exact hg0 u (hu.2.trans hsT)
      rw [this, abs_zero]
      exact le_trans (by nlinarith [(hTn n).2]) hnδ
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hgI t0 (Tn n))
        (hgI (Tn n) (t0 + σ))
      have e1 : ∫ u in t0..(Tn n), (hn n u - h u) = 0 := by
        rw [← intervalIntegral.integral_zero (a := t0) (b := Tn n) (μ := volume)]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le (hTn n).1.le] at hu
        exact hg0 u hu.2
      rw [← hsplit, e1, zero_add]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := Tn n) (b := t0 + σ)
        (f := fun u => hn n u - h u) (C := 2 * H) (fun u _ => hgb u)
      rw [Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < t0 + σ - Tn n by linarith)] at hb
      have : 2 * H * (t0 + σ - Tn n) ≤ 2 * H * (P.T - Tn n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  -- the limit
  have hlim := cfun_tendsto (M := Ni) (Ms := N) hNprim (t0 := t0)
    ⟨ht0.1, by rw [hNiT]; exact ht0.2⟩ hconv (a := a) (by rw [hNiabar]; exact ha) j
  have hle : ∀ n, (N n).cfun j a t0 ≤ M1.cfun j a t0 := fun n =>
    (prop16_near habar L15 h1 (hNP n) hc1 (hNcont n) (hTn' n) (hNeq n) ht0 (hΔn n)).1 j a ha
  have := le_of_tendsto' hlim hle
  rwa [hNicfun] at this

/-- **The strict inequality of Proposition 16, for general rate paths.** With
`Δ = R²(t₀, ·) - R¹(t₀, ·)` and a smooth cutoff `ψ` equal to `1` on `[t₀, s₁]` and to `0` after
`s₂ < T`, the path `r³ = r¹ + (Δ ψ)'` has `R³(t₀, ·) - R¹(t₀, ·) = Δ ψ ∈ [0, Δ]` and coincides with
`r¹` after `s₂`; so `c(r²) ≤ c(r³)` (`prop16_weak`) and `c(r³) < c(r¹)` (`prop16_near`). -/
theorem prop16_strict {P : Primitives} (habar : P.abar = 0) (L15 : Lemma15Stmt P)
    {M1 M2 : Model} (h1 : M1.toPrimitives.SameEcon P) (h2 : M2.toPrimitives.SameEcon P)
    (hc1 : M1.ContPath) (hc2 : M2.ContPath) {t0 : ℝ} (ht0 : t0 ∈ Ico 0 P.T)
    (hΔ : ∀ s ∈ Icc t0 P.T, ∫ u in t0..s, M1.r u ≤ ∫ u in t0..s, M2.r u)
    (hpos : ∀ η > 0, ∃ s ∈ Ioo t0 (t0 + η), ∫ u in t0..s, M1.r u < ∫ u in t0..s, M2.r u)
    (j : Bool) {a : ℝ} (ha : 0 < a) : M2.cfun j a t0 < M1.cfun j a t0 := by
  have hT1 : M1.T = P.T := h1.2.2.2.2.2.2
  have hT2 : M2.T = P.T := h2.2.2.2.2.2.2
  have hrinf1 : M1.rinf = P.rinf := h1.2.2.2.2.2.1
  have hTt : 0 < P.T - t0 := by linarith [ht0.2]
  obtain ⟨h, hdef⟩ : ∃ h : ℝ → ℝ, h = fun s => M2.r s - M1.r s := ⟨_, rfl⟩
  have hhm : Measurable h := by rw [hdef]; exact M2.hr_meas.sub M1.hr_meas
  set H := M1.rhat + M2.rhat with hHdef
  have hH : ∀ s, |h s| ≤ H := fun s => by
    have e1 := M1.abs_r_le s; have e2 := M2.abs_r_le s
    rw [hdef]
    calc |M2.r s - M1.r s| ≤ |M2.r s| + |M1.r s| := abs_sub _ _
      _ ≤ H := by rw [hHdef]; linarith
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0)
  have c1 : ContinuousOn M1.r (Icc 0 P.T) := by rw [← hT1]; exact hc1.2
  have c2 : ContinuousOn M2.r (Icc 0 P.T) := by rw [← hT2]; exact hc2.2
  have hhc : ContinuousOn h (Icc 0 P.T) := by rw [hdef]; exact c2.sub c1
  have hII : ∀ x y, IntervalIntegrable h volume x y := intervalIntegrable_of_bdd_meas hhm hH
  set Δ : ℝ → ℝ := fun s => ∫ u in t0..s, h u with hΔdef
  have hΔeq : ∀ s, Δ s = (∫ u in t0..s, M2.r u) - ∫ u in t0..s, M1.r u := fun s => by
    simp only [hΔdef, hdef]
    exact intervalIntegral.integral_sub (M2.intervalIntegrable_r _ _) (M1.intervalIntegrable_r _ _)
  have hΔ' : ∀ s ∈ Icc t0 P.T, 0 ≤ Δ s := fun s hs => by rw [hΔeq]; linarith [hΔ s hs]
  have hΔc : Continuous Δ := continuous_primitive' hhm hH t0
  have hΔbd : ∀ s, |Δ s| ≤ H * |s - t0| := fun s => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t0) (b := s) (f := h)
      (C := H) (fun x _ => by rw [Real.norm_eq_abs]; exact hH x)
    rw [Real.norm_eq_abs] at this
    exact this
  -- the cutoff
  set s1 := t0 + (P.T - t0) / 4 with hs1
  set s2 := t0 + (P.T - t0) / 2 with hs2
  have h12 : s1 < s2 := by rw [hs1, hs2]; linarith
  have hs1t : t0 < s1 := by rw [hs1]; linarith
  have hs2T : s2 < P.T := by rw [hs2]; linarith
  obtain ⟨ψ, dψ, hdψc, hψd, hψ1, hψ0, hψ01, hdψ0⟩ := exists_cutoff h12
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun s => (hψd s).continuousAt
  obtain ⟨Kψ, hKψ0, hKψ⟩ : ∃ K, 0 ≤ K ∧ ∀ s, |dψ s| ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s1 s2)
      hdψc.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
    by_cases hs : s ∈ Ioo s1 s2
    · have := hK s (Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [hdψ0 s hs, abs_zero]; exact le_max_right _ _
  -- the path `r³ = r¹ + h ψ + Δ ψ'`
  set r3 : ℝ → ℝ := fun s => M1.r s + h s * ψ s + Δ s * dψ s with hr3def
  have hr3m : Measurable r3 :=
    (M1.hr_meas.add (hhm.mul hψc.measurable)).add (hΔc.measurable.mul hdψc.measurable)
  set B := M1.rhat + H + H * (s2 - t0) * Kψ + |P.rinf| + 1 with hBdef
  have hB : |P.rinf| ≤ B := by
    have := M1.rhat_nonneg
    have : 0 ≤ H * (s2 - t0) * Kψ := mul_nonneg (mul_nonneg hH0 (by linarith)) hKψ0
    rw [hBdef]; linarith
  have hb3 : ∀ s, |r3 s| ≤ B := fun s => by
    have e1 := M1.abs_r_le s
    have e2 : |h s * ψ s| ≤ H := by
      rw [abs_mul, abs_of_nonneg (hψ01 s).1]
      nlinarith [hH s, hψ01 s, abs_nonneg (h s)]
    have e3 : |Δ s * dψ s| ≤ H * (s2 - t0) * Kψ := by
      by_cases hs : s ∈ Ioo s1 s2
      · rw [abs_mul]
        have hs' : |s - t0| ≤ s2 - t0 := by
          rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
        have hd : |Δ s| ≤ H * (s2 - t0) :=
          (hΔbd s).trans (mul_le_mul_of_nonneg_left hs' hH0)
        exact mul_le_mul hd (hKψ s) (abs_nonneg _)
          (mul_nonneg hH0 (by linarith))
      · rw [hdψ0 s hs, mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg hH0 (by linarith)) hKψ0
    have e4 : |r3 s| ≤ |M1.r s| + |h s * ψ s| + |Δ s * dψ s| := by
      simp only [hr3def]
      exact (abs_add_le _ _).trans (by linarith [abs_add_le (M1.r s) (h s * ψ s)])
    rw [hBdef]
    linarith [abs_nonneg P.rinf]
  obtain ⟨M3, hM3⟩ : ∃ M3 : Model, M3 = ofRate P habar B hB r3 hr3m := ⟨_, rfl⟩
  have hM3r : M3.r = r3 := by rw [hM3]; exact ofRate_r hb3
  have hM3P : M3.toPrimitives.SameEcon P := by rw [hM3]; exact ofRate_sameEcon _ _ _ _ _ _
  have hM3T : M3.T = P.T := by rw [hM3]; rfl
  have hM3rinf : M3.rinf = P.rinf := by rw [hM3]; rfl
  have hr3_tail : ∀ s, s2 ≤ s → r3 s = M1.r s := fun s hs => by
    simp only [hr3def, hψ0 s hs, hdψ0 s (fun h' => absurd h'.2 (not_lt.mpr hs)), mul_zero,
      add_zero]
  have hM3cont : M3.ContPath := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [hM3T] at hs
      rw [hM3r, hM3rinf, hr3_tail s (by linarith), ← hrinf1]
      exact hc1.1 s (by rw [hT1]; exact hs)
    · rw [hM3r, hM3T]
      exact (c1.add (hhc.mul hψc.continuousOn)).add (hΔc.continuousOn.mul hdψc.continuousOn)
  -- `R³(t₀, s) - R¹(t₀, s) = Δ(s) ψ(s)`
  have hR31 : ∀ s ∈ Icc t0 P.T,
      (∫ u in t0..s, M3.r u) - ∫ u in t0..s, M1.r u = Δ s * ψ s := by
    intro s hs
    rw [hM3r]
    have hI1 : IntervalIntegrable (fun u => h u * ψ u + Δ u * dψ u) volume t0 s :=
      ((hII t0 s).mul_continuousOn hψc.continuousOn).add
        ((hΔc.mul hdψc).intervalIntegrable t0 s)
    have e : ∫ u in t0..s, r3 u =
        (∫ u in t0..s, M1.r u) + ∫ u in t0..s, (h u * ψ u + Δ u * dψ u) := by
      rw [← intervalIntegral.integral_add (M1.intervalIntegrable_r _ _) hI1]
      congr 1; funext u; simp only [hr3def]; ring
    rw [e, add_sub_cancel_left]
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => Δ x * ψ x)
      hs.1 (hΔc.mul hψc).continuousOn (fun x hx => ?_) hI1
    · rw [hft]
      simp only [hΔdef, intervalIntegral.integral_same, zero_mul, sub_zero]
    · have hx0 : 0 < x := by linarith [hx.1, ht0.1]
      have hxT : x < P.T := by linarith [hx.2, hs.2]
      have hca : ContinuousAt h x := hhc.continuousAt (Icc_mem_nhds hx0 hxT)
      exact (hasDerivAt_primitive hhm hH t0 hca).mul (hψd x)
  -- the pair `(r¹, r³)`: strictly lower consumption
  have hΔ13 : ∀ s ∈ Icc t0 P.T, ∫ u in t0..s, M1.r u ≤ ∫ u in t0..s, M3.r u := fun s hs => by
    have e := hR31 s hs
    have := mul_nonneg (hΔ' s hs) (hψ01 s).1
    linarith
  have hpos13 : ∀ η > 0, ∃ s ∈ Ioo t0 (t0 + η),
      ∫ u in t0..s, M1.r u < ∫ u in t0..s, M3.r u := by
    intro η hη
    obtain ⟨s, hs, hlt⟩ := hpos (min η (s1 - t0)) (lt_min hη (by linarith))
    have hm1 := min_le_left η (s1 - t0)
    have hm2 := min_le_right η (s1 - t0)
    have hsT : s ∈ Icc t0 P.T := ⟨hs.1.le, by linarith [hs.2]⟩
    refine ⟨s, ⟨hs.1, by linarith [hs.2]⟩, ?_⟩
    have hψs : ψ s = 1 := hψ1 s (by linarith [hs.2])
    have e := hR31 s hsT
    rw [hψs, mul_one, hΔeq] at e
    linarith
  have hlt := (prop16_near habar L15 h1 hM3P hc1 hM3cont hs2T
    (fun s hs => by rw [hM3r, hr3_tail s hs]) ht0 hΔ13).2 hpos13 j a ha
  -- the pair `(r³, r²)`: weakly lower consumption
  have hΔ32 : ∀ s ∈ Icc t0 P.T, ∫ u in t0..s, M3.r u ≤ ∫ u in t0..s, M2.r u := fun s hs => by
    have e1 := hR31 s hs
    have e2 := hΔeq s
    have : Δ s * ψ s ≤ Δ s := by nlinarith [hΔ' s hs, hψ01 s]
    linarith
  have hle := prop16_weak habar L15 hM3P h2 hM3cont hc2 ht0 hΔ32 j ha
  linarith

/-- **Proposition 16 (gross substitutes at the starting date), for the model, from Lemma 15.**
With `a̲ = 0`: for continuous rate paths `r¹` and `r²` that equal `r∞` after `T`, with
`R²(t₀, t) ≥ R¹(t₀, t)` for `t ∈ [t₀, T]`, `c_j(a, t₀; r²) ≤ c_j(a, t₀; r¹)` at every state with
`a > 0`, and the inequality is strict if `R²(t₀, t) > R¹(t₀, t)` at dates `t` arbitrarily close to
`t₀`. -/
theorem prop16_of_lemma15 {P : Primitives} (habar : P.abar = 0) (L15 : Lemma15Stmt P) :
    Prop16Stmt P := by
  intro M1 M2 h1 h2 hc1 hc2 t0 ht0 hΔ
  exact ⟨fun j a ha => prop16_weak habar L15 h1 h2 hc1 hc2 ht0 hΔ j ha,
    fun hpos j a ha => prop16_strict habar L15 h1 h2 hc1 hc2 ht0 hΔ hpos j ha⟩

end Model

end MFG.Household
