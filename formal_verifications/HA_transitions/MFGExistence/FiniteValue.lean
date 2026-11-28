import MFGExistence.Stationary

/-!
# Steps 1 and 2 of the proof of Lemma 25 for the household problem

This file proves, for the value function `v` of the household problem with terminal value `v∞`:
* monotonicity in wealth;
* Step 2: `v` is Lipschitz in wealth, uniformly in time, by the reflection argument;
* Step 1: `v` is finite on `[a̲, ∞) × [0, T]` and grows less than linearly in wealth.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Primitives

variable (M : Primitives)

/-- Below the limit the stationary problem has no feasible plan. -/
lemma vinf_eq_bot_of_lt (j : Bool) {a : ℝ} (ha : a < M.abar) : M.vinf j a = ⊥ := by
  refine le_antisymm (iSup₂_le fun c ⟨_, hf⟩ => ?_) bot_le
  exfalso
  have h0 : ∀ᵐ ω ∂(M.P j), M.abar ≤ wealth M.y (fun s => M.rinf * s) a j c 0 ω :=
    hf.mono fun ω hω => (hω 0 le_rfl).2
  have : ∀ ω, wealth M.y (fun s => M.rinf * s) a j c 0 ω = a := by
    intro ω; simp [wealth]
  simp only [this] at h0
  have hne : (M.P j) {ω : Path | M.abar ≤ a}ᶜ = 0 := h0
  rw [show {ω : Path | M.abar ≤ a} = ∅ from by ext; simp [not_le.mpr ha], compl_empty,
    measure_univ] at hne
  exact one_ne_zero hne

/-- The terminal value as a real function of the state. -/
noncomputable def termF (i : Bool) (A : ℝ) : ℝ := (M.vinf i A).toReal

lemma termF_eq_zero (i : Bool) {A : ℝ} (hA : A < M.abar) : M.termF i A = 0 := by
  simp [termF, M.vinf_eq_bot_of_lt i hA]

lemma termF_lip (i : Bool) {A A' : ℝ} (hA : M.abar ≤ A) (hAA : A ≤ A') :
    M.termF i A' - M.termF i A ≤ M.zlo ^ (-M.γ) * (A' - A) := M.vinf_lip i hA hAA

lemma termF_mono (i : Bool) {A A' : ℝ} (hA : M.abar ≤ A) (hAA : A ≤ A') :
    M.termF i A ≤ M.termF i A' :=
  EReal.toReal_le_toReal (M.vinf_mono i hAA) (M.vinf_ne_bot i hA) (M.vinf_ne_top i A')

lemma continuousOn_termF (i : Bool) : ContinuousOn (M.termF i) (Ici M.abar) := by
  have hK := (rpow_pos_of_pos M.zlo_pos (-M.γ)).le
  rw [Metric.continuousOn_iff]
  intro A hA ε hε
  refine ⟨ε / (M.zlo ^ (-M.γ) + 1), by positivity, fun A' hA' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have hlip : |M.termF i A' - M.termF i A| ≤ M.zlo ^ (-M.γ) * |A' - A| := by
    rcases le_total A A' with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ A' - A)]
      have h1 := M.termF_lip i hA h
      have h2 := M.termF_mono i hA h
      rw [abs_of_nonneg (by linarith)]; exact h1
    · rw [abs_of_nonpos (by linarith : A' - A ≤ 0)]
      have h1 := M.termF_lip i hA' h
      have h2 := M.termF_mono i hA' h
      rw [abs_of_nonpos (by linarith)]; linarith
  calc |M.termF i A' - M.termF i A| ≤ M.zlo ^ (-M.γ) * |A' - A| := hlip
    _ ≤ M.zlo ^ (-M.γ) * (ε / (M.zlo ^ (-M.γ) + 1)) := mul_le_mul_of_nonneg_left hd.le hK
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

lemma measurable_termF : Measurable (Function.uncurry M.termF) := by
  have hi : ∀ i, Measurable (M.termF i) := by
    intro i
    classical
    have he : M.termF i = (Ici M.abar).piecewise (M.termF i) (fun _ => 0) := by
      funext A
      by_cases hA : A ∈ Ici M.abar
      · simp [Set.piecewise, hA]
      · simp only [Set.piecewise, hA, ite_false]
        exact M.termF_eq_zero i (not_le.mp hA)
    rw [he]
    exact (M.continuousOn_termF i).measurable_piecewise continuousOn_const measurableSet_Ici
  exact measurable_from_prod_countable_right fun i => hi i

end Primitives

namespace Model

variable (M : Model)

lemma Dt_eq_Dg (t : ℝ) : M.Dt t = Dg (fun s => M.r (t + s)) := by
  funext σ; rw [M.Dt_eq_integral]; rfl

lemma hpos_t (t : ℝ) : ∀ s i, 0 ≤ M.y i + M.r (t + s) * M.abar :=
  fun s i => (M.dispInc_pos i (M.hr_hi _)).le

lemma measurable_wealth_at (t a σ : ℝ) (j : Bool) {c : ℝ → Path → ℝ}
    (hc : Measurable (Function.uncurry c)) :
    Measurable fun ω => wealth M.y (M.Dt t) a j c σ ω := by
  have hf : Measurable (Function.uncurry fun τ ω => exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) := by
    have hD : Continuous (M.Dt t) := by
      unfold Dt; exact (M.continuous_R.comp (continuous_const.add continuous_id)).sub continuous_const
    exact (hD.measurable.comp measurable_fst).neg.exp.mul
      (((measurable_from_top (f := M.y)).comp (measurable_state j)).sub hc)
  have := (measurable_intervalIntegral_param hf).comp (measurable_const.prodMk measurable_id
    (f := fun _ : Path => σ))
  exact measurable_const.mul (measurable_const.add this)

lemma term_eq (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (ω : Path) :
    M.term t a j c ω = M.termF (state j (M.T - t) ω) (wealth M.y (M.Dt t) a j c (M.T - t) ω) := rfl

lemma measurable_term (t a : ℝ) (j : Bool) {c : ℝ → Path → ℝ} (hc : Measurable (Function.uncurry c)) :
    Measurable (M.term t a j c) := by
  have h := M.measurable_termF.comp ((measurable_state_path j (M.T - t)).prodMk
    (M.measurable_wealth_at t a (M.T - t) j hc))
  exact h

lemma obj_eq {t a : ℝ} {j : Bool} {c : ℝ → Path → ℝ} (hpos : M.PosCons (M.meas j (M.T - t)) c)
    (hint : Integrable (M.run c) (M.meas j (M.T - t))) (hterm : Integrable (M.term t a j c) (M.P j)) :
    M.obj t a j c = (((∫ p, M.run c p ∂(M.meas j (M.T - t))) +
      exp (-(M.ρ * (M.T - t))) * ∫ ω, M.term t a j c ω ∂(M.P j) : ℝ) : EReal) := by
  classical
  unfold obj; rw [ite_eq_left ⟨hpos, hint, hterm⟩]

/-- **The value is nondecreasing in wealth.** -/
theorem v_mono (j : Bool) {a a' t : ℝ} (ht : t ∈ Icc 0 M.T) (ha : M.abar ≤ a) (haa : a ≤ a') :
    M.v j a t ≤ M.v j a' t := by
  classical
  refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
  have hH : M.T - t ∈ Icc 0 (M.T - t) := ⟨sub_nonneg.mpr ht.2, le_rfl⟩
  have hf' : M.Feasible t a' j c := by
    filter_upwards [hf] with ω hω
    refine ⟨hω.1, fun σ hσ => ?_⟩
    have := hω.2 σ hσ
    rw [M.wealth_affine _ a a']
    have := exp_pos (M.Dt t σ)
    nlinarith
  refine le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.Feasible t a' j c) =>
    M.obj t a' j c) c ⟨hc, hf'⟩ ?_
  by_cases h : M.obj t a j c = ⊥
  · rw [h]; exact bot_le
  obtain ⟨hpos, hint, hterm⟩ := M.obj_ne_bot h
  set E := exp (M.Dt t (M.T - t)) * (a' - a) with hEdef
  have hE0 : 0 ≤ E := mul_nonneg (exp_pos _).le (by linarith)
  have hcmp : ∀ᵐ ω ∂(M.P j), M.term t a j c ω ≤ M.term t a' j c ω ∧
      M.term t a' j c ω ≤ M.term t a j c ω + M.zlo ^ (-M.γ) * E := by
    filter_upwards [hf] with ω hω
    have hw := hω.2 _ hH
    have hw' : wealth M.y (M.Dt t) a' j c (M.T - t) ω =
        wealth M.y (M.Dt t) a j c (M.T - t) ω + E := M.wealth_affine _ a a' j c _ ω
    rw [M.term_eq, M.term_eq, hw']
    exact ⟨M.termF_mono _ hw (by linarith), by
      have := M.termF_lip (state j (M.T - t) ω) hw
        (show wealth M.y (M.Dt t) a j c (M.T - t) ω ≤ wealth M.y (M.Dt t) a j c (M.T - t) ω + E by
          linarith)
      linarith⟩
  have hterm' : Integrable (M.term t a' j c) (M.P j) := by
    refine (hterm.abs.add (integrable_const (M.zlo ^ (-M.γ) * E))).mono'
      (M.measurable_term t a' j hc.meas).aestronglyMeasurable ?_
    filter_upwards [hcmp] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    have hK : 0 ≤ M.zlo ^ (-M.γ) * E := mul_nonneg (rpow_pos_of_pos M.zlo_pos _).le hE0
    simp only [Pi.add_apply]
    constructor
    · have := neg_abs_le (M.term t a j c ω); linarith [hω.1]
    · have := le_abs_self (M.term t a j c ω); linarith [hω.2]
  rw [M.obj_eq hpos hint hterm, M.obj_eq hpos hint hterm']
  refine EReal.coe_le_coe_iff.mpr ?_
  have := integral_mono_ae hterm hterm' (hcmp.mono fun ω hω => hω.1)
  have := mul_le_mul_of_nonneg_left this (exp_pos (-(M.ρ * (M.T - t)))).le
  linarith

/-- The reflected plan of the household problem from date `t`. -/
noncomputable def reflT (t : ℝ) (j : Bool) (a : ℝ) (c : ℝ → Path → ℝ) : ℝ → Path → ℝ :=
  reflPlan M.y (fun s => M.r (t + s)) M.abar j a c

lemma measurable_r_t (t : ℝ) : Measurable fun s => M.r (t + s) := M.measurable_r_shift t

lemma r_t_bound (t : ℝ) : ∀ s, |(fun s => M.r (t + s)) s| ≤ M.rhat := fun s => M.abs_r_le _

lemma isPlan_reflT (t : ℝ) (j : Bool) (a : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) :
    IsPlan (M.reflT t j a c) :=
  isPlan_reflPlan (M.measurable_r_t t) (M.r_t_bound t) (M.hpos_t t) hc

lemma reflT_ge (t : ℝ) (j : Bool) (a : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) (σ : ℝ)
    (ω : Path) : min (c σ ω) M.zlo ≤ M.reflT t j a c σ ω := by
  unfold reflT reflPlan
  have hd := M.dispInc_ge (state j σ ω) (M.hr_hi (t + σ))
  split_ifs
  · rcases le_total (c σ ω - dispInc M.y (fun s => M.r (t + s)) M.abar j σ ω) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]
      unfold dispInc at h ⊢
      exact le_trans (min_le_right _ _) (by linarith)
  · simp

lemma reflT_le (t : ℝ) (j : Bool) (a : ℝ) (c : ℝ → Path → ℝ) (σ : ℝ) (ω : Path) :
    M.reflT t j a c σ ω ≤ c σ ω := by
  unfold reflT reflPlan; split_ifs <;> simp

lemma Dt_le (t : ℝ) {σ : ℝ} (hσ : σ ∈ Icc 0 (M.T - t)) (ht : t ∈ Icc 0 M.T) :
    exp (M.Dt t σ) ≤ exp (M.rhat * M.T) := by
  refine exp_le_exp.mpr ?_
  have := M.R_lip (t + σ) t
  rw [show t + σ - t = σ by ring, abs_of_nonneg hσ.1] at this
  have h1 := le_abs_self (M.R (t + σ) - M.R t)
  have h2 : M.rhat * σ ≤ M.rhat * M.T :=
    mul_le_mul_of_nonneg_left (by linarith [hσ.2, ht.1]) M.rhat_nonneg
  unfold Dt; linarith

set_option maxHeartbeats 1000000 in
/-- **Step 2 of the proof of Lemma 25: the value is Lipschitz in wealth**, uniformly in time.
From `a`, the household follows a plan of `a' = a + Δ` and cuts consumption to disposable income
at the limit; this costs at most `z̲^{-γ} e^{r̂T} Δ` in utility and `L∞ e^{r̂T} Δ` in terminal
value. -/
theorem v_lip_ereal (j : Bool) {a a' t : ℝ} (ht : t ∈ Icc 0 M.T) (ha : M.abar ≤ a)
    (haa : a ≤ a') :
    M.v j a' t ≤ M.v j a t +
      ((2 * M.zlo ^ (-M.γ) * exp (M.rhat * M.T) * (a' - a) : ℝ) : EReal) := by
  classical
  refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = a' - a := ⟨_, rfl⟩
  have hΔ : 0 ≤ Δ := by rw [hΔdef]; linarith
  have ha' : a' = a + Δ := by rw [hΔdef]; ring
  rw [← hΔdef]
  obtain ⟨K, hKdef⟩ : ∃ K, K = M.zlo ^ (-M.γ) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; exact (rpow_pos_of_pos M.zlo_pos _).le
  obtain ⟨eT, heTdef⟩ : ∃ e, e = exp (M.rhat * M.T) := ⟨_, rfl⟩
  have heT : 1 ≤ eT := by rw [heTdef]; exact one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  rw [← hKdef, ← heTdef]
  set H := M.T - t with hHdef
  have hH : 0 ≤ H := sub_nonneg.mpr ht.2
  by_cases h : M.obj t a' j c = ⊥
  · rw [h]; exact bot_le
  obtain ⟨hpos, hint, hterm⟩ := M.obj_ne_bot h
  set c' := M.reflT t j a c with hc'def
  have hP : IsPlan c' := M.isPlan_reflT t j a hc
  have hDg : M.Dt t = Dg (fun s => M.r (t + s)) := M.Dt_eq_Dg t
  -- feasibility of the reflected plan from `a`
  have hf' : M.Feasible t a j c' := by
    filter_upwards [hf] with ω hω
    refine ⟨intervalIntegrable_reflPlan (M.measurable_r_t t) (M.r_t_bound t) (M.hpos_t t) hc hω.1,
      fun σ hσ => ?_⟩
    rw [hDg]
    exact abar_le_wealth_reflPlan (Δ := Δ) (M.measurable_r_t t) (M.r_t_bound t) (M.hpos_t t) hc
      hH ha hω.1 hσ
  -- the consumption cut
  set cut : ℝ × Path → ℝ := fun p => exp (-(M.ρ * p.1)) * (c p.1 p.2 - c' p.1 p.2) with hcutdef
  have hcutm : Measurable cut :=
    (by fun_prop : Measurable fun p : ℝ × Path => exp (-(M.ρ * p.1))).mul (hc.meas.sub hP.meas)
  have hnn : ∀ σ ω, 0 ≤ c σ ω - c' σ ω := fun σ ω => by
    have := M.reflT_le t j a c σ ω; linarith
  have hsec : ∀ᵐ ω ∂(M.P j), Integrable (fun σ => cut (σ, ω)) (volume.restrict (Icc 0 H)) ∧
      ∫ σ, ‖cut (σ, ω)‖ ∂(volume.restrict (Icc 0 H)) ≤ eT * Δ := by
    filter_upwards [hf] with ω hω
    have hω' : ∀ σ ∈ Icc 0 H, M.abar ≤ wealth M.y (Dg fun s => M.r (t + s)) (a + Δ) j c σ ω := by
      intro σ hσ; rw [← hDg, ← ha']; exact hω.2 σ hσ
    have hcI := hω.1
    have hrI := intervalIntegrable_reflPlan (j := j) (a := a) (M.measurable_r_t t)
      (M.r_t_bound t) (M.hpos_t t) hc hcI
    have hcut := integral_cut_eq (y := M.y) (abar := M.abar) (j := j) (a := a)
      (rr := fun s => M.r (t + s)) (M.measurable_r_t t) (M.r_t_bound t) hH ha hcI ⟨hH, le_rfl⟩
    have hle := ellR_le (y := M.y) (abar := M.abar) (j := j) (a := a) (rr := fun s => M.r (t + s))
      (M.measurable_r_t t) (M.r_t_bound t) hΔ hcI hω' ⟨hH, le_rfl⟩
    -- pointwise `e^{-ρσ} ≤ e^{r̂T} e^{-D(σ)}`
    have hpt : ∀ σ ∈ Icc 0 H, cut (σ, ω) ≤ eT * (exp (-Dg (fun s => M.r (t + s)) σ) *
        (c σ ω - c' σ ω)) := by
      intro σ hσ
      simp only [hcutdef]
      have h1 : exp (-(M.ρ * σ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hσ.1])
      have h2 : 1 ≤ eT * exp (-Dg (fun s => M.r (t + s)) σ) := by
        rw [← hDg, heTdef, ← exp_add]
        have := M.Dt_le t hσ ht
        exact one_le_exp (by linarith [exp_le_exp.mp this])
      have := hnn σ ω
      nlinarith
    have hgI : IntervalIntegrable (fun σ => exp (-Dg (fun s => M.r (t + s)) σ) *
        (c σ ω - c' σ ω)) volume 0 H :=
      (hcI.sub hrI).continuousOn_mul (continuous_expDg (M.measurable_r_t t) (M.r_t_bound t)).continuousOn
    have hgI' : IntegrableOn (fun σ => exp (-Dg (fun s => M.r (t + s)) σ) * (c σ ω - c' σ ω))
        (Icc 0 H) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hH).mp hgI
    have hcI' : IntegrableOn (fun σ => cut (σ, ω)) (Icc 0 H) := by
      refine (hgI'.const_mul eT).mono' (hcutm.comp (measurable_id.prodMk
        measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hnn σ ω))]
      exact hpt σ hσ
    refine ⟨hcI', ?_⟩
    have e1 : ∫ σ, ‖cut (σ, ω)‖ ∂(volume.restrict (Icc 0 H)) = ∫ σ in Icc 0 H, cut (σ, ω) := by
      congr 1; funext σ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hnn σ ω))]
    rw [e1]
    calc ∫ σ in Icc 0 H, cut (σ, ω) ≤ ∫ σ in Icc 0 H, eT * (exp (-Dg (fun s => M.r (t + s)) σ) *
          (c σ ω - c' σ ω)) := setIntegral_mono_on hcI' (hgI'.const_mul eT) measurableSet_Icc hpt
      _ = eT * ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω := by
          have hcut' : ∫ σ in (0:ℝ)..H, exp (-Dg (fun s => M.r (t + s)) σ) * (c σ ω - c' σ ω) =
              ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω := hcut
          rw [integral_const_mul, setIntegral_Icc_eq_intervalIntegral hH, hcut']
      _ ≤ eT * Δ := mul_le_mul_of_nonneg_left hle (by linarith)
  have hcutI : Integrable cut (M.meas j H) := integrable_prod_of_sections hcutm hsec
  have hcutle : ∫ p, cut p ∂(M.meas j H) ≤ eT * Δ := by
    rw [meas, integral_prod_symm _ hcutI]
    have h1 := integral_mono_ae hcutI.integral_prod_right (integrable_const (μ := M.P j) (eT * Δ))
      (by filter_upwards [hsec] with ω hω
          exact le_trans (le_abs_self _) (le_trans (abs_integral_le_integral_abs) (by
            simpa [Real.norm_eq_abs] using hω.2)))
    rw [integral_const, probReal_univ, one_smul] at h1
    exact h1
  -- utilities
  have hcmp : ∀ᵐ p ∂(M.meas j H), M.run c p - K * cut p ≤ M.run c' p ∧ M.run c' p ≤ M.run c p := by
    have hpos' : ∀ᵐ p ∂(M.meas j H), 1 ≤ M.γ → 0 < c p.1 p.2 := by
      by_cases hγ : 1 ≤ M.γ
      · filter_upwards [hpos hγ] with p hp using fun _ => hp
      · exact ae_of_all _ fun p h => absurd h hγ
    filter_upwards [hpos'] with p hp
    have hd := M.dispInc_ge (state j p.1 p.2) (M.hr_hi (t + p.1))
    obtain ⟨h1, h2⟩ := util_cut M.hγ (hc.nonneg p.1 p.2) hp M.zlo_pos hd
      (0 ≤ p.1 ∧ ellR M.y (fun s => M.r (t + s)) M.abar j a c p.1 p.2 =
        GR M.y (fun s => M.r (t + s)) M.abar j a c p.1 p.2)
    have he := exp_pos (-(M.ρ * p.1))
    simp only [Primitives.run, hcutdef, hc'def, reflT, reflPlan, dispInc] at h1 h2 ⊢
    constructor
    · rw [← hKdef] at h1; nlinarith
    · nlinarith
  have hint' : Integrable (M.run c') (M.meas j H) := by
    refine (hint.abs.add (hcutI.const_mul K)).mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun p : ℝ × Path => exp (-(M.ρ * p.1))).mul
        ((measurable_util M.γ).comp hP.meas)).aestronglyMeasurable
    · filter_upwards [hcmp] with p hp
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.add_apply]
      have h0 : 0 ≤ K * cut p := mul_nonneg hK (mul_nonneg (exp_pos _).le (hnn p.1 p.2))
      constructor
      · have := neg_abs_le (M.run c p); linarith [hp.1]
      · have := le_abs_self (M.run c p); linarith [hp.2]
  have hposc' : M.PosCons (M.meas j H) c' := by
    intro hγ
    filter_upwards [hpos hγ] with p hp
    exact lt_of_lt_of_le (lt_min hp M.zlo_pos) (M.reflT_ge t j a hc p.1 p.2)
  -- terminal values
  have htcmp : ∀ᵐ ω ∂(M.P j), M.term t a' j c ω - K * (eT * Δ) ≤ M.term t a j c' ω ∧
      M.term t a j c' ω ≤ M.term t a' j c ω := by
    filter_upwards [hf] with ω hω
    have hcI := hω.1
    have hw := wealth_reflPlan (j := j) (a := a) (Δ := Δ) (M.measurable_r_t t) (M.r_t_bound t)
      (M.hpos_t t) hc hH ha hcI ⟨hH, le_rfl⟩
    have hω' : ∀ σ ∈ Icc 0 H, M.abar ≤ wealth M.y (Dg fun s => M.r (t + s)) (a + Δ) j c σ ω := by
      intro σ hσ; rw [← hDg, ← ha']; exact hω.2 σ hσ
    have hle := ellR_le (y := M.y) (abar := M.abar) (j := j) (a := a) (rr := fun s => M.r (t + s))
      (M.measurable_r_t t) (M.r_t_bound t) hΔ hcI hω' ⟨hH, le_rfl⟩
    have hφ := intervalIntegrable_phiR (y := M.y) (abar := M.abar) (j := j)
      (M.measurable_r_t t) (M.r_t_bound t) hcI
    have hGc := Skorokhod.continuousOn_prim (G0 := M.abar - a) hφ
    have hge0 : 0 ≤ ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω := by
      rw [ellR_eq_runMax hGc ⟨hH, le_rfl⟩]; exact Skorokhod.runMax_nonneg hGc hH le_rfl
    rw [← hDg] at hw
    set W' := wealth M.y (M.Dt t) a' j c H ω
    set W := wealth M.y (M.Dt t) a j c' H ω
    have hW'eq : wealth M.y (M.Dt t) (a + Δ) j c H ω = W' := by rw [← ha']
    rw [hW'eq] at hw
    have hED := M.Dt_le t ⟨hH, le_rfl⟩ ht
    rw [← heTdef] at hED
    have hpe := exp_pos (-M.Dt t H)
    have hepe : exp (M.Dt t H) * exp (-M.Dt t H) = 1 := by rw [← exp_add]; simp
    have hw2 : exp (-M.Dt t H) * W =
        exp (-M.Dt t H) * W' - Δ + ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω := hw
    have hWW : W = W' - exp (M.Dt t H) * (Δ - ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω) := by
      have e1 : W = exp (M.Dt t H) * (exp (-M.Dt t H) * W) := by
        rw [← mul_assoc, hepe, one_mul]
      rw [e1, hw2]
      have e2 : exp (M.Dt t H) * (exp (-M.Dt t H) * W') = W' := by
        rw [← mul_assoc, hepe, one_mul]
      calc exp (M.Dt t H) * (exp (-M.Dt t H) * W' - Δ + ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω)
          = exp (M.Dt t H) * (exp (-M.Dt t H) * W') - exp (M.Dt t H) *
              (Δ - ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω) := by ring
        _ = W' - exp (M.Dt t H) * (Δ - ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω) := by
          rw [e2]
    have hWf : M.abar ≤ W := by
      have hh := abar_le_wealth_reflPlan (j := j) (Δ := Δ) (M.measurable_r_t t) (M.r_t_bound t)
        (M.hpos_t t) hc hH ha hcI ⟨hH, le_rfl⟩
      rw [← hDg] at hh; exact hh
    have hdiff : 0 ≤ W' - W ∧ W' - W ≤ eT * Δ := by
      constructor
      · rw [hWW]; have := mul_nonneg (exp_pos (M.Dt t H)).le (sub_nonneg.mpr hle); linarith
      · rw [hWW]
        have h1 : exp (M.Dt t H) * (Δ - ellR M.y (fun s => M.r (t + s)) M.abar j a c H ω) ≤
            exp (M.Dt t H) * Δ :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        have h2 : exp (M.Dt t H) * Δ ≤ eT * Δ := mul_le_mul_of_nonneg_right hED hΔ
        linarith
    rw [M.term_eq, M.term_eq]
    have hlip := M.termF_lip (state j H ω) hWf (show W ≤ W' by linarith [hdiff.1])
    have hmono := M.termF_mono (state j H ω) hWf (show W ≤ W' by linarith [hdiff.1])
    have : K * (W' - W) ≤ K * (eT * Δ) := mul_le_mul_of_nonneg_left hdiff.2 hK
    rw [← hKdef] at hlip
    constructor <;> linarith
  have hterm'' : Integrable (M.term t a j c') (M.P j) := by
    refine (hterm.abs.add (integrable_const (K * (eT * Δ)))).mono'
      (M.measurable_term t a j hP.meas).aestronglyMeasurable ?_
    filter_upwards [htcmp] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    have h0 : 0 ≤ K * (eT * Δ) := mul_nonneg hK (mul_nonneg (by linarith) hΔ)
    constructor
    · have := neg_abs_le (M.term t a' j c ω); linarith [hω.1]
    · have := le_abs_self (M.term t a' j c ω); linarith [hω.2]
  have hle' : M.obj t a j c' ≤ M.v j a t :=
    le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.Feasible t a j c) =>
      M.obj t a j c) c' ⟨hP, hf'⟩ le_rfl
  rw [M.obj_eq hpos hint hterm]
  rw [M.obj_eq hposc' hint' hterm''] at hle'
  have hrunineq : ∫ p, M.run c p ∂(M.meas j H) ≤ ∫ p, M.run c' p ∂(M.meas j H) + K * (eT * Δ) := by
    have h1 : ∫ p, (M.run c p - K * cut p) ∂(M.meas j H) ≤ ∫ p, M.run c' p ∂(M.meas j H) :=
      integral_mono_ae (hint.sub (hcutI.const_mul K)) hint' (hcmp.mono fun p hp => hp.1)
    rw [integral_sub hint (hcutI.const_mul K), integral_const_mul] at h1
    have := mul_le_mul_of_nonneg_left hcutle hK
    linarith
  have htermineq : ∫ ω, M.term t a' j c ω ∂(M.P j) ≤ ∫ ω, M.term t a j c' ω ∂(M.P j) + K * (eT * Δ) := by
    have h1 := integral_mono_ae (hterm.sub (integrable_const (K * (eT * Δ)))) hterm''
      (htcmp.mono fun ω hω => hω.1)
    simp only [Pi.sub_apply] at h1
    rw [integral_sub hterm (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    linarith
  have hexp1 : exp (-(M.ρ * H)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ])
  have hK2 : 0 ≤ K * (eT * Δ) := mul_nonneg hK (mul_nonneg (by linarith) hΔ)
  have h3 := mul_le_mul_of_nonneg_left htermineq (exp_pos (-(M.ρ * H))).le
  have h4 : exp (-(M.ρ * H)) * (K * (eT * Δ)) ≤ K * (eT * Δ) := mul_le_of_le_one_left hK2 hexp1
  calc (((∫ p, M.run c p ∂(M.meas j H)) + exp (-(M.ρ * H)) * ∫ ω, M.term t a' j c ω ∂(M.P j) : ℝ) :
        EReal)
      ≤ (((∫ p, M.run c' p ∂(M.meas j H)) + exp (-(M.ρ * H)) * ∫ ω, M.term t a j c' ω ∂(M.P j) +
          2 * K * eT * Δ : ℝ) : EReal) := by
        refine EReal.coe_le_coe_iff.mpr ?_
        have e : exp (-(M.ρ * H)) * (∫ ω, M.term t a j c' ω ∂(M.P j) + K * (eT * Δ)) =
            exp (-(M.ρ * H)) * ∫ ω, M.term t a j c' ω ∂(M.P j) +
              exp (-(M.ρ * H)) * (K * (eT * Δ)) := by ring
        linarith
    _ = (((∫ p, M.run c' p ∂(M.meas j H)) + exp (-(M.ρ * H)) * ∫ ω, M.term t a j c' ω ∂(M.P j) :
          ℝ) : EReal) + ((2 * K * eT * Δ : ℝ) : EReal) := by rw [← EReal.coe_add]
    _ ≤ M.v j a t + ((2 * K * eT * Δ : ℝ) : EReal) := add_le_add hle' le_rfl

instance (j : Bool) (H : ℝ) : IsFiniteMeasure (M.meas j H) := by
  unfold meas; infer_instance

lemma ae_meas_mem (j : Bool) (H : ℝ) : ∀ᵐ p ∂(M.meas j H), p.1 ∈ Icc 0 H := by
  rw [ae_iff, meas]
  have : {p : ℝ × Path | ¬ p.1 ∈ Icc 0 H} = (Icc 0 H)ᶜ ×ˢ (univ : Set Path) := by ext; simp
  rw [this, Measure.prod_prod, Measure.restrict_apply' measurableSet_Icc, compl_inter_self,
    measure_empty, zero_mul]

lemma meas_real_univ (j : Bool) {H : ℝ} (hH : 0 ≤ H) : (M.meas j H).real univ = H := by
  rw [Measure.real, meas, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := M.P j), mul_one,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), sub_zero]

/-- The plan that consumes disposable income, from date `t`. -/
noncomputable def dispT (t : ℝ) (j : Bool) : ℝ → Path → ℝ :=
  dispPlan M.y (fun s => M.r (t + s)) M.abar j

lemma isPlan_dispT (t : ℝ) (j : Bool) : IsPlan (M.dispT t j) :=
  isPlan_dispPlan (M.measurable_r_t t) (M.hpos_t t)

lemma dispT_bounds (t : ℝ) (j : Bool) (σ : ℝ) (ω : Path) :
    M.zlo ≤ M.dispT t j σ ω ∧ M.dispT t j σ ω ≤ M.y true + M.rhat * (-M.abar) := by
  constructor
  · exact M.dispInc_ge _ (M.hr_hi _)
  · unfold dispT dispPlan
    have h1 := M.y_le (state j σ ω)
    have h2 : M.r (t + σ) * M.abar ≤ M.rhat * (-M.abar) := by
      have := M.abs_r_le (t + σ)
      have ha : 0 ≤ -M.abar := by linarith [M.habar]
      nlinarith [neg_abs_le (M.r (t + σ)), abs_nonneg (M.r (t + σ))]
    linarith

lemma wealth_dispT (t a : ℝ) (j : Bool) (σ : ℝ) (ω : Path) :
    wealth M.y (M.Dt t) a j (M.dispT t j) σ ω = M.abar + (a - M.abar) * exp (M.Dt t σ) := by
  rw [M.Dt_eq_Dg]
  exact wealth_disp (M.measurable_r_t t) (M.r_t_bound t) M.abar a j σ ω

lemma feasible_dispT {t a : ℝ} (j : Bool) (ha : M.abar ≤ a) : M.Feasible t a j (M.dispT t j) := by
  refine ae_of_all _ fun ω => ⟨?_, fun σ _ => ?_⟩
  · exact intervalIntegrable_dispInc (M.measurable_r_t t) (M.r_t_bound t) ω 0 _
  · rw [M.wealth_dispT]
    have := exp_pos (M.Dt t σ)
    nlinarith

/-- A bound on utility at disposable income. -/
noncomputable def Ud : ℝ := |util M.γ M.zlo| + |util M.γ (M.y true + M.rhat * (-M.abar))|

lemma abs_util_dispT (t : ℝ) (j : Bool) (σ : ℝ) (ω : Path) :
    |util M.γ (M.dispT t j σ ω)| ≤ M.Ud := by
  obtain ⟨h1, h2⟩ := M.dispT_bounds t j σ ω
  have hm1 := util_mono M.hγ M.zlo_pos h1
  have hm2 := util_mono M.hγ (lt_of_lt_of_le M.zlo_pos h1) h2
  unfold Ud
  rw [abs_le]
  constructor
  · have := neg_abs_le (util M.γ M.zlo); linarith [abs_nonneg (util M.γ (M.y true + M.rhat * (-M.abar)))]
  · have := le_abs_self (util M.γ (M.y true + M.rhat * (-M.abar))); linarith [abs_nonneg (util M.γ M.zlo)]

set_option maxHeartbeats 1000000 in
/-- **Step 1, lower bound.** Consuming disposable income gives a value at least `L`, uniformly in
wealth, date and state. -/
theorem obj_dispT_ge {t a : ℝ} (j : Bool) (ht : t ∈ Icc 0 M.T) (ha : M.abar ≤ a) :
    M.obj t a j (M.dispT t j) ≠ ⊥ ∧
    (((-(M.Ud * M.T) - |min (M.L0 false) (M.L0 true)|) : ℝ) : EReal) ≤ M.obj t a j (M.dispT t j) := by
  classical
  set H := M.T - t with hHdef
  have hH : 0 ≤ H := sub_nonneg.mpr ht.2
  have hP := M.isPlan_dispT t j
  have hpos : M.PosCons (M.meas j H) (M.dispT t j) :=
    fun _ => ae_of_all _ fun p => lt_of_lt_of_le M.zlo_pos (M.dispT_bounds t j p.1 p.2).1
  have hrunb : ∀ p : ℝ × Path, ‖M.run (M.dispT t j) p‖ ≤ M.Ud * exp (-(M.ρ * p.1)) := by
    intro p
    simp only [Primitives.run, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (M.abs_util_dispT t j p.1 p.2) (exp_pos _).le
  have hint : Integrable (M.run (M.dispT t j)) (M.meas j H) := by
    have hg : Integrable (fun p : ℝ × Path => M.Ud * 1) (M.meas j H) := integrable_const _
    refine hg.mono' (((by fun_prop : Measurable fun p : ℝ × Path => exp (-(M.ρ * p.1))).mul
      ((measurable_util M.γ).comp hP.meas)).aestronglyMeasurable) ?_
    filter_upwards [M.ae_meas_mem j H] with p hp
    refine le_trans (hrunb p) ?_
    have h1 : exp (-(M.ρ * p.1)) ≤ 1 :=
      exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hp.1; linarith)
    have hU : 0 ≤ M.Ud := by unfold Ud; positivity
    rw [mul_one]; exact mul_le_of_le_one_right hU h1
  -- the terminal value of the disposable income plan
  set W := M.abar + (a - M.abar) * exp (M.Dt t H) with hWdef
  have hW : M.abar ≤ W := by
    rw [hWdef]
    have := mul_nonneg (sub_nonneg.mpr ha) (exp_pos (M.Dt t H)).le
    linarith
  have hterm_eq : ∀ ω, M.term t a j (M.dispT t j) ω = M.termF (state j H ω) W := by
    intro ω; rw [M.term_eq, M.wealth_dispT]
  have htermb : ∀ ω, min (M.L0 false) (M.L0 true) ≤ M.term t a j (M.dispT t j) ω ∧
      |M.term t a j (M.dispT t j) ω| ≤ |M.termF false W| + |M.termF true W| := by
    intro ω
    rw [hterm_eq]
    constructor
    · have := (M.vinf_toReal_bounds (state j H ω) hW one_pos).1
      rcases Bool.eq_false_or_eq_true (state j H ω) with hs | hs
      · rw [hs] at this ⊢; exact le_trans (min_le_right _ _) this
      · rw [hs] at this ⊢; exact le_trans (min_le_left _ _) this
    · rcases Bool.eq_false_or_eq_true (state j H ω) with hs | hs
      · rw [hs]; exact le_add_of_nonneg_left (abs_nonneg _)
      · rw [hs]; exact le_add_of_nonneg_right (abs_nonneg _)
  have hterm : Integrable (M.term t a j (M.dispT t j)) (M.P j) :=
    (integrable_const (|M.termF false W| + |M.termF true W|)).mono'
      (M.measurable_term t a j hP.meas).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (htermb ω).2)
  refine ⟨by rw [M.obj_eq hpos hint hterm]; exact EReal.coe_ne_bot _, ?_⟩
  rw [M.obj_eq hpos hint hterm]
  refine EReal.coe_le_coe_iff.mpr ?_
  -- utility over `[0, H]` is at least `-U_d T`
  have hU : 0 ≤ M.Ud := by unfold Ud; positivity
  have hrun : -(M.Ud * M.T) ≤ ∫ p, M.run (M.dispT t j) p ∂(M.meas j H) := by
    have h1 := abs_integral_le_integral_abs (f := M.run (M.dispT t j)) (μ := M.meas j H)
    have h2 : ∫ p, |M.run (M.dispT t j) p| ∂(M.meas j H) ≤ ∫ _p, M.Ud ∂(M.meas j H) := by
      refine integral_mono_ae hint.abs (integrable_const _) ?_
      filter_upwards [M.ae_meas_mem j H] with p hp
      have h3 := hrunb p
      rw [Real.norm_eq_abs] at h3
      have h4 : exp (-(M.ρ * p.1)) ≤ 1 :=
        exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hp.1; linarith)
      exact le_trans h3 (mul_le_of_le_one_right hU h4)
    rw [integral_const, M.meas_real_univ j hH, smul_eq_mul] at h2
    have hHT : H ≤ M.T := by rw [hHdef]; linarith [ht.1]
    have h5 : H * M.Ud ≤ M.Ud * M.T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hHT hU
    have h6 := neg_abs_le (∫ p, M.run (M.dispT t j) p ∂(M.meas j H))
    linarith
  have hterm' : min (M.L0 false) (M.L0 true) ≤ ∫ ω, M.term t a j (M.dispT t j) ω ∂(M.P j) := by
    have := integral_mono_ae (integrable_const (min (M.L0 false) (M.L0 true))) hterm
      (ae_of_all _ fun ω => (htermb ω).1)
    rwa [integral_const, probReal_univ, one_smul] at this
  have he1 : exp (-(M.ρ * H)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ])
  have he0 := exp_pos (-(M.ρ * H))
  have hL := neg_abs_le (min (M.L0 false) (M.L0 true))
  have h3 : exp (-(M.ρ * H)) * (-|min (M.L0 false) (M.L0 true)|) ≤
      exp (-(M.ρ * H)) * ∫ ω, M.term t a j (M.dispT t j) ω ∂(M.P j) :=
    mul_le_mul_of_nonneg_left (by linarith) he0.le
  have h4 : -|min (M.L0 false) (M.L0 true)| ≤ exp (-(M.ρ * H)) * (-|min (M.L0 false) (M.L0 true)|) := by
    have h0 := abs_nonneg (min (M.L0 false) (M.L0 true))
    have := mul_le_of_le_one_left h0 he1
    linarith
  linarith

lemma Dt_neg_le (t : ℝ) {σ : ℝ} (hσ : σ ∈ Icc 0 (M.T - t)) (ht : t ∈ Icc 0 M.T) :
    exp (-M.Dt t σ) ≤ exp (M.rhat * M.T) := by
  refine exp_le_exp.mpr ?_
  have := M.R_lip (t + σ) t
  rw [show t + σ - t = σ by ring, abs_of_nonneg hσ.1] at this
  have h1 := neg_abs_le (M.R (t + σ) - M.R t)
  have h2 : M.rhat * σ ≤ M.rhat * M.T :=
    mul_le_mul_of_nonneg_left (by linarith [hσ.2, ht.1]) M.rhat_nonneg
  unfold Dt; linarith

/-- The budget of the household problem along a path, in units of the starting date:
consumption plus the terminal wealth above the limit is at most `(a - a̲) + K₁`. -/
lemma budget_T {t a : ℝ} (ht : t ∈ Icc 0 M.T) {j : Bool} {c : ℝ → Path → ℝ} {ω : Path}
    (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 (M.T - t)) :
    (∫ τ in (0:ℝ)..(M.T - t), exp (-M.Dt t τ) * c τ ω) +
      exp (-M.Dt t (M.T - t)) * (wealth M.y (M.Dt t) a j c (M.T - t) ω - M.abar) ≤
      (a - M.abar) + (M.y true * exp (M.rhat * M.T) * M.T +
        (exp (M.rhat * M.T) - 1) * (-M.abar)) := by
  set H := M.T - t with hHdef
  have hH : 0 ≤ H := sub_nonneg.mpr ht.2
  have h := deflated_wealth_gen M.y (M.Dt t) a j c H ω
  have hDc : Continuous fun τ => exp (-M.Dt t τ) := by
    unfold Dt
    exact ((M.continuous_R.comp (continuous_const.add continuous_id)).sub continuous_const).neg.rexp
  have hEc : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * c τ ω) volume 0 H :=
    hcI.continuousOn_mul hDc.continuousOn
  have hy : IntervalIntegrable (fun τ => M.y (state j τ ω)) volume 0 H := by
    refine (intervalIntegrable_const (c := M.y true)).mono_fun
      (M.measurable_y_state j ω).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (M.y_nonneg _), abs_of_nonneg (M.y_nonneg _)]
    exact M.y_le _
  have hEy : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * M.y (state j τ ω)) volume 0 H :=
    hy.continuousOn_mul hDc.continuousOn
  have hsplit : ∫ τ in (0:ℝ)..H, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω) =
      (∫ τ in (0:ℝ)..H, exp (-M.Dt t τ) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..H, exp (-M.Dt t τ) * c τ ω := by
    rw [← intervalIntegral.integral_sub hEy hEc]; congr 1; funext τ; ring
  rw [hsplit] at h
  have hYle : ∫ τ in (0:ℝ)..H, exp (-M.Dt t τ) * M.y (state j τ ω) ≤
      M.y true * exp (M.rhat * M.T) * M.T := by
    have h1 := intervalIntegral.integral_mono_on hH hEy intervalIntegrable_const
      (fun τ hτ => by
        have := M.Dt_neg_le t hτ ht
        calc exp (-M.Dt t τ) * M.y (state j τ ω) ≤ exp (M.rhat * M.T) * M.y true :=
              mul_le_mul this (M.y_le _) (M.y_nonneg _) (exp_pos _).le
          _ = M.y true * exp (M.rhat * M.T) := by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have hHT : H ≤ M.T := by rw [hHdef]; linarith [ht.1]
    have := mul_le_mul_of_nonneg_left hHT (mul_nonneg (M.y_nonneg true) (exp_pos (M.rhat * M.T)).le)
    linarith
  have hEH := M.Dt_neg_le t ⟨hH, le_rfl⟩ ht
  have ha0 : 0 ≤ -M.abar := by linarith [M.habar]
  have : exp (-M.Dt t H) * (-M.abar) ≤ exp (M.rhat * M.T) * (-M.abar) :=
    mul_le_mul_of_nonneg_right hEH ha0
  have e : exp (-M.Dt t H) * (wealth M.y (M.Dt t) a j c H ω - M.abar) =
      exp (-M.Dt t H) * wealth M.y (M.Dt t) a j c H ω + exp (-M.Dt t H) * (-M.abar) := by ring
  rw [e, h]
  linarith

/-- The constant of the budget. -/
noncomputable def K1 : ℝ :=
  M.y true * exp (M.rhat * M.T) * M.T + (exp (M.rhat * M.T) - 1) * (-M.abar)

lemma K1_nonneg : 0 ≤ M.K1 := by
  unfold K1
  have h1 : 1 ≤ exp (M.rhat * M.T) := one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  have := M.y_nonneg true
  have : 0 ≤ -M.abar := by linarith [M.habar]
  have := M.hT.le
  positivity

set_option maxHeartbeats 1000000 in
/-- **Step 1, upper bound along a path**, by the dual bound and the budget. -/
theorem path_upper {t a ν : ℝ} (ht : t ∈ Icc 0 M.T) (hν : 0 < ν) {j : Bool}
    {c : ℝ → Path → ℝ} (hc : IsPlan c) {ω : Path}
    (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 (M.T - t))
    (hw : M.abar ≤ wealth M.y (M.Dt t) a j c (M.T - t) ω)
    (hrun : IntegrableOn (fun σ => M.run c (σ, ω)) (Icc 0 (M.T - t)))
    (hpos : 1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 (M.T - t))), 0 < c σ ω) :
    (∫ σ in Icc 0 (M.T - t), M.run c (σ, ω)) + exp (-(M.ρ * (M.T - t))) * M.term t a j c ω ≤
      (M.T + 1 / M.ρ) * max (hstar M.γ ν) 0 +
        exp (M.rhat * M.T) * ν * ((a - M.abar) + (M.K1 + M.y true / (M.rinf * exp (M.rhat * M.T)))) := by
  set H := M.T - t with hHdef
  have hH : 0 ≤ H := sub_nonneg.mpr ht.2
  set eT := exp (M.rhat * M.T) with heTdef
  have heT : 1 ≤ eT := one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  set Hp := max (hstar M.γ ν) 0 with hHpdef
  have hHp : 0 ≤ Hp := le_max_right _ _
  -- utility on `[0, H]`
  have hcI' : IntegrableOn (fun σ => c σ ω) (Icc 0 H) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hH).mp hcI
  have hU : ∫ σ in Icc 0 H, M.run c (σ, ω) ≤
      (hstar M.γ ν * ∫ σ in Icc 0 H, exp (-(M.ρ * σ))) +
        ν * ∫ σ in Icc 0 H, exp (-(M.ρ * σ)) * c σ ω :=
    integral_util_le M.hρ.le (fun σ => hc.nonneg σ ω) hpos hcI' hrun
      (fun c' hc0 hc' => util_sub_le_hstar M.hγ hν hc0 hc')
  obtain ⟨hI0, hIlo, hIh⟩ : 0 ≤ ∫ σ in Icc 0 H, exp (-(M.ρ * σ)) ∧
      H - M.ρ * H ^ 2 ≤ ∫ σ in Icc 0 H, exp (-(M.ρ * σ)) ∧ ∫ σ in Icc 0 H, exp (-(M.ρ * σ)) ≤ H := by
    have h1 : 0 ≤ ∫ σ in Icc 0 H, exp (-(M.ρ * σ)) := by
      apply setIntegral_nonneg measurableSet_Icc; intro σ _; exact (exp_pos _).le
    exact ⟨h1, (setIntegral_exp_bounds M.hρ.le hH).1, (setIntegral_exp_bounds M.hρ.le hH).2⟩
  have hHT : H ≤ M.T := by rw [hHdef]; linarith [ht.1]
  have hhs : hstar M.γ ν * (∫ σ in Icc 0 H, exp (-(M.ρ * σ))) ≤ Hp * M.T :=
    calc hstar M.γ ν * (∫ σ in Icc 0 H, exp (-(M.ρ * σ))) ≤ Hp * (∫ σ in Icc 0 H, exp (-(M.ρ * σ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hI0
      _ ≤ Hp * M.T := mul_le_mul_of_nonneg_left (le_trans hIh hHT) hHp
  -- discounted consumption is at most `e^{r̂T}` times deflated consumption
  have hDc : Continuous fun τ => exp (-M.Dt t τ) := by
    unfold Dt
    exact ((M.continuous_R.comp (continuous_const.add continuous_id)).sub continuous_const).neg.rexp
  have hJ : ∫ σ in Icc 0 H, exp (-(M.ρ * σ)) * c σ ω ≤
      eT * ∫ τ in (0:ℝ)..H, exp (-M.Dt t τ) * c τ ω := by
    have h1 : IntegrableOn (fun σ => exp (-(M.ρ * σ)) * c σ ω) (Icc 0 H) := by
      refine hcI'.bdd_mul (c := 1) ?_ ?_
      · exact ((by fun_prop : Continuous fun σ : ℝ => exp (-(M.ρ * σ)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hσ.1; linarith)
    have h2 : IntegrableOn (fun σ => eT * (exp (-M.Dt t σ) * c σ ω)) (Icc 0 H) :=
      (hcI'.continuousOn_mul hDc.continuousOn isCompact_Icc).const_mul eT
    rw [← setIntegral_Icc_eq_intervalIntegral hH, ← integral_const_mul]
    refine setIntegral_mono_on h1 h2 measurableSet_Icc fun σ hσ => ?_
    have h3 : exp (-(M.ρ * σ)) ≤ 1 := exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hσ.1; linarith)
    have h4 : 1 ≤ eT * exp (-M.Dt t σ) := by
      rw [heTdef, ← exp_add]
      exact one_le_exp (by linarith [exp_le_exp.mp (M.Dt_le t hσ ht)])
    have h5 := hc.nonneg σ ω
    nlinarith
  -- the terminal value
  set W := wealth M.y (M.Dt t) a j c H ω with hWdef
  have hterm : M.term t a j c ω ≤ Hp / M.ρ + ν * ((W - M.abar) + M.y true / M.rinf) := by
    rw [M.term_eq]
    have := (M.vinf_toReal_bounds (state j H ω) hw hν).2
    unfold Primitives.termF; linarith
  have hUt : 0 ≤ Hp / M.ρ + ν * ((W - M.abar) + M.y true / M.rinf) := by
    have := div_nonneg (M.y_nonneg true) M.hrinf.le
    have := div_nonneg hHp M.hρ.le
    have : 0 ≤ W - M.abar := by linarith
    positivity
  have hexp : exp (-(M.ρ * H)) ≤ 1 := exp_le_one_iff.mpr (by have := mul_nonneg M.hρ.le hH; linarith)
  have hterm2 : exp (-(M.ρ * H)) * M.term t a j c ω ≤
      Hp / M.ρ + ν * (eT * (exp (-M.Dt t H) * (W - M.abar))) + ν * (M.y true / M.rinf) := by
    have h1 := mul_le_mul_of_nonneg_left hterm (exp_pos (-(M.ρ * H))).le
    have h2 : exp (-(M.ρ * H)) * (Hp / M.ρ) ≤ Hp / M.ρ :=
      mul_le_of_le_one_left (div_nonneg hHp M.hρ.le) hexp
    have hWa : 0 ≤ W - M.abar := by linarith
    have h3 : exp (-(M.ρ * H)) * (W - M.abar) ≤ eT * (exp (-M.Dt t H) * (W - M.abar)) := by
      have h4 : 1 ≤ eT * exp (-M.Dt t H) := by
        rw [heTdef, ← exp_add]
        exact one_le_exp (by linarith [exp_le_exp.mp (M.Dt_le t ⟨hH, le_rfl⟩ ht)])
      nlinarith
    have h5 : exp (-(M.ρ * H)) * (M.y true / M.rinf) ≤ M.y true / M.rinf :=
      mul_le_of_le_one_left (div_nonneg (M.y_nonneg true) M.hrinf.le) hexp
    have e : exp (-(M.ρ * H)) * (Hp / M.ρ + ν * ((W - M.abar) + M.y true / M.rinf)) =
        exp (-(M.ρ * H)) * (Hp / M.ρ) + ν * (exp (-(M.ρ * H)) * (W - M.abar)) +
          ν * (exp (-(M.ρ * H)) * (M.y true / M.rinf)) := by ring
    have h6 := mul_le_mul_of_nonneg_left h3 hν.le
    have h7 := mul_le_mul_of_nonneg_left h5 hν.le
    linarith
  have hbud := M.budget_T (a := a) (j := j) ht hcI
  rw [← hHdef, ← hWdef] at hbud
  -- combine
  have hfin : ν * (eT * ∫ τ in (0:ℝ)..H, exp (-M.Dt t τ) * c τ ω) +
      ν * (eT * (exp (-M.Dt t H) * (W - M.abar))) ≤ eT * ν * ((a - M.abar) + M.K1) := by
    have := mul_le_mul_of_nonneg_left hbud (mul_nonneg (by linarith : (0:ℝ) ≤ eT) hν.le)
    unfold K1
    nlinarith
  have hy : ν * (M.y true / M.rinf) = eT * ν * (M.y true / (M.rinf * eT)) := by
    field_simp
  have hJν := mul_le_mul_of_nonneg_left hJ hν.le
  have e1 : eT * ν * ((a - M.abar) + (M.K1 + M.y true / (M.rinf * eT))) =
      eT * ν * ((a - M.abar) + M.K1) + eT * ν * (M.y true / (M.rinf * eT)) := by ring
  have e2 : (M.T + 1 / M.ρ) * Hp = Hp * M.T + Hp / M.ρ := by ring
  linarith

/-- The upper bound of Step 1 for the value. -/
theorem v_le (j : Bool) (a : ℝ) {t ν : ℝ} (ht : t ∈ Icc 0 M.T) (hν : 0 < ν) :
    M.v j a t ≤ (((M.T + 1 / M.ρ) * max (hstar M.γ ν) 0 +
      exp (M.rhat * M.T) * ν * ((a - M.abar) +
        (M.K1 + M.y true / (M.rinf * exp (M.rhat * M.T)))) : ℝ) : EReal) := by
  classical
  refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
  by_cases h : M.obj t a j c = ⊥
  · rw [h]; exact bot_le
  obtain ⟨hpos, hint, hterm⟩ := M.obj_ne_bot h
  rw [M.obj_eq hpos hint hterm]
  refine EReal.coe_le_coe_iff.mpr ?_
  set B := (M.T + 1 / M.ρ) * max (hstar M.γ ν) 0 + exp (M.rhat * M.T) * ν * ((a - M.abar) +
    (M.K1 + M.y true / (M.rinf * exp (M.rhat * M.T))))
  have h1 : Integrable (fun ω => ∫ σ in Icc 0 (M.T - t), M.run c (σ, ω)) (M.P j) :=
    hint.integral_prod_right
  have h2 : Integrable (fun ω => exp (-(M.ρ * (M.T - t))) * M.term t a j c ω) (M.P j) :=
    hterm.const_mul _
  have heq : (∫ p, M.run c p ∂(M.meas j (M.T - t))) +
      exp (-(M.ρ * (M.T - t))) * ∫ ω, M.term t a j c ω ∂(M.P j) =
      ∫ ω, ((∫ σ in Icc 0 (M.T - t), M.run c (σ, ω)) +
        exp (-(M.ρ * (M.T - t))) * M.term t a j c ω) ∂(M.P j) := by
    rw [meas, integral_prod_symm _ hint, integral_add h1 h2, integral_const_mul]
  rw [heq]
  have hb : ∀ᵐ ω ∂(M.P j), (∫ σ in Icc 0 (M.T - t), M.run c (σ, ω)) +
      exp (-(M.ρ * (M.T - t))) * M.term t a j c ω ≤ B := by
    filter_upwards [hf, hint.prod_left_ae, M.posCons_ae hc hpos] with ω hω hrun hp
    exact M.path_upper ht hν hc hω.1 (hω.2 _ ⟨sub_nonneg.mpr ht.2, le_rfl⟩) hrun hp
  have := integral_mono_ae (h1.add h2) (integrable_const (μ := M.P j) B) hb
  rwa [integral_const, probReal_univ, one_smul] at this

lemma v_ge_disp (j : Bool) {a t : ℝ} (ht : t ∈ Icc 0 M.T) (ha : M.abar ≤ a) :
    (((-(M.Ud * M.T) - |min (M.L0 false) (M.L0 true)|) : ℝ) : EReal) ≤ M.v j a t :=
  le_trans (M.obj_dispT_ge j ht ha).2 (le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ)
    (_ : IsPlan c ∧ M.Feasible t a j c) => M.obj t a j c) (M.dispT t j)
    ⟨M.isPlan_dispT t j, M.feasible_dispT j ha⟩ le_rfl)

/-- **Step 1 of the proof of Lemma 25 (growth).** The value is finite on `[a̲, ∞) × [0, T]` and
grows less than linearly in wealth. -/
theorem step1 : M.Step1 := by
  have hfin : ∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T → M.v j a t ≠ ⊥ ∧ M.v j a t ≠ ⊤ :=
    fun j a t ha ht => ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (M.v_ge_disp j ht ha),
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (M.v_le j a ht one_pos)⟩
  refine ⟨hfin, ?_⟩
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, h⟩ := growth_of_dual (γ := M.γ) (A := M.T + 1 / M.ρ)
    (K := M.K1 + M.y true / (M.rinf * exp (M.rhat * M.T)))
    (L := -(M.Ud * M.T) - |min (M.L0 false) (M.L0 true)|) (E := exp (M.rhat * M.T)) M.hγ
    (by have := M.hρ; have := M.hT; positivity)
    (by have := M.K1_nonneg; have := div_nonneg (M.y_nonneg true)
          (mul_pos M.hrinf (exp_pos (M.rhat * M.T))).le; linarith) (exp_pos _)
  refine ⟨C, ϑ, hC, hϑ0, hϑ1, fun j a t ha ht => h (a - M.abar) _ (by linarith) ?_ fun ν hν => ?_⟩
  · have := M.v_ge_disp j ht ha
    obtain ⟨hb, htop⟩ := hfin j a t ha ht
    rw [← EReal.coe_toReal htop hb] at this
    exact EReal.coe_le_coe_iff.mp this
  · have := M.v_le j a ht hν
    obtain ⟨hb, htop⟩ := hfin j a t ha ht
    rw [← EReal.coe_toReal htop hb] at this
    have := EReal.coe_le_coe_iff.mp this
    linarith

/-- **Step 2 of the proof of Lemma 25 (continuity in wealth).** The value is nondecreasing and
Lipschitz in wealth, uniformly in time. -/
theorem step2 : M.Step2 := by
  have h1 := M.step1
  refine ⟨fun j a a' t ha haa ht => M.v_mono j ht ha haa,
    2 * M.zlo ^ (-M.γ) * exp (M.rhat * M.T), by
      have := rpow_pos_of_pos M.zlo_pos (-M.γ); have := exp_pos (M.rhat * M.T); positivity,
    fun j a a' t ha haa ht => ?_⟩
  have h := M.v_lip_ereal j ht ha haa
  obtain ⟨hb, htop⟩ := h1.1 j a t ha ht
  obtain ⟨hb', htop'⟩ := h1.1 j a' t (le_trans ha haa) ht
  rw [← EReal.coe_toReal htop hb, ← EReal.coe_toReal htop' hb', ← EReal.coe_add] at h
  have := EReal.coe_le_coe_iff.mp h
  linarith

end Model

end MFG.Household
