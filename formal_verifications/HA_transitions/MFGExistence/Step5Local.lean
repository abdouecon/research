import MFGExistence.Step5Events

/-!
# Local expansions for Step 5

* `local_upper`, `local_lower`: a test function touching `W_j` from above (below) at `p₀`
  relative to `𝒬` gives a first order bound on `W_j` near `p₀`.
* Bounds on the deflator `e^{-R}` and on deflated wealth over `[t₀, t₀ + h]`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- First order expansion of a differentiable function of `(x, t)`. -/
lemma expansion {φ : ℝ × ℝ → ℝ} {p0 : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p0) {θ : ℝ}
    (hθ : 0 < θ) : ∃ r > 0, ∀ q : ℝ × ℝ, |q.1 - p0.1| < r → |q.2 - p0.2| < r →
      |φ q - φ p0 - (Comparison.dx φ p0 * (q.1 - p0.1) + Comparison.dt φ p0 * (q.2 - p0.2))| ≤
        θ * (|q.1 - p0.1| + |q.2 - p0.2|) := by
  have ho := hφ.hasFDerivAt.isLittleO
  have hev := ho.def hθ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr, fun q h1 h2 => ?_⟩
  have hd : dist q p0 < r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2
  have := hball hd
  have hlin : fderiv ℝ φ p0 (q - p0) =
      Comparison.dx φ p0 * (q.1 - p0.1) + Comparison.dt φ p0 * (q.2 - p0.2) := by
    have e : q - p0 = (q.1 - p0.1) • ((1:ℝ), (0:ℝ)) + (q.2 - p0.2) • ((0:ℝ), (1:ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [Comparison.dx, Comparison.dt]; ring
  rw [hlin] at this
  have hn : ‖q - p0‖ ≤ |q.1 - p0.1| + |q.2 - p0.2| := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (by linarith [abs_nonneg (q.2 - p0.2)]) (by linarith [abs_nonneg (q.1 - p0.1)])
  rw [Real.norm_eq_abs] at this
  calc _ ≤ θ * ‖q - p0‖ := this
    _ ≤ θ * (|q.1 - p0.1| + |q.2 - p0.2|) := mul_le_mul_of_nonneg_left hn hθ.le

/-- A neighborhood relative to `s` on which a property holds, in coordinates. -/
lemma exists_box_of_nhdsWithin {s : Set (ℝ × ℝ)} {p0 : ℝ × ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ᶠ q in 𝓝[s] p0, P q) :
    ∃ r > 0, ∀ q ∈ s, |q.1 - p0.1| < r → |q.2 - p0.2| < r → P q := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, hr, fun q hq h1 h2 => hball ?_ hq⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2

/-- A test function touching from above gives an upper first order bound. -/
lemma local_upper {U : ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p0 : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p0) (hmax : IsLocalMaxOn (fun q => U q - φ q) s p0) {θ : ℝ}
    (hθ : 0 < θ) : ∃ r > 0, ∀ q ∈ s, |q.1 - p0.1| < r → |q.2 - p0.2| < r →
      U q ≤ U p0 + Comparison.dx φ p0 * (q.1 - p0.1) + Comparison.dt φ p0 * (q.2 - p0.2) +
        θ * (|q.1 - p0.1| + |q.2 - p0.2|) := by
  obtain ⟨r1, hr1, h1⟩ := exists_box_of_nhdsWithin hmax
  obtain ⟨r2, hr2, h2⟩ := expansion hφ hθ
  refine ⟨min r1 r2, lt_min hr1 hr2, fun q hq ha hb => ?_⟩
  have e1 := h1 q hq (lt_of_lt_of_le ha (min_le_left _ _)) (lt_of_lt_of_le hb (min_le_left _ _))
  have e2 := h2 q (lt_of_lt_of_le ha (min_le_right _ _)) (lt_of_lt_of_le hb (min_le_right _ _))
  simp only at e1
  have := (abs_le.mp e2).2
  linarith

/-- A test function touching from below gives a lower first order bound. -/
lemma local_lower {U : ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p0 : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p0) (hmin : IsLocalMinOn (fun q => U q - φ q) s p0) {θ : ℝ}
    (hθ : 0 < θ) : ∃ r > 0, ∀ q ∈ s, |q.1 - p0.1| < r → |q.2 - p0.2| < r →
      U p0 + Comparison.dx φ p0 * (q.1 - p0.1) + Comparison.dt φ p0 * (q.2 - p0.2) -
        θ * (|q.1 - p0.1| + |q.2 - p0.2|) ≤ U q := by
  obtain ⟨r1, hr1, h1⟩ := exists_box_of_nhdsWithin hmin
  obtain ⟨r2, hr2, h2⟩ := expansion hφ hθ
  refine ⟨min r1 r2, lt_min hr1 hr2, fun q hq ha hb => ?_⟩
  have e1 := h1 q hq (lt_of_lt_of_le ha (min_le_left _ _)) (lt_of_lt_of_le hb (min_le_left _ _))
  have e2 := h2 q (lt_of_lt_of_le ha (min_le_right _ _)) (lt_of_lt_of_le hb (min_le_right _ _))
  simp only at e1
  have := (abs_le.mp e2).1
  linarith

lemma hasDerivAt_exp_neg_mul (a : ℝ) : HasDerivAt (fun h : ℝ => exp (-(a * h))) (-a) 0 := by
  have := ((hasDerivAt_id (0:ℝ)).const_mul a).neg.exp
  simpa using this

lemma setIntegral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) :
    ∫ σ in Icc 0 h, f σ = ∫ σ in (0:ℝ)..h, f σ := by
  rw [intervalIntegral.integral_of_le hh, integral_Icc_eq_integral_Ioc]

lemma eventually_le_right {c : ℝ} (hc : 0 < c) : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ c :=
  nhdsWithin_le_nhds (eventually_le_nhds hc)

lemma eventually_pos_right : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin

/-- A continuous function stays close to its value at `0` to the right of `0`. -/
lemma eventually_abs_sub_lt {f : ℝ → ℝ} (hf : ContinuousAt f 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), |f h - f 0| < c := by
  have := hf.eventually (Metric.ball_mem_nhds (f 0) hc)
  filter_upwards [nhdsWithin_le_nhds this] with h hh
  simpa [Real.dist_eq] using hh

namespace Model

variable (M : Model)

lemma setup_rhat : M.setup.rhat = M.rhat := rfl
lemma setup_T : M.setup.T = M.T := rfl
lemma setup_R : M.setup.R = M.R := rfl

/-- `e^{-r̂ T} ≤ e^{-R(s)} ≤ e^{r̂ T}` on `[0, T]`. -/
lemma E_bounds {s : ℝ} (hs : s ∈ Icc 0 M.T) :
    exp (-(M.rhat * M.T)) ≤ exp (-M.R s) ∧ exp (-M.R s) ≤ exp (M.rhat * M.T) :=
  ⟨M.setup.exp_negR_ge hs, M.setup.exp_negR_le hs⟩

/-- `e^{-R(t)} e^{-r̂ τ} ≤ e^{-R(t+τ)} ≤ e^{-R(t)} e^{r̂ τ}` for `τ ≥ 0`. -/
lemma E_local {t τ : ℝ} (hτ : 0 ≤ τ) :
    exp (-M.R t) * exp (-(M.rhat * τ)) ≤ exp (-M.R (t + τ)) ∧
      exp (-M.R (t + τ)) ≤ exp (-M.R t) * exp (M.rhat * τ) := by
  have hl := M.R_lip (t + τ) t
  rw [show t + τ - t = τ by ring, abs_of_nonneg hτ] at hl
  have h1 := neg_abs_le (M.R (t + τ) - M.R t)
  have h2 := le_abs_self (M.R (t + τ) - M.R t)
  constructor
  · rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  · rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

lemma continuous_E (t : ℝ) : Continuous fun τ => exp (-M.R (t + τ)) :=
  (M.continuous_R.comp (continuous_const.add continuous_id)).neg.rexp

lemma intervalIntegrable_E (t a b : ℝ) :
    IntervalIntegrable (fun τ => exp (-M.R (t + τ))) volume a b :=
  (M.continuous_E t).intervalIntegrable a b

/-- `∫₀ʰ e^{-R(t+τ)} dτ` lies between `e^{-R(t)} h e^{-r̂h}` and `e^{-R(t)} h e^{r̂h}`. -/
lemma integral_E_bounds {t h : ℝ} (hh : 0 ≤ h) :
    exp (-M.R t) * h * exp (-(M.rhat * h)) ≤ ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) ∧
      ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) ≤ exp (-M.R t) * h * exp (M.rhat * h) := by
  constructor
  · have := intervalIntegral.integral_mono_on hh intervalIntegrable_const
      (M.intervalIntegrable_E t 0 h) (fun τ hτ => by
        have h1 := (M.E_local (t := t) hτ.1).1
        have h2 : exp (-(M.rhat * h)) ≤ exp (-(M.rhat * τ)) :=
          exp_le_exp.mpr (by nlinarith [M.rhat_nonneg, hτ.2])
        calc exp (-M.R t) * exp (-(M.rhat * h)) ≤ exp (-M.R t) * exp (-(M.rhat * τ)) :=
              mul_le_mul_of_nonneg_left h2 (exp_pos _).le
          _ ≤ _ := h1)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    linarith
  · have := intervalIntegral.integral_mono_on hh (M.intervalIntegrable_E t 0 h)
      intervalIntegrable_const (fun τ hτ => by
        have h1 := (M.E_local (t := t) hτ.1).2
        have h2 : exp (M.rhat * τ) ≤ exp (M.rhat * h) :=
          exp_le_exp.mpr (by nlinarith [M.rhat_nonneg, hτ.2])
        calc exp (-M.R (t + τ)) ≤ exp (-M.R t) * exp (M.rhat * τ) := h1
          _ ≤ exp (-M.R t) * exp (M.rhat * h) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    linarith

lemma measurable_y_state (j : Bool) (ω : Path) : Measurable fun τ => M.y (state j τ ω) :=
  (measurable_from_top (f := M.y)).comp (measurable_state_time j ω)

lemma intervalIntegrable_Ey (t : ℝ) (j : Bool) (ω : Path) (a b : ℝ) :
    IntervalIntegrable (fun τ => exp (-M.R (t + τ)) * M.y (state j τ ω)) volume a b := by
  have hy : IntervalIntegrable (fun τ => M.y (state j τ ω)) volume a b := by
    refine (intervalIntegrable_const (c := M.y true)).mono_fun
      (M.measurable_y_state j ω).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (M.y_nonneg _), abs_of_nonneg (M.y_nonneg _)]
    exact M.y_le _
  exact hy.continuousOn_mul (M.continuous_E t).continuousOn

/-- Deflated wealth splits into the initial value, deflated income, and deflated consumption. -/
lemma deflated_wealth_split (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ) (ω : Path)
    (hc : IntervalIntegrable (fun τ => c τ ω) volume 0 h) :
    exp (-M.R (t + h)) * wealth M.y (M.Dt t) a j c h ω =
      exp (-M.R t) * a + (∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * c τ ω := by
  rw [M.deflated_wealth]
  have hEc : IntervalIntegrable (fun τ => exp (-M.R (t + τ)) * c τ ω) volume 0 h :=
    hc.continuousOn_mul (M.continuous_E t).continuousOn
  have e : ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * (M.y (state j τ ω) - c τ ω) =
      (∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * c τ ω := by
    rw [← intervalIntegral.integral_sub (M.intervalIntegrable_Ey t j ω 0 h) hEc]
    congr 1; ext τ; ring
  rw [e]; ring

/-- Deflated income over `[t, t+h]` is between `0` and `y₂ e^{r̂T} h`. -/
lemma integral_Ey_bounds {t h : ℝ} (j : Bool) (ω : Path) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hth : t + h ≤ M.T) :
    0 ≤ ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * M.y (state j τ ω) ∧
      ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * M.y (state j τ ω) ≤
        M.y true * exp (M.rhat * M.T) * h := by
  constructor
  · exact intervalIntegral.integral_nonneg hh fun τ _ =>
      mul_nonneg (exp_pos _).le (M.y_nonneg _)
  · have := intervalIntegral.integral_mono_on hh (M.intervalIntegrable_Ey t j ω 0 h)
      intervalIntegrable_const (fun τ hτ => by
        have hE := (M.E_bounds (s := t + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).2
        calc exp (-M.R (t + τ)) * M.y (state j τ ω) ≤ exp (M.rhat * M.T) * M.y true :=
              mul_le_mul hE (M.y_le _) (M.y_nonneg _) (exp_pos _).le
          _ = M.y true * exp (M.rhat * M.T) := by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    linarith

/-- Before the first jump, deflated income is `y_j ∫₀ʰ e^{-R(t+τ)} dτ`. -/
lemma integral_Ey_of_lt {t h : ℝ} (j : Bool) (ω : Path) (hh : 0 ≤ h) (hω : h < ω 0) :
    ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * M.y (state j τ ω) =
      M.y j * ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hh] at hτ
  rw [state_of_lt (lt_of_le_of_lt hτ.2 hω)]; ring

end Model

end MFG.Household
