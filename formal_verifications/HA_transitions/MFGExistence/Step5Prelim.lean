import MFGExistence.Chain
import MFGExistence.Hamiltonian

/-!
# Preliminaries for Step 5 of the proof of Lemma 25

* `le_of_hasDerivAt_of_eventually_le`: comparing derivatives at `0` of two functions that agree
  at `0` and are ordered to the right of `0`.
* Wealth at date zero prices along a path, and the value at `t + h` as `W` at that wealth.
* `W` is continuous on `𝒬` and nondecreasing in wealth, given Steps 1, 2 and 4.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- If `g ≤ f` to the right of `0` and `f 0 = g 0`, then `g'(0) ≤ f'(0)`. -/
lemma le_of_hasDerivAt_of_eventually_le {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (h0 : f 0 = g 0) (h : ∀ᶠ x in 𝓝[>] (0:ℝ), g x ≤ f x) :
    g' ≤ f' := by
  have hd : HasDerivAt (fun x => f x - g x) (f' - g') 0 := hf.sub hg
  have ht := hd.tendsto_slope_zero_right
  have hnn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ x⁻¹ • ((fun x => f x - g x) (0 + x) - (fun x => f x - g x) 0) := by
    filter_upwards [h, self_mem_nhdsWithin] with x hx hxpos
    simp only [zero_add, smul_eq_mul, h0, sub_self, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hxpos)) (by linarith)
  have := ge_of_tendsto ht hnn
  linarith

namespace Model

variable (M : Model)

lemma continuous_R : Continuous M.R := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (M.rhat + 1), div_pos hε (by linarith [M.rhat_nonneg]), fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  calc |M.R s - M.R t| ≤ M.rhat * |s - t| := M.R_lip s t
    _ ≤ M.rhat * (ε / (M.rhat + 1)) := mul_le_mul_of_nonneg_left hs.le M.rhat_nonneg
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith [M.rhat_nonneg])]
      nlinarith [M.rhat_nonneg]

lemma setup_g (t : ℝ) : M.setup.g t = exp (-M.R t) * M.abar := rfl

lemma mem_Q {p : ℝ × ℝ} : p ∈ M.setup.Q ↔ p.2 ∈ Icc 0 M.T ∧ exp (-M.R p.2) * M.abar ≤ p.1 :=
  Iff.rfl

lemma mem_Qint {p : ℝ × ℝ} :
    p ∈ M.setup.Qint ↔ p.2 ∈ Icc 0 M.T ∧ exp (-M.R p.2) * M.abar < p.1 := Iff.rfl

/-- On `𝒬`, wealth in current units is above the limit. -/
lemma abar_le_of_mem_Q {p : ℝ × ℝ} (hp : p ∈ M.setup.Q) : M.abar ≤ exp (M.R p.2) * p.1 := by
  have h := (M.mem_Q.mp hp).2
  have := mul_le_mul_of_nonneg_left h (exp_pos (M.R p.2)).le
  rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this

lemma mem_Q_of {x t : ℝ} (ht : t ∈ Icc 0 M.T) (h : M.abar ≤ exp (M.R t) * x) :
    (x, t) ∈ M.setup.Q := by
  refine M.mem_Q.mpr ⟨ht, ?_⟩
  have := mul_le_mul_of_nonneg_left h (exp_pos (-M.R t)).le
  rwa [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at this

lemma W_eq (j : Bool) (x t : ℝ) : M.W j (x, t) = (M.v j (exp (M.R t) * x) t).toReal := rfl

/-- The value at `t + h` along a path is `W` at deflated wealth. -/
lemma contVal_eq_W (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ) (ω : Path) :
    M.contVal j a t h c ω =
      M.W (state j h ω) (exp (-M.R (t + h)) * wealth M.y (M.Dt t) a j c h ω, t + h) := by
  rw [contVal, W_eq, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- Deflated wealth along a path: `e^{-R(t+h)} a(h) = e^{-R(t)} a + ∫₀ʰ e^{-R(t+τ)} (y - c)`. -/
lemma deflated_wealth (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ) (ω : Path) :
    exp (-M.R (t + h)) * wealth M.y (M.Dt t) a j c h ω =
      exp (-M.R t) * a + ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * (M.y (state j τ ω) - c τ ω) := by
  have e1 : exp (-M.R (t + h)) * exp (M.Dt t h) = exp (-M.R t) := by
    rw [← exp_add, Dt]; ring_nf
  have e2 : ∀ τ, exp (-M.R t) * (exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) =
      exp (-M.R (t + τ)) * (M.y (state j τ ω) - c τ ω) := by
    intro τ
    rw [← mul_assoc, ← exp_add, Dt]; ring_nf
  have e3 : exp (-M.R t) * ∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω) =
      ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * (M.y (state j τ ω) - c τ ω) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ => e2 τ
  calc exp (-M.R (t + h)) * wealth M.y (M.Dt t) a j c h ω
      = (exp (-M.R (t + h)) * exp (M.Dt t h)) *
          (a + ∫ τ in (0:ℝ)..h, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) := by
        rw [wealth, mul_assoc]
    _ = exp (-M.R t) * a + ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * (M.y (state j τ ω) - c τ ω) := by
        rw [e1, mul_add, e3]

/-- `W` is continuous on `𝒬`, given the continuity of the value function. -/
lemma continuousOn_W (h4 : M.Step4) (j : Bool) : ContinuousOn (M.W j) M.setup.Q := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ => (exp (M.R p.2) * p.1, p.2)) M.setup.Q :=
    (((M.continuous_R.comp continuous_snd).rexp.mul continuous_fst).prodMk continuous_snd).continuousOn
  have hc : ContinuousOn ((fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal) ∘
      (fun p : ℝ × ℝ => (exp (M.R p.2) * p.1, p.2))) M.setup.Q :=
    ContinuousOn.comp (h4 j) hmap (fun p hp => ⟨M.abar_le_of_mem_Q hp, (M.mem_Q.mp hp).1⟩)
  have e : M.W j = (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal) ∘
      (fun p : ℝ × ℝ => (exp (M.R p.2) * p.1, p.2)) := by
    funext p; simp only [Function.comp_apply]; rfl
  rw [e]; exact hc

/-- `W` is nondecreasing in wealth on `𝒬`, given Steps 1 and 2. -/
lemma W_mono (h1 : M.Step1) (h2 : M.Step2) (j : Bool) {x x' t : ℝ} (hp : (x, t) ∈ M.setup.Q)
    (hxx : x ≤ x') : M.W j (x, t) ≤ M.W j (x', t) := by
  have ht := (M.mem_Q.mp hp).1
  have ha := M.abar_le_of_mem_Q hp
  have ha' : exp (M.R t) * x ≤ exp (M.R t) * x' := mul_le_mul_of_nonneg_left hxx (exp_pos _).le
  rw [W_eq, W_eq]
  have hv := h2.1 j _ _ t ha ha' ht
  obtain ⟨hb, ht'⟩ := h1.1 j _ t ha ht
  obtain ⟨hb', ht''⟩ := h1.1 j _ t (le_trans ha ha') ht
  exact EReal.toReal_le_toReal hv hb ht''

end Model

/-! ## Elementary bounds -/

lemma exp_neg_mul_le (ρ h z : ℝ) (hρ : 0 ≤ ρ) (hh : 0 ≤ h) :
    exp (-(ρ * h)) * z ≤ z + ρ * h * |z| := by
  have h1 : exp (-(ρ * h)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h2 : 1 - ρ * h ≤ exp (-(ρ * h)) := by have := add_one_le_exp (-(ρ * h)); linarith
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; nlinarith [mul_nonneg hρ hh]
  · rw [abs_of_nonpos hz]; nlinarith

lemma exp_neg_mul_ge (ρ h z : ℝ) (hρ : 0 ≤ ρ) (hh : 0 ≤ h) :
    z - ρ * h * |z| ≤ exp (-(ρ * h)) * z := by
  have h1 : exp (-(ρ * h)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h2 : 1 - ρ * h ≤ exp (-(ρ * h)) := by have := add_one_le_exp (-(ρ * h)); linarith
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; nlinarith
  · rw [abs_of_nonpos hz]; nlinarith [mul_nonneg hρ hh]

lemma one_sub_exp_neg_le (x : ℝ) : 1 - exp (-x) ≤ x := by
  have := add_one_le_exp (-x); linarith

lemma one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - exp (-x) := by
  have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith

/-- `h - ρ h² ≤ ∫₀ʰ e^{-ρσ} dσ ≤ h`. -/
lemma setIntegral_exp_bounds {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 ≤ h) :
    h - ρ * h ^ 2 ≤ ∫ σ in Icc 0 h, exp (-(ρ * σ)) ∧ ∫ σ in Icc 0 h, exp (-(ρ * σ)) ≤ h := by
  have hint : IntegrableOn (fun σ : ℝ => exp (-(ρ * σ))) (Icc 0 h) :=
    (by fun_prop : Continuous fun σ : ℝ => exp (-(ρ * σ))).integrableOn_Icc
  have hvol : (volume (Icc (0:ℝ) h)).toReal = h := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  constructor
  · have hle : ∫ _ in Icc (0:ℝ) h, (1 - ρ * h) ≤ ∫ σ in Icc 0 h, exp (-(ρ * σ)) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Icc ?_
      intro σ hσ
      have := add_one_le_exp (-(ρ * σ))
      have : ρ * σ ≤ ρ * h := mul_le_mul_of_nonneg_left hσ.2 hρ
      linarith
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hle
    nlinarith
  · have hle : ∫ σ in Icc 0 h, exp (-(ρ * σ)) ≤ ∫ _ in Icc (0:ℝ) h, (1:ℝ) := by
      refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Icc ?_
      intro σ hσ
      exact exp_le_one_iff.mpr (by nlinarith [hσ.1])
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, mul_one] at hle
    exact hle

/-- The dual bound integrated over `[0, h]`: if `u(c) - ν c ≤ B` for every admissible `c`, then
`∫₀ʰ e^{-ρσ} u(c) ≤ B ∫₀ʰ e^{-ρσ} + ν ∫₀ʰ e^{-ρσ} c`. -/
lemma integral_util_le {γ ρ h ν B : ℝ} {c0 : ℝ → ℝ} (hρ : 0 ≤ ρ)
    (hc0 : ∀ σ, 0 ≤ c0 σ) (hpos : 1 ≤ γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 h)), 0 < c0 σ)
    (hint : IntegrableOn c0 (Icc 0 h))
    (hu : IntegrableOn (fun σ => exp (-(ρ * σ)) * util γ (c0 σ)) (Icc 0 h))
    (hB : ∀ c, 0 ≤ c → (1 ≤ γ → 0 < c) → util γ c - ν * c ≤ B) :
    ∫ σ in Icc 0 h, exp (-(ρ * σ)) * util γ (c0 σ) ≤
      B * (∫ σ in Icc 0 h, exp (-(ρ * σ))) + ν * ∫ σ in Icc 0 h, exp (-(ρ * σ)) * c0 σ := by
  have hE : IntegrableOn (fun σ : ℝ => exp (-(ρ * σ))) (Icc 0 h) :=
    (by fun_prop : Continuous fun σ : ℝ => exp (-(ρ * σ))).integrableOn_Icc
  have hEc : IntegrableOn (fun σ => exp (-(ρ * σ)) * c0 σ) (Icc 0 h) := by
    refine hint.bdd_mul (c := 1) ?_ ?_
    · exact (by fun_prop : Continuous fun σ : ℝ => exp (-(ρ * σ))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by nlinarith [hσ.1])
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hE.const_mul _) (hEc.const_mul _)]
  refine integral_mono_ae hu ((hE.const_mul _).add (hEc.const_mul _)) ?_
  have hpos' : ∀ᵐ σ ∂(volume.restrict (Icc 0 h)), 1 ≤ γ → 0 < c0 σ := by
    by_cases hγ : 1 ≤ γ
    · filter_upwards [hpos hγ] with σ hσ using fun _ => hσ
    · exact ae_of_all _ fun σ h => absurd h hγ
  filter_upwards [hpos'] with σ hσ
  have := hB (c0 σ) (hc0 σ) hσ
  have he := exp_pos (-(ρ * σ))
  nlinarith

end MFG.Household
