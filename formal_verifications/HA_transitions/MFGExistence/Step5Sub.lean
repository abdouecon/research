import MFGExistence.Step5Paths

/-!
# Step 5 of the proof of Lemma 25: the subsolution inequality

The subsolution inequality holds at every point of `𝒬` before `T`, including points at the
limit. The proof uses (18) with the reverse inequality for nearly optimal plans, so it needs
neither the existence of an optimal plan (Lemma 19) nor a bound on its consumption (Lemma 20):
consumption that lowers wealth by more than a fixed `δ` on `[t₀, t₀ + h]` is handled through
the monotonicity of the value in wealth.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-- The dual bound for the utility of a plan along a path. -/
lemma U_le {t a h ν B : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path} (hc : IsPlan c)
    (hok : M.PathOK t a j c h ω) (hh : 0 ≤ h)
    (hB : ∀ c, 0 ≤ c → (1 ≤ M.γ → 0 < c) → util M.γ c - ν * c ≤ B) :
    ∫ σ in Icc 0 h, M.run c (σ, ω) ≤
      B * (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) + ν * ∫ σ in Icc 0 h, exp (-(M.ρ * σ)) * c σ ω := by
  have hcI : IntegrableOn (fun σ => c σ ω) (Icc 0 h) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp hok.int
  exact integral_util_le M.hρ.le (fun σ' => hc.nonneg σ' ω) hok.pos hcI hok.intRun hB

lemma I_bounds {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ ∫ σ in Icc 0 h, exp (-(M.ρ * σ)) ∧ h - M.ρ * h ^ 2 ≤ ∫ σ in Icc 0 h, exp (-(M.ρ * σ)) ∧
      ∫ σ in Icc 0 h, exp (-(M.ρ * σ)) ≤ h := by
  have h1 : 0 ≤ ∫ σ in Icc 0 h, exp (-(M.ρ * σ)) := by
    apply setIntegral_nonneg measurableSet_Icc
    intro σ _
    exact (exp_pos _).le
  have h2 := setIntegral_exp_bounds M.hρ.le hh
  exact ⟨h1, h2.1, h2.2⟩

/-- On paths where income switches on `[t₀, t₀ + h]`, the integrand of (18) is at most the value
at `(x₀, t₀)` in the final state, up to `ε`, for small `h`, uniformly in the plan. -/
theorem jump_bound (h1 : M.Step1) (h2 : M.Step2) (h4 : M.Step4) {x0 t0 : ℝ}
    (hp0 : (x0, t0) ∈ M.setup.Q) (ht0 : t0 < M.T) (j : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (c : ℝ → Path → ℝ) (ω : Path), IsPlan c →
      M.PathOK t0 (exp (M.R t0) * x0) j c h ω →
      M.pathF t0 (exp (M.R t0) * x0) h j c ω ≤ M.W (state j h ω) (x0, t0) + ε := by
  have hx0 : exp (-M.R t0) * (exp (M.R t0) * x0) = x0 := by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have ht0' := (M.mem_Q.mp hp0).1
  obtain ⟨eT, heTdef⟩ : ∃ e, e = exp (M.rhat * M.T) := ⟨_, rfl⟩
  have heT : 1 ≤ eT := by rw [heTdef]; exact one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  obtain ⟨K, hKdef⟩ : ∃ K, K = M.y true * eT := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; exact mul_nonneg (M.y_nonneg true) (by linarith)
  have hνS : 0 ≤ M.setup.ν := M.nu_nonneg
  have hx0ν : -M.setup.ν ≤ x0 := M.neg_nu_le_x hp0
  obtain ⟨Bud, hBud⟩ : ∃ B, B = x0 + K + M.setup.ν + 1 := ⟨_, rfl⟩
  have hBudpos : 0 < Bud := by rw [hBud]; linarith
  obtain ⟨ν₁, hν₁def⟩ : ∃ ν, ν = ε / (4 * eT * Bud) := ⟨_, rfl⟩
  have hν₁ : 0 < ν₁ := by rw [hν₁def]; positivity
  obtain ⟨H₁, hH₁def⟩ : ∃ H, H = max (hstar M.γ ν₁) 0 := ⟨_, rfl⟩
  have hH₁ : 0 ≤ H₁ := by rw [hH₁def]; exact le_max_right _ _
  have hcont : ∀ i : Bool, ∃ r > 0, ∀ q ∈ M.setup.Q, |q.1 - x0| < r → |q.2 - t0| < r →
      M.W i q ≤ M.W i (x0, t0) + ε / 4 := by
    intro i
    have hc := (M.continuousOn_W h4 i) (x0, t0) hp0
    have hev : ∀ᶠ q in 𝓝[M.setup.Q] (x0, t0), M.W i q < M.W i (x0, t0) + ε / 4 :=
      hc.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨r, hr, hb⟩ := exists_box_of_nhdsWithin hev
    exact ⟨r, hr, fun q hq ha hb' => (hb q hq ha hb').le⟩
  obtain ⟨r1, hr1, hc1⟩ := hcont true
  obtain ⟨r2, hr2, hc2⟩ := hcont false
  obtain ⟨r, hrdef⟩ : ∃ r, r = min r1 r2 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact lt_min hr1 hr2
  have hcW : ∀ i : Bool, ∀ q ∈ M.setup.Q, |q.1 - x0| < r → |q.2 - t0| < r →
      M.W i q ≤ M.W i (x0, t0) + ε / 4 := by
    intro i q hq ha hb
    rw [hrdef] at ha hb
    cases i
    · exact hc2 q hq (lt_of_lt_of_le ha (min_le_right _ _)) (lt_of_lt_of_le hb (min_le_right _ _))
    · exact hc1 q hq (lt_of_lt_of_le ha (min_le_left _ _)) (lt_of_lt_of_le hb (min_le_left _ _))
  obtain ⟨Cw, hCw⟩ : ∃ C, C = |M.W true (x0, t0)| + |M.W false (x0, t0)| + ε + 1 := ⟨_, rfl⟩
  have hCw0 : 0 < Cw := by rw [hCw]; positivity
  have hWi : ∀ i : Bool, |M.W i (x0, t0) + ε / 4| ≤ Cw := by
    intro i
    have := abs_add_le (M.W i (x0, t0)) (ε / 4)
    rw [abs_of_pos (by linarith : (0:ℝ) < ε / 4)] at this
    rw [hCw]
    cases i <;> linarith [abs_nonneg (M.W true (x0, t0)), abs_nonneg (M.W false (x0, t0))]
  have hT0 : 0 < M.T - t0 := by linarith
  filter_upwards [eventually_pos_right, eventually_le_right one_pos, eventually_le_right hT0,
    eventually_le_right (c := r / (2 * (K + 1))) (by positivity),
    eventually_le_right (c := ε / (4 * (H₁ + 1))) (by positivity),
    eventually_le_right (c := ε / (4 * (M.ρ * Cw + 1))) (by have := M.hρ; positivity)]
    with h hpos h1le hTle hrle hHle hρle
  intro c ω hc hok
  have hh : 0 ≤ h := hpos.le
  have hth : t0 + h ∈ Icc 0 M.T := ⟨by linarith [ht0'.1], by linarith⟩
  -- wealth, income and consumption along the path
  have hXeq := M.Xh_eq (t := t0) (a := exp (M.R t0) * x0) (j := j) hok.int
  rw [hx0] at hXeq
  have hY := M.integral_Ey_bounds j ω ht0'.1 hh (by linarith)
  have hYle : M.Yinc t0 h j ω ≤ K * h := by
    have := hY.2; rw [Yinc, hKdef, heTdef]; exact this
  have hY0 : 0 ≤ M.Yinc t0 h j ω := hY.1
  have hD0 : 0 ≤ M.Dc t0 h c ω := M.Dc_nonneg hh (fun σ => hc.nonneg σ ω)
  have hXQ := M.Xh_mem_Q hth hok.feas
  have hXν := M.neg_nu_le_x hXQ
  have hDle : M.Dc t0 h c ω ≤ Bud := by
    simp only at hXν
    have : K * h ≤ K := by nlinarith
    rw [hBud]; linarith
  -- utility on `[t₀, t₀ + h]`
  have hU := M.U_le (ν := ν₁) (B := hstar M.γ ν₁) hc hok hh
    (fun c hc0 hc' => util_sub_le_hstar M.hγ hν₁ hc0 hc')
  obtain ⟨hI0, -, hIh⟩ := M.I_bounds hh
  have hJ := M.J_le_kappa (t := t0) (ν := ν₁) (κ := ν₁ * eT) hh hν₁.le
    (fun σ => hc.nonneg σ ω) hok.int (fun σ hσ => by
      have hE := (M.E_bounds (s := t0 + σ) ⟨by linarith [ht0'.1, hσ.1], by linarith [hσ.2]⟩).1
      have : 1 ≤ eT * exp (-M.R (t0 + σ)) := by
        rw [heTdef, ← exp_add]
        exact one_le_exp (by linarith [show -(M.rhat * M.T) ≤ -M.R (t0 + σ) from
          (exp_le_exp.mp hE)])
      nlinarith)
  have hstarI : hstar M.γ ν₁ * (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) ≤ H₁ * h := by
    have : hstar M.γ ν₁ ≤ H₁ := by rw [hH₁def]; exact le_max_left _ _
    calc hstar M.γ ν₁ * (∫ σ in Icc 0 h, exp (-(M.ρ * σ)))
        ≤ H₁ * (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) := mul_le_mul_of_nonneg_right this hI0
      _ ≤ H₁ * h := mul_le_mul_of_nonneg_left hIh hH₁
  have hν₁B : ν₁ * eT * Bud = ε / 4 := by
    rw [hν₁def]; field_simp
  have hJ' : ν₁ * eT * M.Dc t0 h c ω ≤ ε / 4 := by
    rw [← hν₁B]; exact mul_le_mul_of_nonneg_left hDle (by positivity)
  have hHh : H₁ * h ≤ ε / 4 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 4 * (H₁ + 1))).mp hHle
    nlinarith
  -- the value at `t₀ + h`
  set i := state j h ω
  have hXle : M.Xh t0 (exp (M.R t0) * x0) h j c ω ≤ x0 + M.Yinc t0 h j ω := by linarith
  have hQ' : (x0 + M.Yinc t0 h j ω, t0 + h) ∈ M.setup.Q := by
    refine M.mem_Q.mpr ⟨hth, ?_⟩
    exact le_trans (M.mem_Q.mp hXQ).2 hXle
  have hW1 := M.W_mono h1 h2 i hXQ hXle
  have hrK : K * h < r := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (K + 1))).mp hrle
    nlinarith
  have hrh : h < r := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (K + 1))).mp hrle
    nlinarith
  have hb1 : |(x0 + M.Yinc t0 h j ω, t0 + h).1 - x0| < r := by
    have e : (x0 + M.Yinc t0 h j ω, t0 + h).1 - x0 = M.Yinc t0 h j ω := by simp
    rw [e, abs_of_nonneg hY0]; linarith
  have hb2 : |(x0 + M.Yinc t0 h j ω, t0 + h).2 - t0| < r := by
    have e : (x0 + M.Yinc t0 h j ω, t0 + h).2 - t0 = h := by simp
    rw [e, abs_of_nonneg hh]; exact hrh
  have hW2 := hcW i _ hQ' hb1 hb2
  have hV : M.contVal j (exp (M.R t0) * x0) t0 h c ω ≤ M.W i (x0, t0) + ε / 4 := by
    rw [M.contVal_eq_Xh]; linarith
  have hexp := exp_neg_mul_le M.ρ h (M.W i (x0, t0) + ε / 4) M.hρ.le hh
  have hρh : M.ρ * h * |M.W i (x0, t0) + ε / 4| ≤ ε / 4 := by
    have h1' := (le_div_iff₀ (by have := M.hρ; positivity : (0:ℝ) < 4 * (M.ρ * Cw + 1))).mp hρle
    have := hWi i
    have : M.ρ * h * |M.W i (x0, t0) + ε / 4| ≤ M.ρ * h * Cw :=
      mul_le_mul_of_nonneg_left this (mul_nonneg M.hρ.le hh)
    linarith
  have hV' : exp (-(M.ρ * h)) * M.contVal j (exp (M.R t0) * x0) t0 h c ω ≤
      exp (-(M.ρ * h)) * (M.W i (x0, t0) + ε / 4) :=
    mul_le_mul_of_nonneg_left hV (exp_pos _).le
  unfold pathF
  linarith

set_option maxHeartbeats 4000000 in
/-- Before the first jump, with a positive marginal value `μ = e^{-R(t₀)} ∂ₓφ`: the integrand of
(18) is at most `e^{-ρh} w_j + h (H̃(μ) + μ y_j + ∂ₜφ + ε)` for small `h`, uniformly in the plan.
Consumption that lowers wealth by more than `δ` is handled by the monotonicity of `W` in wealth. -/
theorem A0_bound_pos (h1 : M.Step1) (h2 : M.Step2) {j : Bool} {φ : ℝ × ℝ → ℝ} {x0 t0 : ℝ}
    (hp0 : (x0, t0) ∈ M.setup.Q) (ht0 : t0 < M.T) (hφ : DifferentiableAt ℝ φ (x0, t0))
    (hmax : IsLocalMaxOn (fun q => M.W j q - φ q) M.setup.Q (x0, t0))
    (hpx : 0 < Comparison.dx φ (x0, t0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (c : ℝ → Path → ℝ) (ω : Path), IsPlan c →
      M.PathOK t0 (exp (M.R t0) * x0) j c h ω → h < ω 0 →
      M.pathF t0 (exp (M.R t0) * x0) h j c ω ≤ exp (-(M.ρ * h)) * M.W j (x0, t0) +
        h * (hstar M.γ (exp (-M.R t0) * Comparison.dx φ (x0, t0)) +
          exp (-M.R t0) * Comparison.dx φ (x0, t0) * M.y j + Comparison.dt φ (x0, t0) + ε) := by
  -- notation
  obtain ⟨px, hpxdef⟩ : ∃ p, p = Comparison.dx φ (x0, t0) := ⟨_, rfl⟩
  obtain ⟨pt, hptdef⟩ : ∃ p, p = Comparison.dt φ (x0, t0) := ⟨_, rfl⟩
  obtain ⟨e0, he0def⟩ : ∃ e, e = exp (-M.R t0) := ⟨_, rfl⟩
  obtain ⟨w0, hw0def⟩ : ∃ w, w = M.W j (x0, t0) := ⟨_, rfl⟩
  rw [← hpxdef, ← hptdef, ← he0def, ← hw0def]
  rw [← hpxdef] at hpx
  have he0 : 0 < e0 := by rw [he0def]; exact exp_pos _
  obtain ⟨μ, hμdef⟩ : ∃ m, m = e0 * px := ⟨_, rfl⟩
  rw [← hμdef]
  have hμ : 0 < μ := by rw [hμdef]; exact mul_pos he0 hpx
  have ht0' := (M.mem_Q.mp hp0).1
  have hx0 : exp (-M.R t0) * (exp (M.R t0) * x0) = x0 := by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  obtain ⟨eT, heTdef⟩ : ∃ e, e = exp (M.rhat * M.T) := ⟨_, rfl⟩
  have heT : 1 ≤ eT := by rw [heTdef]; exact one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  have he0T : e0 ≤ eT := by rw [he0def, heTdef]; exact (M.E_bounds ht0').2
  obtain ⟨K, hKdef⟩ : ∃ K, K = M.y true * eT := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; exact mul_nonneg (M.y_nonneg true) (by linarith)
  have hνS : 0 ≤ M.setup.ν := M.nu_nonneg
  have hx0ν : -M.setup.ν ≤ x0 := M.neg_nu_le_x hp0
  obtain ⟨Bud, hBud⟩ : ∃ B, B = x0 + K + M.setup.ν + 1 := ⟨_, rfl⟩
  have hBudpos : 0 < Bud := by rw [hBud]; linarith
  have hyj : 0 ≤ M.y j := M.y_nonneg j
  have hμy : 0 ≤ μ * M.y j := mul_nonneg hμ.le hyj
  -- continuity of `H̃` at `μ`
  have hcμ : ContinuousAt (hstar M.γ) μ := continuousOn_hstar.continuousAt (Ioi_mem_nhds hμ)
  obtain ⟨η0, hη0, hη⟩ := Metric.continuousAt_iff.mp hcμ (ε / 8) (by positivity)
  -- the size of the error in the expansion of `φ`
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = min (px / 2) (min (η0 / (4 * eT)) (ε / (8 * (K + 1)))) := ⟨_, rfl⟩
  have hθ : 0 < θ := by
    rw [hθdef]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθpx : θ ≤ px / 2 := by rw [hθdef]; exact min_le_left _ _
  have hθη : θ ≤ η0 / (4 * eT) := by rw [hθdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hθε : θ ≤ ε / (8 * (K + 1)) := by
    rw [hθdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hθK : θ * (K + 1) ≤ ε / 8 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 8 * (K + 1))).mp hθε; linarith
  have hθ' : eT * θ ≤ η0 / 4 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 4 * eT)).mp hθη; linarith
  have he0θ : e0 * θ ≤ eT * θ := mul_le_mul_of_nonneg_right he0T hθ.le
  obtain ⟨r, hr, hloc0⟩ := local_upper hφ hmax hθ
  have hloc : ∀ q ∈ M.setup.Q, |q.1 - x0| < r → |q.2 - t0| < r →
      M.W j q ≤ w0 + px * (q.1 - x0) + pt * (q.2 - t0) + θ * (|q.1 - x0| + |q.2 - t0|) := by
    intro q hq ha hb
    have := hloc0 q hq ha hb
    simp only at this
    rw [← hpxdef, ← hptdef, ← hw0def] at this
    exact this
  obtain ⟨δ, hδdef⟩ : ∃ d, d = r / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδr : δ < r := by rw [hδdef]; linarith
  obtain ⟨ν', hν'def⟩ : ∃ ν, ν = px * δ / (8 * eT * Bud) := ⟨_, rfl⟩
  have hν' : 0 < ν' := by rw [hν'def]; positivity
  have hν'B : ν' * eT * Bud = px * δ / 8 := by rw [hν'def]; field_simp
  obtain ⟨H', hH'def⟩ : ∃ H, H = max (hstar M.γ ν') 0 := ⟨_, rfl⟩
  have hH' : 0 ≤ H' := by rw [hH'def]; exact le_max_right _ _
  have hH'le : hstar M.γ ν' ≤ H' := by rw [hH'def]; exact le_max_left _ _
  obtain ⟨Cz, hCz⟩ : ∃ C, C = px * K + |pt| + θ * (K + 1) := ⟨_, rfl⟩
  have hCz0 : 0 ≤ Cz := by rw [hCz]; positivity
  obtain ⟨HH, hHH⟩ : ∃ C, C = |hstar M.γ μ| + ε := ⟨_, rfl⟩
  have hHH0 : 0 ≤ HH := by rw [hHH]; positivity
  obtain ⟨Cf, hCf⟩ : ∃ C, C = |hstar M.γ μ + μ * M.y j + pt + ε| := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have hCfb : -Cf ≤ hstar M.γ μ + μ * M.y j + pt + ε := by rw [hCf]; exact neg_abs_le _
  have hT0 : 0 < M.T - t0 := by linarith
  have hexpc : ContinuousAt (fun h : ℝ => exp (M.rhat * h)) 0 := by fun_prop
  have hρ0 := M.hρ
  have hr0 := M.rhat_nonneg
  have hc5 : (0:ℝ) < 4 * (e0 * px * (M.ρ + M.rhat) + 1) := by positivity
  have hc6 : (0:ℝ) < 8 * (μ * M.y j + 1) := by linarith
  have hc7 : (0:ℝ) < 8 * (M.ρ * (HH + Cz) + 1) := by positivity
  have hc8 : (0:ℝ) < 2 * (M.ρ + 1) := by linarith
  have hc9 : (0:ℝ) < 8 * (H' + |pt| + θ + Cf + 1) := by positivity
  have hc4 : (0:ℝ) < 2 * (K + 1) := by linarith
  filter_upwards [eventually_pos_right, eventually_le_right one_pos, eventually_le_right hT0,
    eventually_le_right (c := r / (2 * (K + 1))) (div_pos hr hc4),
    eventually_le_right (c := η0 / (4 * (e0 * px * (M.ρ + M.rhat) + 1))) (div_pos hη0 hc5),
    eventually_abs_sub_lt hexpc (c := ε / (8 * (μ * M.y j + 1))) (div_pos hε hc6),
    eventually_le_right (c := ε / (8 * (M.ρ * (HH + Cz) + 1))) (div_pos hε hc7),
    eventually_le_right (c := 1 / (2 * (M.ρ + 1))) (div_pos one_pos hc8),
    eventually_le_right (c := px * δ / (8 * (H' + |pt| + θ + Cf + 1))) (div_pos (by positivity) hc9)]
    with h hpos h1le hTle hrle hηle hexple hρle hρ2 hcase2
  intro c ω hc hok hω
  have hh : 0 ≤ h := hpos.le
  have hth : t0 + h ∈ Icc 0 M.T := ⟨by linarith [ht0'.1], by linarith⟩
  have hrle' := (le_div_iff₀ hc4).mp hrle
  have hKh0 : 0 ≤ K * h := mul_nonneg hK hh
  have hrK : K * h < r := by linarith
  have hrh : h < r := by linarith
  have hρh0 : 0 ≤ M.ρ * h := mul_nonneg hρ0.le hh
  -- wealth, income and consumption along the path
  have hXeq := M.Xh_eq (t := t0) (a := exp (M.R t0) * x0) (j := j) hok.int
  rw [hx0] at hXeq
  have hYeq : M.Yinc t0 h j ω = M.y j * ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ)) :=
    M.integral_Ey_of_lt j ω hh hω
  have hÊ := M.integral_E_bounds (t := t0) hh
  rw [← he0def] at hÊ
  have hY := M.integral_Ey_bounds j ω ht0'.1 hh (by linarith)
  have hYle : M.Yinc t0 h j ω ≤ K * h := by
    have := hY.2; rw [Yinc, hKdef, heTdef]; exact this
  have hY0 : 0 ≤ M.Yinc t0 h j ω := hY.1
  have hD0 : 0 ≤ M.Dc t0 h c ω := M.Dc_nonneg hh (fun σ => hc.nonneg σ ω)
  have hXQ := M.Xh_mem_Q hth hok.feas
  have hXν := M.neg_nu_le_x hXQ
  have hDle : M.Dc t0 h c ω ≤ Bud := by
    simp only at hXν
    have : K * h ≤ K := mul_le_of_le_one_right hK h1le
    rw [hBud]; linarith
  have hV : M.contVal j (exp (M.R t0) * x0) t0 h c ω =
      M.W j (M.Xh t0 (exp (M.R t0) * x0) h j c ω, t0 + h) := by
    rw [M.contVal_eq_Xh, state_of_lt hω]
  obtain ⟨hI0, hIlo, hIh⟩ := M.I_bounds hh
  obtain ⟨ex, hexdef⟩ : ∃ e, e = exp (-(M.ρ * h)) := ⟨_, rfl⟩
  have hex1 : ex ≤ 1 := by rw [hexdef]; exact exp_le_one_iff.mpr (by linarith)
  have hex0 : 0 < ex := by rw [hexdef]; exact exp_pos _
  have hexh : 1 / 2 ≤ ex := by
    rw [hexdef]
    have := add_one_le_exp (-(M.ρ * h))
    have h' := (le_div_iff₀ hc8).mp hρ2
    linarith
  obtain ⟨Xv, hXvdef⟩ : ∃ X, X = M.Xh t0 (exp (M.R t0) * x0) h j c ω := ⟨_, rfl⟩
  rw [← hXvdef] at hXeq hXQ hV
  unfold pathF
  rw [hV, ← hexdef]
  by_cases hcase : M.Dc t0 h c ω ≤ M.Yinc t0 h j ω + δ
  · -- consumption lowers wealth by at most `δ`: expand `φ` at the new state
    have hpxθ : px / 2 ≤ px - θ := by linarith
    have hpxθ0 : 0 < px - θ := by linarith
    obtain ⟨E', hE'def⟩ : ∃ E, E = exp (-(M.ρ * h)) * exp (-(M.rhat * h)) := ⟨_, rfl⟩
    have hE'0 : 0 < E' := by rw [hE'def]; exact mul_pos (exp_pos _) (exp_pos _)
    have hE' : 1 - (M.ρ + M.rhat) * h ≤ E' := by
      rw [hE'def, ← exp_add]; have := add_one_le_exp (-(M.ρ * h) + -(M.rhat * h)); linarith
    have hE'1 : E' ≤ 1 := by
      rw [hE'def, ← exp_add]
      exact exp_le_one_iff.mpr (by have := mul_nonneg hr0 hh; linarith)
    obtain ⟨νh, hνhdef⟩ : ∃ ν, ν = E' * (px - θ) * e0 := ⟨_, rfl⟩
    have hνh : 0 < νh := by rw [hνhdef]; exact mul_pos (mul_pos hE'0 hpxθ0) he0
    have hclose : |νh - μ| < η0 := by
      have h' := (le_div_iff₀ hc5).mp hηle
      have hA : e0 * px * (1 - E') ≤ e0 * px * ((M.ρ + M.rhat) * h) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0.le hpx.le)
      have hB : e0 * θ * E' ≤ e0 * θ :=
        mul_le_of_le_one_right (mul_nonneg he0.le hθ.le) hE'1
      have hC : E' * (px - θ) ≤ px := by
        have := mul_le_of_le_one_left hpxθ0.le hE'1; linarith
      have hC' : E' * (px - θ) * e0 ≤ px * e0 := mul_le_mul_of_nonneg_right hC he0.le
      rw [hνhdef, hμdef, abs_lt]
      constructor <;> nlinarith
    have hstarν : |hstar M.γ νh - hstar M.γ μ| < ε / 8 := by
      have := hη (show dist νh μ < η0 by rw [Real.dist_eq]; exact hclose)
      rwa [Real.dist_eq] at this
    -- utility, by the dual bound at `νh`
    have hU := M.U_le (ν := νh) (B := hstar M.γ νh) hc hok hh
      (fun c hc0 hc' => util_sub_le_hstar M.hγ hνh hc0 hc')
    have hJ := M.J_le_kappa (t := t0) (ν := νh) (κ := ex * (px - θ)) hh hνh.le
      (fun σ => hc.nonneg σ ω) hok.int (fun σ hσ => by
        have hl := (M.E_local (t := t0) hσ.1).1
        rw [← he0def] at hl
        have hrσ : M.rhat * σ ≤ M.rhat * h := mul_le_mul_of_nonneg_left hσ.2 hr0
        have hexp' : exp (-(M.rhat * h)) ≤ exp (-(M.rhat * σ)) := exp_le_exp.mpr (by linarith)
        have hpos2 : 0 ≤ ex * (px - θ) := mul_nonneg hex0.le hpxθ0.le
        have e1 : νh = ex * (px - θ) * (e0 * exp (-(M.rhat * h))) := by
          rw [hνhdef, hE'def, hexdef]; ring
        rw [e1]
        calc ex * (px - θ) * (e0 * exp (-(M.rhat * h)))
            ≤ ex * (px - θ) * (e0 * exp (-(M.rhat * σ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp' he0.le) hpos2
          _ ≤ ex * (px - θ) * exp (-M.R (t0 + σ)) := mul_le_mul_of_nonneg_left hl hpos2)
    -- the value at `t₀ + h`, by the expansion of `φ`
    have hXx : Xv - x0 = M.Yinc t0 h j ω - M.Dc t0 h c ω := by rw [hXeq]; ring
    have habsX : |Xv - x0| ≤ M.Yinc t0 h j ω + M.Dc t0 h c ω := by
      rw [hXx, abs_le]; constructor <;> linarith
    have hboxX : |(Xv, t0 + h).1 - x0| < r := by
      show |Xv - x0| < r
      rw [hXx, abs_lt]; constructor <;> linarith
    have hboxT : |(Xv, t0 + h).2 - t0| < r := by
      show |t0 + h - t0| < r
      rw [show t0 + h - t0 = h by ring, abs_of_nonneg hh]; exact hrh
    have hWloc := hloc (Xv, t0 + h) hXQ hboxX hboxT
    have hWloc' : M.W j (Xv, t0 + h) ≤ w0 + px * (Xv - x0) + pt * h + θ * (|Xv - x0| + h) := by
      have e2 : (Xv, t0 + h).2 - t0 = h := by simp
      have e3 : (Xv, t0 + h).1 = Xv := rfl
      rw [e2, e3, abs_of_nonneg hh] at hWloc; exact hWloc
    -- combine
    obtain ⟨Z, hZdef⟩ : ∃ z, z = px * M.Yinc t0 h j ω + pt * h + θ * (M.Yinc t0 h j ω + h) :=
      ⟨_, rfl⟩
    have hW' : M.W j (Xv, t0 + h) ≤ w0 + Z - (px - θ) * M.Dc t0 h c ω := by
      have : θ * (|Xv - x0| + h) ≤ θ * (M.Yinc t0 h j ω + M.Dc t0 h c ω + h) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ.le
      rw [hZdef, hXx] at *; linarith
    have hZabs : |Z| ≤ h * Cz := by
      have a1 : px * M.Yinc t0 h j ω ≤ px * (K * h) := mul_le_mul_of_nonneg_left hYle hpx.le
      have a2 : θ * (M.Yinc t0 h j ω + h) ≤ θ * (K * h + h) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ.le
      have a3 : 0 ≤ px * M.Yinc t0 h j ω := mul_nonneg hpx.le hY0
      have a4 : 0 ≤ θ * (M.Yinc t0 h j ω + h) := mul_nonneg hθ.le (by linarith)
      have a5 : pt * h ≤ |pt| * h := mul_le_mul_of_nonneg_right (le_abs_self pt) hh
      have a6 : -|pt| * h ≤ pt * h := mul_le_mul_of_nonneg_right (neg_abs_le pt) hh
      rw [hZdef, hCz, abs_le]
      constructor <;> nlinarith
    have hexW : ex * M.W j (Xv, t0 + h) ≤ ex * w0 + Z + M.ρ * h * (h * Cz) -
        ex * (px - θ) * M.Dc t0 h c ω := by
      have h1' : ex * M.W j (Xv, t0 + h) ≤ ex * (w0 + Z - (px - θ) * M.Dc t0 h c ω) :=
        mul_le_mul_of_nonneg_left hW' hex0.le
      have h2' := exp_neg_mul_le M.ρ h Z hρ0.le hh
      rw [← hexdef] at h2'
      have h3' : M.ρ * h * |Z| ≤ M.ρ * h * (h * Cz) := mul_le_mul_of_nonneg_left hZabs hρh0
      have e4 : ex * (w0 + Z - (px - θ) * M.Dc t0 h c ω) =
          ex * w0 + ex * Z - ex * (px - θ) * M.Dc t0 h c ω := by ring
      linarith
    have hpxY : px * M.Yinc t0 h j ω ≤ μ * M.y j * h * exp (M.rhat * h) := by
      rw [hYeq, hμdef]
      have := mul_le_mul_of_nonneg_left hÊ.2 (mul_nonneg hpx.le hyj)
      have e5 : px * M.y j * (e0 * h * exp (M.rhat * h)) = e0 * px * M.y j * h * exp (M.rhat * h) := by ring
      have e6 : px * (M.y j * ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ))) =
          px * M.y j * ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ)) := by ring
      rw [e6]; linarith
    have hexpb : μ * M.y j * (exp (M.rhat * h) - 1) ≤ ε / 8 := by
      have h' : |exp (M.rhat * h) - 1| < ε / (8 * (μ * M.y j + 1)) := by
        have := hexple; simp only [mul_zero, exp_zero] at this; exact this
      have hd := (lt_div_iff₀ hc6).mp (lt_of_le_of_lt (le_abs_self _) h')
      have hd0 : 0 ≤ exp (M.rhat * h) - 1 := by
        have := one_le_exp (mul_nonneg hr0 hh); linarith
      have : μ * M.y j * (exp (M.rhat * h) - 1) ≤ (μ * M.y j + 1) * (exp (M.rhat * h) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hd0
      linarith
    have hρb : M.ρ * h * (HH + Cz) ≤ ε / 8 := by
      have := (le_div_iff₀ hc7).mp hρle
      have e7 : h * (8 * (M.ρ * (HH + Cz) + 1)) = 8 * (M.ρ * h * (HH + Cz)) + 8 * h := by ring
      linarith
    have hhs : hstar M.γ νh * (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) ≤
        (hstar M.γ μ + ε / 8) * h + HH * (M.ρ * h ^ 2) := by
      have habs : |hstar M.γ νh| ≤ HH := by
        rw [hHH]; have := abs_sub_abs_le_abs_sub (hstar M.γ νh) (hstar M.γ μ); linarith
      have b1 : hstar M.γ νh * ((∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h) ≤
          |hstar M.γ νh| * |(∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h| := by
        rw [← abs_mul]; exact le_abs_self _
      have b2 : |(∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h| ≤ M.ρ * h ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have b3 := mul_le_mul_of_nonneg_left b2 (abs_nonneg (hstar M.γ νh))
      have b4 : |hstar M.γ νh| * (M.ρ * h ^ 2) ≤ HH * (M.ρ * h ^ 2) :=
        mul_le_mul_of_nonneg_right habs (by positivity)
      have b5 : hstar M.γ νh * h ≤ (hstar M.γ μ + ε / 8) * h := by
        have := (abs_lt.mp hstarν).2
        exact mul_le_mul_of_nonneg_right (by linarith) hh
      have e8 : hstar M.γ νh * ((∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h) =
          hstar M.γ νh * (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - hstar M.γ νh * h := by ring
      linarith
    have hfin : HH * (M.ρ * h ^ 2) + M.ρ * h * (h * Cz) ≤ h * (ε / 8) := by
      have : HH * (M.ρ * h ^ 2) + M.ρ * h * (h * Cz) = h * (M.ρ * h * (HH + Cz)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hρb hh
    have hθh : θ * (M.Yinc t0 h j ω + h) ≤ ε / 8 * h := by
      have a7 : θ * (M.Yinc t0 h j ω + h) ≤ θ * ((K + 1) * h) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ.le
      have a8 : θ * (K + 1) * h ≤ ε / 8 * h := mul_le_mul_of_nonneg_right hθK hh
      have e9 : θ * ((K + 1) * h) = θ * (K + 1) * h := by ring
      linarith
    have hZle : Z ≤ μ * M.y j * h + ε / 8 * h + pt * h + ε / 8 * h := by
      have a9 : μ * M.y j * (exp (M.rhat * h) - 1) * h ≤ ε / 8 * h :=
        mul_le_mul_of_nonneg_right hexpb hh
      have e10 : μ * M.y j * h * exp (M.rhat * h) =
          μ * M.y j * h + μ * M.y j * (exp (M.rhat * h) - 1) * h := by ring
      rw [hZdef]; linarith
    have hκJ : νh * ∫ σ in Icc 0 h, exp (-(M.ρ * σ)) * c σ ω ≤
        ex * (px - θ) * M.Dc t0 h c ω := hJ
    have e11 : h * (hstar M.γ μ + μ * M.y j + pt + ε) =
        hstar M.γ μ * h + μ * M.y j * h + pt * h + ε * h := by ring
    have hεh : 0 ≤ ε * h := mul_nonneg hε.le hh
    linarith
  · -- consumption lowers wealth by more than `δ`: use monotonicity in wealth
    push Not at hcase
    have hXlt : Xv ≤ x0 - δ := by rw [hXeq]; linarith
    have hQδ : (x0 - δ, t0 + h) ∈ M.setup.Q :=
      M.mem_Q.mpr ⟨hth, le_trans (M.mem_Q.mp hXQ).2 hXlt⟩
    have hW1 := M.W_mono h1 h2 j hXQ hXlt
    have hb1 : |(x0 - δ, t0 + h).1 - x0| < r := by
      show |x0 - δ - x0| < r
      rw [show x0 - δ - x0 = -δ by ring, abs_neg, abs_of_pos hδ]; exact hδr
    have hb2 : |(x0 - δ, t0 + h).2 - t0| < r := by
      show |t0 + h - t0| < r
      rw [show t0 + h - t0 = h by ring, abs_of_nonneg hh]; exact hrh
    have hWloc := hloc (x0 - δ, t0 + h) hQδ hb1 hb2
    have hWloc' : M.W j (x0 - δ, t0 + h) ≤ w0 + px * -δ + pt * h + θ * (δ + h) := by
      have e1 : (x0 - δ, t0 + h).1 - x0 = -δ := by simp
      have e2 : (x0 - δ, t0 + h).2 - t0 = h := by simp
      rw [e1, e2, abs_neg, abs_of_pos hδ, abs_of_nonneg hh] at hWloc; exact hWloc
    -- utility, by the dual bound at `ν'`
    have hU := M.U_le (ν := ν') (B := hstar M.γ ν') hc hok hh
      (fun c hc0 hc' => util_sub_le_hstar M.hγ hν' hc0 hc')
    have hJ := M.J_le_kappa (t := t0) (ν := ν') (κ := ν' * eT) hh hν'.le
      (fun σ => hc.nonneg σ ω) hok.int (fun σ hσ => by
        have hE := (M.E_bounds (s := t0 + σ) ⟨by linarith [ht0'.1, hσ.1], by linarith [hσ.2]⟩).1
        have h1e : 1 ≤ eT * exp (-M.R (t0 + σ)) := by
          rw [heTdef, ← exp_add]
          exact one_le_exp (by linarith [show -(M.rhat * M.T) ≤ -M.R (t0 + σ) from
            (exp_le_exp.mp hE)])
        have := mul_le_mul_of_nonneg_left h1e hν'.le
        linarith)
    have hstarI : hstar M.γ ν' * (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) ≤ H' * h :=
      calc hstar M.γ ν' * (∫ σ in Icc 0 h, exp (-(M.ρ * σ)))
          ≤ H' * (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) := mul_le_mul_of_nonneg_right hH'le hI0
        _ ≤ H' * h := mul_le_mul_of_nonneg_left hIh hH'
    have hJ' : ν' * eT * M.Dc t0 h c ω ≤ px * δ / 8 := by
      rw [← hν'B]; exact mul_le_mul_of_nonneg_left hDle (by positivity)
    have hexW : ex * M.W j (Xv, t0 + h) ≤ ex * w0 - px * δ / 4 + (|pt| + θ) * h := by
      have h1' : ex * M.W j (Xv, t0 + h) ≤ ex * (w0 + px * -δ + pt * h + θ * (δ + h)) :=
        mul_le_mul_of_nonneg_left (le_trans hW1 hWloc') hex0.le
      have a1 : px / 2 * δ ≤ (px - θ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      have a2 : 1 / 2 * ((px - θ) * δ) ≤ ex * ((px - θ) * δ) :=
        mul_le_mul_of_nonneg_right hexh (by nlinarith)
      have a3 : ex * ((pt + θ) * h) ≤ (|pt| + θ) * h := by
        have b1 : (pt + θ) * h ≤ (|pt| + θ) * h :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self pt]) hh
        have b2 : 0 ≤ (|pt| + θ) * h := by positivity
        rcases le_total 0 ((pt + θ) * h) with hz | hz
        · have := mul_le_of_le_one_left hz hex1; linarith
        · have := mul_nonpos_of_nonneg_of_nonpos hex0.le hz; linarith
      have e1 : ex * (w0 + px * -δ + pt * h + θ * (δ + h)) =
          ex * w0 - ex * ((px - θ) * δ) + ex * ((pt + θ) * h) := by ring
      linarith
    have hfin := (le_div_iff₀ hc9).mp hcase2
    have a4 : h * -Cf ≤ h * (hstar M.γ μ + μ * M.y j + pt + ε) := mul_le_mul_of_nonneg_left hCfb hh
    have e2 : h * (8 * (H' + |pt| + θ + Cf + 1)) = 8 * (H' * h) + 8 * (|pt| * h) + 8 * (θ * h) +
        8 * (h * Cf) + 8 * h := by ring
    have e3 : (|pt| + θ) * h = |pt| * h + θ * h := by ring
    linarith

end Model

end MFG.Household
