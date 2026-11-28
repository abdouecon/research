import MFGExistence.Step5SubFinal

/-!
# Step 5 of the proof of Lemma 25: the supersolution inequality

The supersolution inequality holds at points of `𝒬` above the limit before `T`. The proof uses
(18) for the plans that consume a constant amount `c̄` on `[t₀, t₀ + h]`, which keep wealth
above the limit for small `h` because `x₀ > g(t₀)`, and takes the supremum over `c̄ ≥ 0`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- The plan that consumes the constant amount `c̄`. -/
def constPlan (cbar : ℝ) : ℝ → Path → ℝ := fun _ _ => cbar

lemma isPlan_const {cbar : ℝ} (h : 0 ≤ cbar) : IsPlan (constPlan cbar) :=
  ⟨measurable_const, fun _ _ => h, fun _ _ _ _ _ _ _ => rfl⟩

lemma hasDerivAt_super_bound (u D ρ lam w0 K K2 : ℝ) :
    HasDerivAt (fun h : ℝ => u * h - D * h ^ 2 + exp (-(ρ * h)) *
      (exp (-(lam * h)) * (w0 + h * K) + (1 - exp (-(lam * h))) * K2))
      (u + (-ρ * w0 + (-lam * w0 + K + lam * K2))) 0 := by
  have e1 := hasDerivAt_exp_neg_mul lam
  have e2 := hasDerivAt_exp_neg_mul ρ
  have hlin : HasDerivAt (fun h : ℝ => w0 + h * K) K 0 := by
    have := (hasDerivAt_mul_const K (x := (0:ℝ))).const_add w0
    simpa using this
  have hG : HasDerivAt (fun h : ℝ => exp (-(lam * h)) * (w0 + h * K) +
      (1 - exp (-(lam * h))) * K2) (-lam * w0 + K + lam * K2) 0 := by
    have hsub : HasDerivAt (fun h : ℝ => (1 - exp (-(lam * h))) * K2) (lam * K2) 0 := by
      have := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub e1).mul_const K2
      convert this using 1
      ring
    have := (e1.mul hlin).add hsub
    convert this using 1
    simp
  have hq : HasDerivAt (fun h : ℝ => u * h - D * h ^ 2) u 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul u).sub ((hasDerivAt_pow 2 (0:ℝ)).const_mul D)
    convert this using 1
    · funext y; simp
    · simp
  have := hq.add (e2.mul hG)
  convert this using 1
  simp

namespace Model

variable (M : Model)

attribute [local irreducible] Model.W Model.v

lemma Dc_const (t h cbar : ℝ) (ω : Path) :
    M.Dc t h (constPlan cbar) ω = cbar * ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) := by
  rw [Dc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun _ _ => ?_
  simp only [constPlan]; ring

lemma integral_E_le {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hts : t + σ ≤ M.T) :
    ∫ τ in (0:ℝ)..σ, exp (-M.R (t + τ)) ≤ exp (M.rhat * M.T) * σ := by
  have := intervalIntegral.integral_mono_on hσ (M.intervalIntegrable_E t 0 σ)
    intervalIntegrable_const (fun τ hτ =>
      (M.E_bounds (s := t + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  linarith

lemma integral_E_nonneg {t σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ ∫ τ in (0:ℝ)..σ, exp (-M.R (t + τ)) :=
  intervalIntegral.integral_nonneg hσ fun _ _ => (exp_pos _).le

lemma intervalIntegrable_const_plan (cbar : ℝ) (ω : Path) (a b : ℝ) :
    IntervalIntegrable (fun τ => constPlan cbar τ ω) volume a b := intervalIntegrable_const

/-- A constant plan keeps wealth above the limit for a while from a point above the limit,
along every path. -/
lemma const_wealth_ge {x0 t0 cbar h : ℝ} (j : Bool) (ht0 : t0 ∈ Icc 0 M.T)
    (hc : 0 ≤ cbar) (hth : t0 + h ≤ M.T)
    (hsmall : h * (cbar * exp (M.rhat * M.T) + M.setup.ν * M.rhat + 1) ≤
      x0 - exp (-M.R t0) * M.abar) (ω : Path) {σ : ℝ} (hσ : σ ∈ Icc 0 h) :
    M.abar ≤ wealth M.y (M.Dt t0) (exp (M.R t0) * x0) j (constPlan cbar) σ ω := by
  have hx0' : exp (-M.R t0) * (exp (M.R t0) * x0) = x0 := by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hσT : t0 + σ ∈ Icc 0 M.T := ⟨by linarith [ht0.1, hσ.1], by linarith [hσ.2]⟩
  have hX := M.Xh_eq (t := t0) (a := exp (M.R t0) * x0) (h := σ) (j := j) (c := constPlan cbar)
    (ω := ω) intervalIntegrable_const
  rw [hx0', M.Dc_const] at hX
  have hY : 0 ≤ M.Yinc t0 σ j ω := (M.integral_Ey_bounds j ω ht0.1 hσ.1 hσT.2).1
  have hE := M.integral_E_le ht0.1 hσ.1 hσT.2
  have hg := M.setup.g_lip (t := t0 + σ) (s := t0) hσT ht0
  rw [show t0 + σ - t0 = σ by ring, abs_of_nonneg hσ.1] at hg
  have hg' : M.setup.g (t0 + σ) ≤ M.setup.g t0 + M.setup.ν * M.rhat * σ := by
    have := (abs_le.mp hg).2; simp only [setup_rhat] at this; linarith
  rw [M.setup_g, M.setup_g] at hg'
  have hXge : exp (-M.R (t0 + σ)) * M.abar ≤ M.Xh t0 (exp (M.R t0) * x0) σ j (constPlan cbar) ω := by
    rw [hX]
    have h1 : cbar * ∫ τ in (0:ℝ)..σ, exp (-M.R (t0 + τ)) ≤ cbar * (exp (M.rhat * M.T) * σ) :=
      mul_le_mul_of_nonneg_left hE hc
    have h2 : σ * (cbar * exp (M.rhat * M.T) + M.setup.ν * M.rhat + 1) ≤
        h * (cbar * exp (M.rhat * M.T) + M.setup.ν * M.rhat + 1) :=
      mul_le_mul_of_nonneg_right hσ.2 (by
        have := M.nu_nonneg; have := M.rhat_nonneg; have := exp_pos (M.rhat * M.T); positivity)
    have e : σ * (cbar * exp (M.rhat * M.T) + M.setup.ν * M.rhat + 1) =
        cbar * (exp (M.rhat * M.T) * σ) + M.setup.ν * M.rhat * σ + σ := by ring
    linarith [hσ.1]
  unfold Xh at hXge
  have := mul_le_mul_of_nonneg_left hXge (exp_pos (M.R (t0 + σ))).le
  rwa [← mul_assoc, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, one_mul] at this

/-- A constant plan is feasible on `[0, h]` for small `h` from a point above the limit. -/
lemma feasibleOn_const {x0 t0 cbar h : ℝ} (j : Bool) (ht0 : t0 ∈ Icc 0 M.T)
    (hc : 0 ≤ cbar) (hth : t0 + h ≤ M.T)
    (hsmall : h * (cbar * exp (M.rhat * M.T) + M.setup.ν * M.rhat + 1) ≤
      x0 - exp (-M.R t0) * M.abar) :
    M.FeasibleOn t0 h (exp (M.R t0) * x0) j (constPlan cbar) :=
  ae_of_all _ fun ω => ⟨intervalIntegrable_const, fun _ hσ =>
    M.const_wealth_ge j ht0 hc hth hsmall ω hσ⟩

lemma integrable_run_const (j : Bool) (h cbar : ℝ) :
    Integrable (M.run (constPlan cbar)) (M.meas j h) := by
  have hf : Integrable (fun σ : ℝ => exp (-(M.ρ * σ))) (volume.restrict (Icc 0 h)) :=
    (by fun_prop : Continuous fun σ : ℝ => exp (-(M.ρ * σ))).integrableOn_Icc
  have := (hf.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : Path => (1:ℝ)) (M.P j))).mul_const
    (util M.γ cbar)
  refine this.congr (ae_of_all _ fun p => ?_)
  simp only [Primitives.run, constPlan, mul_one]

set_option maxHeartbeats 2000000 in
/-- The supersolution inequality for one consumption level: for every admissible `c̄`,
`u(c̄) - μ c̄ ≤ ρ w_j - ∂ₜφ - y_j μ - λ_j (w_{-j} - w_j)` at a point above the limit. -/
theorem super_conclude (h1 : M.Step1) (h3 : M.Step3) (h4 : M.Step4) {j : Bool}
    {φ : ℝ × ℝ → ℝ} {x0 t0 : ℝ} (hp0 : (x0, t0) ∈ M.setup.Qint) (ht0 : t0 < M.T)
    (hφ : DifferentiableAt ℝ φ (x0, t0))
    (hmin : IsLocalMinOn (fun q => M.W j q - φ q) M.setup.Q (x0, t0)) {cbar : ℝ}
    (hc0 : 0 ≤ cbar) (hc' : 1 ≤ M.γ → 0 < cbar) :
    util M.γ cbar - exp (-M.R t0) * Comparison.dx φ (x0, t0) * cbar ≤
      -Comparison.dt φ (x0, t0) + M.ρ * M.W j (x0, t0) -
        M.y j * (exp (-M.R t0) * Comparison.dx φ (x0, t0)) -
          M.lam j * (M.W (!j) (x0, t0) - M.W j (x0, t0)) := by
  -- notation
  obtain ⟨px, hpxdef⟩ : ∃ p, p = Comparison.dx φ (x0, t0) := ⟨_, rfl⟩
  obtain ⟨pt, hptdef⟩ : ∃ p, p = Comparison.dt φ (x0, t0) := ⟨_, rfl⟩
  obtain ⟨e0, he0def⟩ : ∃ e, e = exp (-M.R t0) := ⟨_, rfl⟩
  obtain ⟨w0, hw0def⟩ : ∃ w, w = M.W j (x0, t0) := ⟨_, rfl⟩
  obtain ⟨w1, hw1def⟩ : ∃ w, w = M.W (!j) (x0, t0) := ⟨_, rfl⟩
  rw [← hpxdef, ← hptdef, ← he0def, ← hw0def, ← hw1def]
  have he0 : 0 < e0 := by rw [he0def]; exact exp_pos _
  obtain ⟨μ, hμdef⟩ : ∃ m, m = e0 * px := ⟨_, rfl⟩
  rw [← hμdef]
  obtain ⟨u, hudef⟩ : ∃ v, v = util M.γ cbar := ⟨_, rfl⟩
  rw [← hudef]
  have hp0Q : (x0, t0) ∈ M.setup.Q := ⟨hp0.1, hp0.2.le⟩
  have ht0' : t0 ∈ Icc 0 M.T := hp0.1
  have hgap : 0 < x0 - exp (-M.R t0) * M.abar := by have := (M.mem_Qint.mp hp0).2; simp at this ⊢; linarith
  obtain ⟨a0, ha0def⟩ : ∃ a, a = exp (M.R t0) * x0 := ⟨_, rfl⟩
  have hx0 : exp (-M.R t0) * a0 = x0 := by
    rw [ha0def, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have ha0 : M.abar ≤ a0 := by rw [ha0def]; exact M.abar_le_of_mem_Q (p := (x0, t0)) hp0Q
  have hw0v : w0 = (M.v j a0 t0).toReal := by rw [hw0def, M.W_eq, ha0def]
  obtain ⟨hvb, hvt⟩ := h1.1 j a0 t0 ha0 ht0'
  obtain ⟨eT, heTdef⟩ : ∃ e, e = exp (M.rhat * M.T) := ⟨_, rfl⟩
  have heT : 1 ≤ eT := by rw [heTdef]; exact one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  have hlj := M.hlam j
  have hlj' := M.hlam (!j)
  have hρ0 := M.hρ
  have hr0 := M.rhat_nonneg
  have hyj := M.y_nonneg j
  have hy2 := M.y_nonneg true
  have hT0 : 0 < M.T - t0 := by linarith
  refine le_of_sub_nonneg (nonneg_of_forall_pos (a := (1 + M.lam j) / 2) (by positivity)
    fun ε hε => ?_)
  -- constants
  obtain ⟨Kc, hKc⟩ : ∃ K, K = |M.y j - cbar| * eT := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨Kj, hKj⟩ : ∃ K, K = (M.y true + cbar) * eT := ⟨_, rfl⟩
  have hKj0 : 0 ≤ Kj := by rw [hKj]; positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = ε / (4 * (Kc + 1)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have hθK : θ * (Kc + 1) = ε / 4 := by rw [hθdef]; field_simp
  obtain ⟨r, hr, hloc0⟩ := local_lower hφ hmin hθ
  have hloc : ∀ q ∈ M.setup.Q, |q.1 - x0| < r → |q.2 - t0| < r →
      w0 + px * (q.1 - x0) + pt * (q.2 - t0) - θ * (|q.1 - x0| + |q.2 - t0|) ≤ M.W j q := by
    intro q hq ha hb
    have := hloc0 q hq ha hb
    simp only at this
    rw [← hpxdef, ← hptdef, ← hw0def] at this
    exact this
  have hcont : ∀ i : Bool, ∃ r > 0, ∀ q ∈ M.setup.Q, |q.1 - x0| < r → |q.2 - t0| < r →
      M.W i (x0, t0) - ε / 2 ≤ M.W i q := by
    intro i
    have hc := (M.continuousOn_W h4 i) (x0, t0) hp0Q
    have hev : ∀ᶠ q in 𝓝[M.setup.Q] (x0, t0), M.W i (x0, t0) - ε / 2 < M.W i q :=
      hc.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨r, hr, hb⟩ := exists_box_of_nhdsWithin hev
    exact ⟨r, hr, fun q hq ha hb' => (hb q hq ha hb').le⟩
  obtain ⟨r1, hr1, hc1⟩ := hcont true
  obtain ⟨r2, hr2, hc2⟩ := hcont false
  obtain ⟨rc, hrcdef⟩ : ∃ r, r = min r1 r2 := ⟨_, rfl⟩
  have hrc : 0 < rc := by rw [hrcdef]; exact lt_min hr1 hr2
  have hcW : ∀ i : Bool, ∀ q ∈ M.setup.Q, |q.1 - x0| < rc → |q.2 - t0| < rc →
      M.W i (x0, t0) - ε / 2 ≤ M.W i q := by
    intro i q hq ha hb
    rw [hrcdef] at ha hb
    cases i
    · exact hc2 q hq (lt_of_lt_of_le ha (min_le_right _ _)) (lt_of_lt_of_le hb (min_le_right _ _))
    · exact hc1 q hq (lt_of_lt_of_le ha (min_le_left _ _)) (lt_of_lt_of_le hb (min_le_left _ _))
  obtain ⟨C0, hC0⟩ : ∃ C, C = 2 * |u| * (1 + M.ρ) + |w0| + |w1| + ε := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  obtain ⟨D, hDdef⟩ : ∃ D, D = |u| * M.ρ + M.lam j * M.lam (!j) * C0 := ⟨_, rfl⟩
  obtain ⟨Kd, hKd⟩ : ∃ K, K = |px * (M.y j - cbar)| * e0 + 1 := ⟨_, rfl⟩
  have hKd0 : 0 < Kd := by rw [hKd]; positivity
  have hexpc : ContinuousAt (fun h : ℝ => exp (M.rhat * h)) 0 := by fun_prop
  have hcf : (0:ℝ) < cbar * exp (M.rhat * M.T) + M.setup.ν * M.rhat + 1 := by
    have := M.nu_nonneg; positivity
  have hc4 : (0:ℝ) < Kc + 1 := by linarith
  have hc5 : (0:ℝ) < Kj + 1 := by linarith
  -- for small `h`, the bound `f(h) ≤ w₀`
  have hev : ∀ᶠ h in 𝓝[>] (0:ℝ), (fun h : ℝ => u * h - D * h ^ 2 + exp (-(M.ρ * h)) *
      (exp (-(M.lam j * h)) * (w0 + h * (μ * (M.y j - cbar) + pt - ε / 2)) +
        (1 - exp (-(M.lam j * h))) * (w1 - ε / 2))) h ≤ (fun _ => w0) h := by
    filter_upwards [eventually_pos_right, eventually_le_right one_pos, eventually_le_right hT0,
      eventually_le_right (c := (x0 - exp (-M.R t0) * M.abar) /
        (cbar * exp (M.rhat * M.T) + M.setup.ν * M.rhat + 1)) (div_pos hgap hcf),
      eventually_le_right (c := r / (2 * (Kc + 1))) (div_pos hr (by linarith)),
      eventually_le_right (c := rc / (2 * (Kj + 1))) (div_pos hrc (by linarith)),
      eventually_abs_sub_lt hexpc (c := ε / (4 * Kd)) (by positivity)]
      with h hpos h1le hTle hfle hrle hrcle hexple
    have hh : 0 ≤ h := hpos.le
    have hth : t0 + h ∈ Icc 0 M.T := ⟨by linarith [ht0'.1], by linarith⟩
    have hrle' := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * (Kc + 1))).mp hrle
    have hrcle' := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * (Kj + 1))).mp hrcle
    have hKch : Kc * h < r := by have := mul_nonneg hKc0 hh; linarith
    have hrh : h < r := by have := mul_nonneg hKc0 hh; linarith
    have hKjh : Kj * h < rc := by have := mul_nonneg hKj0 hh; linarith
    have hrch : h < rc := by have := mul_nonneg hKj0 hh; linarith
    -- the constant plan is feasible on `[0, h]`, and (18) holds for it
    have hfeas := M.feasibleOn_const (x0 := x0) (cbar := cbar) (h := h) j ht0' hc0 hth.2
      ((le_div_iff₀ hcf).mp hfle)
    rw [← ha0def] at hfeas
    have hplan := isPlan_const hc0
    have hposc : M.PosCons (M.meas j h) (constPlan cbar) :=
      fun hγ => ae_of_all _ fun p => hc' hγ
    have hint := M.integrable_run_const j h cbar
    obtain ⟨hcont, hdpp⟩ := h3.1 j a0 t0 h (constPlan cbar) ht0' hh hth.2 ha0 hplan hfeas hposc hint
    have hdpp' : M.dppRhs j a0 t0 h (constPlan cbar) ≤ w0 := by
      rw [hw0v]
      have := EReal.toReal_le_toReal hdpp (EReal.coe_ne_bot _) hvt
      simpa using this
    obtain ⟨hdeq, hFint⟩ := M.dppRhs_eq_integral (t := t0) (a := a0) hint hcont
    -- utility over `[0, h]`
    obtain ⟨hI0, hIlo, hIh⟩ := M.I_bounds hh
    have hU : ∀ ω : Path, u * h - |u| * (M.ρ * h ^ 2) ≤
        ∫ σ in Icc 0 h, M.run (constPlan cbar) (σ, ω) := by
      intro ω
      have e1 : ∫ σ in Icc 0 h, M.run (constPlan cbar) (σ, ω) =
          (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) * u := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Icc fun σ _ => ?_
        simp only [Primitives.run, constPlan, hudef]
      rw [e1]
      have b1 : u * ((∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h) ≥
          -(|u| * |(∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h|) := by
        rw [← abs_mul]; exact neg_abs_le _
      have b2 : |(∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h| ≤ M.ρ * h ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have b3 := mul_le_mul_of_nonneg_left b2 (abs_nonneg u)
      have e2 : u * ((∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h) =
          (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) * u - u * h := by ring
      linarith
    -- the value at `t₀ + h` along each path
    obtain ⟨ex, hexdef⟩ : ∃ e, e = exp (-(M.ρ * h)) := ⟨_, rfl⟩
    have hex0 : 0 < ex := by rw [hexdef]; exact exp_pos _
    have hex1 : ex ≤ 1 := by rw [hexdef]; exact exp_le_one_iff.mpr (by nlinarith)
    have hXQ : ∀ ω, (M.Xh t0 a0 h j (constPlan cbar) ω, t0 + h) ∈ M.setup.Q := by
      intro ω
      have hw := M.const_wealth_ge (x0 := x0) (cbar := cbar) (h := h) j ht0' hc0 hth.2
        ((le_div_iff₀ hcf).mp hfle) ω (σ := h) ⟨hh, le_rfl⟩
      rw [← ha0def] at hw
      exact M.Xh_mem_Q hth hw
    have hE := M.integral_E_bounds (t := t0) hh
    rw [← he0def] at hE
    have hEle : ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ)) ≤ eT * h := by
      have := M.integral_E_le ht0'.1 hh hth.2; rw [heTdef]; exact this
    have hE0 : 0 ≤ ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ)) := M.integral_E_nonneg hh
    have hdh : |exp (M.rhat * h) - 1| < ε / (4 * Kd) := by
      have := hexple; simp only [mul_zero, exp_zero] at this; exact this
    have hb : ∀ᵐ ω ∂(M.P j),
        (h < ω 0 → u * h - |u| * (M.ρ * h ^ 2) + ex * (w0 + h * (μ * (M.y j - cbar) + pt - ε / 2))
          ≤ M.pathF t0 a0 h j (constPlan cbar) ω) ∧
        (state j h ω = !j → u * h - |u| * (M.ρ * h ^ 2) + ex * (w1 - ε / 2) ≤
          M.pathF t0 a0 h j (constPlan cbar) ω) ∧
        (¬ h < ω 0 → state j h ω = j → u * h - |u| * (M.ρ * h ^ 2) + ex * (w0 - ε / 2) ≤
          M.pathF t0 a0 h j (constPlan cbar) ω) := by
      refine ae_of_all _ fun ω => ?_
      have hXeq := M.Xh_eq (t := t0) (a := a0) (h := h) (j := j) (c := constPlan cbar) (ω := ω)
        intervalIntegrable_const
      rw [hx0, M.Dc_const] at hXeq
      have hY := M.integral_Ey_bounds j ω ht0'.1 hh hth.2
      have hY0 : 0 ≤ M.Yinc t0 h j ω := hY.1
      have hYle : M.Yinc t0 h j ω ≤ M.y true * eT * h := by
        have := hY.2; rw [heTdef]; exact this
      have hpF : M.pathF t0 a0 h j (constPlan cbar) ω = (∫ σ in Icc 0 h, M.run (constPlan cbar) (σ, ω)) +
          ex * M.W (state j h ω) (M.Xh t0 a0 h j (constPlan cbar) ω, t0 + h) := by
        rw [pathF, M.contVal_eq_Xh, hexdef]
      have hUω := hU ω
      obtain ⟨Xv, hXvdef⟩ : ∃ X, X = M.Xh t0 a0 h j (constPlan cbar) ω := ⟨_, rfl⟩
      rw [← hXvdef] at hXeq hpF
      have hXQω := hXQ ω
      rw [← hXvdef] at hXQω
      -- paths that switch: continuity of `W` at `(x₀, t₀)`
      have hjump : ∀ i : Bool, M.W i (x0, t0) - ε / 2 ≤ M.W i (Xv, t0 + h) := by
        intro i
        refine hcW i _ hXQω ?_ ?_
        · show |Xv - x0| < rc
          have a1 : cbar * ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ)) ≤ cbar * (eT * h) :=
            mul_le_mul_of_nonneg_left hEle hc0
          have a2 : 0 ≤ cbar * ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ)) := mul_nonneg hc0 hE0
          have e1 : Kj * h = M.y true * eT * h + cbar * (eT * h) := by rw [hKj]; ring
          rw [hXeq, abs_lt]; constructor <;> linarith
        · show |t0 + h - t0| < rc
          rw [show t0 + h - t0 = h by ring, abs_of_nonneg hh]; exact hrch
      refine ⟨fun hω => ?_, fun hs => ?_, fun _ hs => ?_⟩
      · -- no switch: expand `φ`
        have hYeq : M.Yinc t0 h j ω = M.y j * ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ)) :=
          M.integral_Ey_of_lt j ω hh hω
        rw [hYeq] at hXeq
        have hs : state j h ω = j := state_of_lt hω
        rw [hs] at hpF
        have hXx : Xv - x0 = (M.y j - cbar) * ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ)) := by
          rw [hXeq]; ring
        have habsX : |Xv - x0| ≤ Kc * h := by
          rw [hXx, abs_mul, hKc]
          have := mul_le_mul_of_nonneg_left hEle (abs_nonneg (M.y j - cbar))
          rw [abs_of_nonneg hE0]; linarith
        have hWloc := hloc (Xv, t0 + h) hXQω (by show |Xv - x0| < r; linarith)
          (by show |t0 + h - t0| < r; rw [show t0 + h - t0 = h by ring, abs_of_nonneg hh]; exact hrh)
        have hWloc' : w0 + px * (Xv - x0) + pt * h - θ * (|Xv - x0| + h) ≤ M.W j (Xv, t0 + h) := by
          have e2 : (Xv, t0 + h).2 - t0 = h := by simp
          have e3 : (Xv, t0 + h).1 = Xv := rfl
          rw [e2, e3, abs_of_nonneg hh] at hWloc; exact hWloc
        -- `px (y_j - c̄) ∫ e^{-R}` is `μ (y_j - c̄) h` up to `o(h)`
        have hEdiff : |(∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ))) - e0 * h| ≤
            e0 * h * (exp (M.rhat * h) - 1) := by
          have hlo : 1 - exp (-(M.rhat * h)) ≤ exp (M.rhat * h) - 1 := by
            have a1 := add_one_le_exp (M.rhat * h)
            have a2 := add_one_le_exp (-(M.rhat * h))
            have a3 : exp (M.rhat * h) * exp (-(M.rhat * h)) = 1 := by
              rw [← exp_add]; simp
            nlinarith [exp_pos (M.rhat * h), exp_pos (-(M.rhat * h))]
          have he0h : 0 ≤ e0 * h := mul_nonneg he0.le hh
          rw [abs_le]; constructor
          · have := mul_le_mul_of_nonneg_left hlo he0h
            have e4 : e0 * h * exp (-(M.rhat * h)) = e0 * h - e0 * h * (1 - exp (-(M.rhat * h))) := by
              ring
            linarith [hE.1]
          · have e4 : e0 * h * exp (M.rhat * h) = e0 * h + e0 * h * (exp (M.rhat * h) - 1) := by ring
            linarith [hE.2]
        have hpxE : μ * (M.y j - cbar) * h - |px * (M.y j - cbar)| * (e0 * h * (exp (M.rhat * h) - 1))
            ≤ px * (Xv - x0) := by
          rw [hXx, hμdef]
          have a1 : -(|px * (M.y j - cbar)| * |(∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ))) - e0 * h|) ≤
              px * (M.y j - cbar) * ((∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ))) - e0 * h) := by
            rw [← abs_mul]; exact neg_abs_le _
          have a2 := mul_le_mul_of_nonneg_left hEdiff (abs_nonneg (px * (M.y j - cbar)))
          have e5 : px * ((M.y j - cbar) * ∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ))) =
              e0 * px * (M.y j - cbar) * h +
                px * (M.y j - cbar) * ((∫ τ in (0:ℝ)..h, exp (-M.R (t0 + τ))) - e0 * h) := by ring
          linarith
        have hsmallE : |px * (M.y j - cbar)| * (e0 * h * (exp (M.rhat * h) - 1)) ≤ ε / 4 * h := by
          have a1 : exp (M.rhat * h) - 1 ≤ ε / (4 * Kd) := le_trans (le_abs_self _) hdh.le
          have a2 : 0 ≤ exp (M.rhat * h) - 1 := by
            have := one_le_exp (mul_nonneg hr0 hh); linarith
          have a3 : |px * (M.y j - cbar)| * e0 ≤ Kd := by rw [hKd]; linarith
          have a4 : |px * (M.y j - cbar)| * e0 * (exp (M.rhat * h) - 1) ≤ Kd * (ε / (4 * Kd)) :=
            mul_le_mul a3 a1 a2 hKd0.le
          have e6 : Kd * (ε / (4 * Kd)) = ε / 4 := by field_simp
          have e7 : |px * (M.y j - cbar)| * (e0 * h * (exp (M.rhat * h) - 1)) =
              |px * (M.y j - cbar)| * e0 * (exp (M.rhat * h) - 1) * h := by ring
          rw [e7]
          have := mul_le_mul_of_nonneg_right (le_trans a4 e6.le) hh
          linarith
        have hθh : θ * (|Xv - x0| + h) ≤ ε / 4 * h := by
          have a1 : θ * (|Xv - x0| + h) ≤ θ * ((Kc + 1) * h) :=
            mul_le_mul_of_nonneg_left (by linarith) hθ.le
          have e8 : θ * ((Kc + 1) * h) = ε / 4 * h := by rw [← hθK]; ring
          linarith
        have hWlow : w0 + h * (μ * (M.y j - cbar) + pt - ε / 2) ≤ M.W j (Xv, t0 + h) := by
          have e9 : h * (μ * (M.y j - cbar) + pt - ε / 2) =
              μ * (M.y j - cbar) * h + pt * h - ε / 4 * h - ε / 4 * h := by ring
          linarith
        have := mul_le_mul_of_nonneg_left hWlow hex0.le
        rw [hpF]; linarith
      · rw [hs] at hpF
        have := mul_le_mul_of_nonneg_left (show w1 - ε / 2 ≤ M.W (!j) (Xv, t0 + h) by
          rw [hw1def]; exact hjump (!j)) hex0.le
        rw [hpF]; linarith
      · rw [hs] at hpF
        have := mul_le_mul_of_nonneg_left (show w0 - ε / 2 ≤ M.W j (Xv, t0 + h) by
          rw [hw0def]; exact hjump j) hex0.le
        rw [hpF]; linarith
    have hI := M.integral_ge_events j hFint hh hb
    rw [← hdeq] at hI
    -- bound the error term
    have hB : |u * h - |u| * (M.ρ * h ^ 2) + ex * (w1 - ε / 2)| +
        |u * h - |u| * (M.ρ * h ^ 2) + ex * (w0 - ε / 2)| ≤ C0 := by
      have a1 : |u * h - |u| * (M.ρ * h ^ 2)| ≤ |u| * (1 + M.ρ) := by
        have b1 : |u * h| ≤ |u| := by
          rw [abs_mul, abs_of_nonneg hh]; exact mul_le_of_le_one_right (abs_nonneg u) h1le
        have b2 : |u| * (M.ρ * h ^ 2) ≤ |u| * M.ρ := by
          have : h ^ 2 ≤ 1 := by nlinarith
          have := mul_le_mul_of_nonneg_left this hρ0.le
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg u)
        have b3 : 0 ≤ |u| * (M.ρ * h ^ 2) := by positivity
        calc |u * h - |u| * (M.ρ * h ^ 2)| ≤ |u * h| + |(|u| * (M.ρ * h ^ 2))| := abs_sub _ _
          _ ≤ |u| + |u| * M.ρ := by rw [abs_of_nonneg b3]; linarith
          _ = |u| * (1 + M.ρ) := by ring
      have a2 : ∀ w : ℝ, |ex * (w - ε / 2)| ≤ |w| + ε / 2 := by
        intro w
        rw [abs_mul, abs_of_pos hex0]
        have := abs_sub (w) (ε / 2)
        rw [abs_of_pos (by linarith : (0:ℝ) < ε / 2)] at this
        have := mul_le_of_le_one_left (abs_nonneg (w - ε / 2)) hex1
        linarith
      have a3 := abs_add_le (u * h - |u| * (M.ρ * h ^ 2)) (ex * (w1 - ε / 2))
      have a4 := abs_add_le (u * h - |u| * (M.ρ * h ^ 2)) (ex * (w0 - ε / 2))
      have a5 := a2 w1
      have a6 := a2 w0
      rw [hC0]; linarith
    have hB' : M.lam j * M.lam (!j) * h ^ 2 *
        (|u * h - |u| * (M.ρ * h ^ 2) + ex * (w1 - ε / 2)| +
          |u * h - |u| * (M.ρ * h ^ 2) + ex * (w0 - ε / 2)|) ≤ M.lam j * M.lam (!j) * h ^ 2 * C0 :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have e1 : u * h - D * h ^ 2 + ex * (exp (-(M.lam j * h)) * (w0 + h * (μ * (M.y j - cbar) + pt -
        ε / 2)) + (1 - exp (-(M.lam j * h))) * (w1 - ε / 2)) =
        exp (-(M.lam j * h)) * (u * h - |u| * (M.ρ * h ^ 2) + ex * (w0 + h * (μ * (M.y j - cbar) +
          pt - ε / 2))) + (1 - exp (-(M.lam j * h))) * (u * h - |u| * (M.ρ * h ^ 2) +
          ex * (w1 - ε / 2)) - M.lam j * M.lam (!j) * h ^ 2 * C0 := by
      rw [hDdef]; ring
    rw [← hexdef, e1]
    linarith
  have hd := le_of_hasDerivAt_of_eventually_le (hasDerivAt_const (0:ℝ) w0)
    (hasDerivAt_super_bound u D M.ρ (M.lam j) w0 (μ * (M.y j - cbar) + pt - ε / 2) (w1 - ε / 2))
    (by simp) hev
  have e2 : 0 ≤ (-pt + M.ρ * w0 - M.y j * μ - M.lam j * (w1 - w0)) - (u - μ * cbar) +
      ε * ((1 + M.lam j) / 2) := by nlinarith
  exact e2


/-- **Lemma 25, Step 5, supersolution.** Given Steps 1, 3 and 4, `W` is a supersolution of (17) at
every point of `𝒬` above the limit before `T`, and `H̃` is finite there. -/
theorem isSuper_of_steps (h1 : M.Step1) (h3 : M.Step3) (h4 : M.Step4) :
    M.setup.IsSuper M.W := by
  refine ⟨M.continuousOn_W h4, ?_⟩
  intro j φ p hφ hp hpT hmin
  obtain ⟨x0, t0⟩ := p
  have hpT' : t0 < M.T := hpT
  have hdiff : DifferentiableAt ℝ φ (x0, t0) := (hφ.differentiable one_ne_zero) _
  show Comparison.Htilde (utilE M.γ) (exp (-M.R t0) * Comparison.dx φ (x0, t0)) ≤
    (((-Comparison.dt φ (x0, t0) + M.ρ * M.W j (x0, t0) -
      M.y j * (exp (-M.R t0) * Comparison.dx φ (x0, t0)) -
      M.lam j * (M.W (!j) (x0, t0) - M.W j (x0, t0))) : ℝ) : EReal)
  exact Htilde_le_of fun c hc hc' =>
    EReal.coe_le_coe_iff.mpr (M.super_conclude h1 h3 h4 hp hpT' hdiff hmin hc hc')

/-- **Lemma 25, Step 5.** Given Steps 1 to 4, the value function at date zero prices is a
constrained viscosity solution of (17) in the sense of Definition 22. -/
theorem step5 (h1 : M.Step1) (h2 : M.Step2) (h3 : M.Step3) (h4 : M.Step4) :
    M.setup.IsSub M.W ∧ M.setup.IsSuper M.W :=
  ⟨M.isSub_of_steps h1 h2 h3 h4, M.isSuper_of_steps h1 h3 h4⟩

end Model

end MFG.Household
