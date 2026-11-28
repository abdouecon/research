import MFGExistence.Step5Sub

/-!
# Step 5 of the proof of Lemma 25: the subsolution inequality (assembly)
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

attribute [local irreducible] Model.W Model.v

set_option maxHeartbeats 2000000 in
/-- Before the first jump, with a zero marginal value (possible only for `γ > 1`, where `H̃(0)`
is finite): consumption only lowers wealth, so the value at `t₀ + h` is at most its value without
consumption. -/
theorem A0_bound_zero (h1 : M.Step1) (h2 : M.Step2) {j : Bool} {φ : ℝ × ℝ → ℝ} {x0 t0 : ℝ}
    (hp0 : (x0, t0) ∈ M.setup.Q) (ht0 : t0 < M.T) (hφ : DifferentiableAt ℝ φ (x0, t0))
    (hmax : IsLocalMaxOn (fun q => M.W j q - φ q) M.setup.Q (x0, t0))
    (hpx : Comparison.dx φ (x0, t0) = 0) {H0 : ℝ}
    (hH0 : ∀ c, 0 ≤ c → (1 ≤ M.γ → 0 < c) → util M.γ c - 0 * c ≤ H0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (c : ℝ → Path → ℝ) (ω : Path), IsPlan c →
      M.PathOK t0 (exp (M.R t0) * x0) j c h ω → h < ω 0 →
      M.pathF t0 (exp (M.R t0) * x0) h j c ω ≤ exp (-(M.ρ * h)) * M.W j (x0, t0) +
        h * (H0 + Comparison.dt φ (x0, t0) + ε) := by
  obtain ⟨pt, hptdef⟩ : ∃ p, p = Comparison.dt φ (x0, t0) := ⟨_, rfl⟩
  obtain ⟨w0, hw0def⟩ : ∃ w, w = M.W j (x0, t0) := ⟨_, rfl⟩
  rw [← hptdef, ← hw0def]
  have ht0' := (M.mem_Q.mp hp0).1
  have hx0 : exp (-M.R t0) * (exp (M.R t0) * x0) = x0 := by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  obtain ⟨eT, heTdef⟩ : ∃ e, e = exp (M.rhat * M.T) := ⟨_, rfl⟩
  have heT : 1 ≤ eT := by rw [heTdef]; exact one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  obtain ⟨K, hKdef⟩ : ∃ K, K = M.y true * eT := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; exact mul_nonneg (M.y_nonneg true) (by linarith)
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = ε / (4 * (K + 1)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have hθK : θ * (K + 1) = ε / 4 := by rw [hθdef]; field_simp
  obtain ⟨r, hr, hloc0⟩ := local_upper hφ hmax hθ
  have hloc : ∀ q ∈ M.setup.Q, |q.1 - x0| < r → |q.2 - t0| < r →
      M.W j q ≤ w0 + pt * (q.2 - t0) + θ * (|q.1 - x0| + |q.2 - t0|) := by
    intro q hq ha hb
    have := hloc0 q hq ha hb
    simp only at this
    rw [hpx, ← hptdef, ← hw0def, zero_mul, add_zero] at this
    exact this
  obtain ⟨Cz, hCz⟩ : ∃ C, C = |H0| + |pt| + θ * (K + 1) := ⟨_, rfl⟩
  have hCz0 : 0 ≤ Cz := by rw [hCz]; positivity
  have hT0 : 0 < M.T - t0 := by linarith
  have hρ0 := M.hρ
  have hc4 : (0:ℝ) < 2 * (K + 1) := by linarith
  have hc5 : (0:ℝ) < 4 * (M.ρ * Cz + 1) := by positivity
  filter_upwards [eventually_pos_right, eventually_le_right one_pos, eventually_le_right hT0,
    eventually_le_right (c := r / (2 * (K + 1))) (div_pos hr hc4),
    eventually_le_right (c := ε / (4 * (M.ρ * Cz + 1))) (div_pos hε hc5)]
    with h hpos h1le hTle hrle hρle
  intro c ω hc hok hω
  have hh : 0 ≤ h := hpos.le
  have hth : t0 + h ∈ Icc 0 M.T := ⟨by linarith [ht0'.1], by linarith⟩
  have hrle' := (le_div_iff₀ hc4).mp hrle
  have hKh0 : 0 ≤ K * h := mul_nonneg hK hh
  have hrK : K * h < r := by linarith
  have hrh : h < r := by linarith
  have hρh0 : 0 ≤ M.ρ * h := mul_nonneg hρ0.le hh
  have hXeq := M.Xh_eq (t := t0) (a := exp (M.R t0) * x0) (j := j) hok.int
  rw [hx0] at hXeq
  have hY := M.integral_Ey_bounds j ω ht0'.1 hh (by linarith)
  have hYle : M.Yinc t0 h j ω ≤ K * h := by
    have := hY.2; rw [Yinc, hKdef, heTdef]; exact this
  have hY0 : 0 ≤ M.Yinc t0 h j ω := hY.1
  have hD0 : 0 ≤ M.Dc t0 h c ω := M.Dc_nonneg hh (fun σ => hc.nonneg σ ω)
  have hXQ := M.Xh_mem_Q hth hok.feas
  have hV : M.contVal j (exp (M.R t0) * x0) t0 h c ω =
      M.W j (M.Xh t0 (exp (M.R t0) * x0) h j c ω, t0 + h) := by
    rw [M.contVal_eq_Xh, state_of_lt hω]
  obtain ⟨hI0, hIlo, hIh⟩ := M.I_bounds hh
  obtain ⟨ex, hexdef⟩ : ∃ e, e = exp (-(M.ρ * h)) := ⟨_, rfl⟩
  have hex0 : 0 < ex := by rw [hexdef]; exact exp_pos _
  obtain ⟨Xv, hXvdef⟩ : ∃ X, X = M.Xh t0 (exp (M.R t0) * x0) h j c ω := ⟨_, rfl⟩
  rw [← hXvdef] at hXeq hXQ hV
  unfold pathF
  rw [hV, ← hexdef]
  -- utility: `u(c) ≤ H̃(0)`
  have hU := M.U_le (ν := 0) (B := H0) hc hok hh hH0
  have hU' : (∫ σ in Icc 0 h, M.run c (σ, ω)) ≤ H0 * h + |H0| * (M.ρ * h ^ 2) := by
    have b1 : H0 * ((∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h) ≤
        |H0| * |(∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h| := by
      rw [← abs_mul]; exact le_abs_self _
    have b2 : |(∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h| ≤ M.ρ * h ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    have b3 := mul_le_mul_of_nonneg_left b2 (abs_nonneg H0)
    have e1 : H0 * ((∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - h) =
        H0 * (∫ σ in Icc 0 h, exp (-(M.ρ * σ))) - H0 * h := by ring
    rw [zero_mul, add_zero] at hU
    linarith
  -- the value at `t₀ + h`: monotone in wealth, then expand `φ` without consumption
  have hXle : Xv ≤ x0 + M.Yinc t0 h j ω := by rw [hXeq]; linarith
  have hQ' : (x0 + M.Yinc t0 h j ω, t0 + h) ∈ M.setup.Q :=
    M.mem_Q.mpr ⟨hth, le_trans (M.mem_Q.mp hXQ).2 hXle⟩
  have hW1 := M.W_mono h1 h2 j hXQ hXle
  have hb1 : |(x0 + M.Yinc t0 h j ω, t0 + h).1 - x0| < r := by
    show |x0 + M.Yinc t0 h j ω - x0| < r
    rw [show x0 + M.Yinc t0 h j ω - x0 = M.Yinc t0 h j ω by ring, abs_of_nonneg hY0]; linarith
  have hb2 : |(x0 + M.Yinc t0 h j ω, t0 + h).2 - t0| < r := by
    show |t0 + h - t0| < r
    rw [show t0 + h - t0 = h by ring, abs_of_nonneg hh]; exact hrh
  have hWloc := hloc _ hQ' hb1 hb2
  have hWloc' : M.W j (x0 + M.Yinc t0 h j ω, t0 + h) ≤
      w0 + pt * h + θ * (M.Yinc t0 h j ω + h) := by
    have e1 : (x0 + M.Yinc t0 h j ω, t0 + h).1 - x0 = M.Yinc t0 h j ω := by simp
    have e2 : (x0 + M.Yinc t0 h j ω, t0 + h).2 - t0 = h := by simp
    rw [e1, e2, abs_of_nonneg hY0, abs_of_nonneg hh] at hWloc; exact hWloc
  obtain ⟨Z, hZdef⟩ : ∃ z, z = pt * h + θ * (M.Yinc t0 h j ω + h) := ⟨_, rfl⟩
  have hZabs : |Z| ≤ h * (|pt| + θ * (K + 1)) := by
    have a1 : θ * (M.Yinc t0 h j ω + h) ≤ θ * (K * h + h) :=
      mul_le_mul_of_nonneg_left (by linarith) hθ.le
    have a2 : 0 ≤ θ * (M.Yinc t0 h j ω + h) := mul_nonneg hθ.le (by linarith)
    have a3 : pt * h ≤ |pt| * h := mul_le_mul_of_nonneg_right (le_abs_self pt) hh
    have a4 : -|pt| * h ≤ pt * h := mul_le_mul_of_nonneg_right (neg_abs_le pt) hh
    have e1 : h * (|pt| + θ * (K + 1)) = |pt| * h + θ * (K * h + h) := by ring
    rw [hZdef, abs_le, e1]
    constructor <;> linarith
  have hexW : ex * M.W j (Xv, t0 + h) ≤ ex * w0 + Z + M.ρ * h * (h * (|pt| + θ * (K + 1))) := by
    have h1' : ex * M.W j (Xv, t0 + h) ≤ ex * (w0 + Z) := by
      rw [hZdef]; exact mul_le_mul_of_nonneg_left (by linarith) hex0.le
    have h2' := exp_neg_mul_le M.ρ h Z hρ0.le hh
    rw [← hexdef] at h2'
    have h3' : M.ρ * h * |Z| ≤ M.ρ * h * (h * (|pt| + θ * (K + 1))) :=
      mul_le_mul_of_nonneg_left hZabs hρh0
    have e1 : ex * (w0 + Z) = ex * w0 + ex * Z := by ring
    linarith
  have hZle : Z ≤ pt * h + ε / 4 * h := by
    have a1 : θ * (M.Yinc t0 h j ω + h) ≤ θ * ((K + 1) * h) :=
      mul_le_mul_of_nonneg_left (by linarith) hθ.le
    have e1 : θ * ((K + 1) * h) = ε / 4 * h := by rw [← hθK]; ring
    rw [hZdef]; linarith
  have hfin : |H0| * (M.ρ * h ^ 2) + M.ρ * h * (h * (|pt| + θ * (K + 1))) ≤ ε / 4 * h := by
    have := (le_div_iff₀ hc5).mp hρle
    have e1 : |H0| * (M.ρ * h ^ 2) + M.ρ * h * (h * (|pt| + θ * (K + 1))) =
        h * (M.ρ * h * Cz) := by rw [hCz]; ring
    have e2 : h * (4 * (M.ρ * Cz + 1)) = 4 * (M.ρ * h * Cz) + 4 * h := by ring
    have : M.ρ * h * Cz ≤ ε / 4 := by linarith
    rw [e1]
    have := mul_le_mul_of_nonneg_left this hh
    linarith
  have e1 : h * (H0 + pt + ε) = H0 * h + pt * h + ε / 4 * h + ε / 4 * h + ε / 2 * h := by ring
  have hεh : 0 ≤ ε / 2 * h := by positivity
  linarith

end Model

lemma hasDerivAt_sub_bound (a b w0 K1 K2 C : ℝ) :
    HasDerivAt (fun h : ℝ => exp (-(a * h)) * (exp (-(b * h)) * w0 + h * K1) +
      (1 - exp (-(a * h))) * K2 + C * h ^ 2) (-a * w0 + (-b * w0 + K1) + a * K2) 0 := by
  have e1 := hasDerivAt_exp_neg_mul a
  have e2 := hasDerivAt_exp_neg_mul b
  have inner : HasDerivAt (fun h : ℝ => exp (-(b * h)) * w0 + h * K1) (-b * w0 + K1) 0 :=
    (e2.mul_const w0).add (hasDerivAt_mul_const K1)
  have hprod := e1.mul inner
  have hsub : HasDerivAt (fun h : ℝ => (1 - exp (-(a * h))) * K2) (a * K2) 0 := by
    have := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub e1).mul_const K2
    convert this using 1
    ring
  have hsq : HasDerivAt (fun h : ℝ => C * h ^ 2) 0 0 := by
    have := (hasDerivAt_pow 2 (0:ℝ)).const_mul C
    convert this using 1
    simp
  have := (hprod.add hsub).add hsq
  convert this using 1
  simp

lemma hasDerivAt_sq_sub (w0 : ℝ) : HasDerivAt (fun h : ℝ => w0 - h ^ 2) 0 0 := by
  have := (hasDerivAt_pow 2 (0:ℝ)).const_sub w0
  convert this using 1
  simp

lemma nonneg_of_forall_pos {X a : ℝ} (ha : 0 ≤ a) (h : ∀ ε > 0, 0 ≤ X + ε * a) : 0 ≤ X := by
  by_contra hX
  push Not at hX
  have hε : 0 < -X / (2 * (a + 1)) := div_pos (by linarith) (by linarith)
  have := h _ hε
  have e : -X / (2 * (a + 1)) * a ≤ -X / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith

namespace Model

variable (M : Model)

set_option maxHeartbeats 2000000 in
/-- The concluding step of the subsolution inequality: if, before the first jump, the integrand
of (18) is at most `e^{-ρh} w_j + h (K₁ + ε)` for small `h` and every `ε > 0`, then
`K₁ - (ρ + λ_j) w_j + λ_j w_{-j} ≥ 0` at `(x₀, t₀)`. The proof applies (18) to plans that are
`h²`-optimal and compares derivatives at `h = 0`. -/
theorem sub_conclude (h1 : M.Step1) (h2 : M.Step2) (h3 : M.Step3) (h4 : M.Step4) {j : Bool}
    {x0 t0 : ℝ} (hp0 : (x0, t0) ∈ M.setup.Q) (ht0 : t0 < M.T) {K1 : ℝ}
    (hA0 : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (c : ℝ → Path → ℝ) (ω : Path), IsPlan c →
      M.PathOK t0 (exp (M.R t0) * x0) j c h ω → h < ω 0 →
      M.pathF t0 (exp (M.R t0) * x0) h j c ω ≤ exp (-(M.ρ * h)) * M.W j (x0, t0) + h * (K1 + ε)) :
    0 ≤ K1 - (M.ρ + M.lam j) * M.W j (x0, t0) + M.lam j * M.W (!j) (x0, t0) := by
  obtain ⟨a0, ha0def⟩ : ∃ a, a = exp (M.R t0) * x0 := ⟨_, rfl⟩
  rw [← ha0def] at hA0
  obtain ⟨w0, hw0def⟩ : ∃ w, w = M.W j (x0, t0) := ⟨_, rfl⟩
  obtain ⟨w1, hw1def⟩ : ∃ w, w = M.W (!j) (x0, t0) := ⟨_, rfl⟩
  rw [← hw0def, ← hw1def]
  rw [← hw0def] at hA0
  have ht0' := (M.mem_Q.mp hp0).1
  have ha0 : M.abar ≤ a0 := by rw [ha0def]; exact M.abar_le_of_mem_Q (p := (x0, t0)) hp0
  have hw0v : w0 = (M.v j a0 t0).toReal := by rw [hw0def, M.W_eq, ha0def]
  obtain ⟨hvb, hvt⟩ := h1.1 j a0 t0 ha0 ht0'
  have hT0 : 0 < M.T - t0 := by linarith
  have hlj := M.hlam j
  have hlj' := M.hlam (!j)
  refine nonneg_of_forall_pos (a := 1 + M.lam j) (by linarith) fun ε hε => ?_
  have hjb := M.jump_bound h1 h2 h4 hp0 ht0 j hε
  rw [← ha0def] at hjb
  -- for small `h`, `w₀ - h² ≤ f(h)`
  obtain ⟨C, hCdef⟩ : ∃ C, C = M.lam j * M.lam (!j) * (|w1 + ε| + |w0 + ε|) := ⟨_, rfl⟩
  have hev : ∀ᶠ h in 𝓝[>] (0:ℝ), (fun h : ℝ => w0 - h ^ 2) h ≤
      (fun h : ℝ => exp (-(M.lam j * h)) * (exp (-(M.ρ * h)) * w0 + h * (K1 + ε)) +
        (1 - exp (-(M.lam j * h))) * (w1 + ε) + C * h ^ 2) h := by
    filter_upwards [hA0 ε hε, hjb, eventually_pos_right, eventually_le_right hT0]
      with h hA hJ hpos hTle
    have hh : 0 ≤ h := hpos.le
    have hth : t0 + h ≤ M.T := by linarith
    -- an `h²`-optimal plan
    have hlt : (((M.v j a0 t0).toReal - h ^ 2 : ℝ) : EReal) < M.v j a0 t0 := by
      have hp2 := pow_pos hpos 2
      calc (((M.v j a0 t0).toReal - h ^ 2 : ℝ) : EReal) < (((M.v j a0 t0).toReal : ℝ) : EReal) :=
            EReal.coe_lt_coe_iff.mpr (by linarith)
        _ = M.v j a0 t0 := EReal.coe_toReal hvt hvb
    rw [Model.v, lt_iSup_iff] at hlt
    obtain ⟨c, hc'⟩ := hlt
    rw [lt_iSup_iff] at hc'
    obtain ⟨⟨hplan, hfeas⟩, hobj⟩ := hc'
    have hobj_le : M.obj t0 a0 j c ≤ M.v j a0 t0 :=
      le_iSup₂ (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.Feasible t0 a0 j c) =>
        M.obj t0 a0 j c) c ⟨hplan, hfeas⟩
    have hobj_bot : M.obj t0 a0 j c ≠ ⊥ := ne_bot_of_gt hobj
    have hobj_top : M.obj t0 a0 j c ≠ ⊤ := ne_top_of_le_ne_top hvt hobj_le
    have hobj_real : (M.v j a0 t0).toReal - h ^ 2 < (M.obj t0 a0 j c).toReal := by
      rw [← EReal.coe_toReal hobj_top hobj_bot] at hobj
      exact EReal.coe_lt_coe_iff.mp hobj
    -- (18) with the reverse inequality
    obtain ⟨hcont, hdpp⟩ := h3.2 j a0 t0 h c ht0' hh hth hplan hfeas hobj_bot
    obtain ⟨hpos0, hint0, -⟩ := M.obj_ne_bot hobj_bot
    have hint := M.integrable_run_mono (h := h) (H := M.T - t0) hTle hint0
    have hposc := M.posCons_mono (h := h) (H := M.T - t0) hTle hpos0
    obtain ⟨hdeq, hFint⟩ := M.dppRhs_eq_integral (t := t0) (a := a0) hint hcont
    have hok := M.pathOK_ae hplan hfeas hposc hint hh hTle
    have hb : ∀ᵐ ω ∂(M.P j), (h < ω 0 → M.pathF t0 a0 h j c ω ≤
          exp (-(M.ρ * h)) * w0 + h * (K1 + ε)) ∧
        (state j h ω = !j → M.pathF t0 a0 h j c ω ≤ w1 + ε) ∧
        (¬ h < ω 0 → state j h ω = j → M.pathF t0 a0 h j c ω ≤ w0 + ε) := by
      filter_upwards [hok] with ω hω
      refine ⟨fun hlt => hA c ω hplan hω hlt, fun hs => ?_, fun _ hs => ?_⟩
      · have := hJ c ω hplan hω; rw [hs] at this; rw [hw1def]; exact this
      · have := hJ c ω hplan hω; rw [hs] at this; rw [hw0def]; exact this
    have hI := M.integral_le_events j hFint hh hb
    rw [← hdeq] at hI
    have e1 : M.lam j * M.lam (!j) * h ^ 2 * (|w1 + ε| + |w0 + ε|) = C * h ^ 2 := by
      rw [hCdef]; ring
    rw [e1] at hI
    linarith
  have hd := le_of_hasDerivAt_of_eventually_le
    (hasDerivAt_sub_bound (M.lam j) M.ρ w0 (K1 + ε) (w1 + ε) C) (hasDerivAt_sq_sub w0)
    (by simp) hev
  linarith

/-- **Lemma 25, Step 5, subsolution.** Given Steps 1 to 4, `W` is a subsolution of (17) at every
point of `𝒬` before `T`, including points at the limit. -/
theorem isSub_of_steps (h1 : M.Step1) (h2 : M.Step2) (h3 : M.Step3) (h4 : M.Step4) :
    M.setup.IsSub M.W := by
  refine ⟨M.continuousOn_W h4, ?_⟩
  intro j φ p hφ hp hpT hmax
  obtain ⟨x0, t0⟩ := p
  have hpT' : t0 < M.T := hpT
  have hdiff : DifferentiableAt ℝ φ (x0, t0) := (hφ.differentiable one_ne_zero) _
  show (((-Comparison.dt φ (x0, t0) + M.ρ * M.W j (x0, t0) -
      M.y j * (exp (-M.R t0) * Comparison.dx φ (x0, t0)) -
      M.lam j * (M.W (!j) (x0, t0) - M.W j (x0, t0))) : ℝ) : EReal) ≤
    Comparison.Htilde (utilE M.γ) (exp (-M.R t0) * Comparison.dx φ (x0, t0))
  obtain ⟨μ, hμdef⟩ : ∃ m, m = exp (-M.R t0) * Comparison.dx φ (x0, t0) := ⟨_, rfl⟩
  rw [← hμdef]
  rcases lt_trichotomy μ 0 with hμ | hμ | hμ
  · rw [Htilde_eq_top M.hγ (Or.inl hμ)]; exact le_top
  · by_cases hγ : M.γ ≤ 1
    · rw [Htilde_eq_top M.hγ (Or.inr ⟨hμ, hγ⟩)]; exact le_top
    · push Not at hγ
      have hne := Htilde_zero_ne_top hγ
      have hnb := Htilde_ne_bot (γ := M.γ) (μ := 0)
      obtain ⟨H0, hH0def⟩ : ∃ H, H = (Comparison.Htilde (utilE M.γ) 0).toReal := ⟨_, rfl⟩
      have hH0e : Comparison.Htilde (utilE M.γ) 0 = (H0 : EReal) := by
        rw [hH0def, EReal.coe_toReal hne hnb]
      rw [hμ, hH0e]
      apply EReal.coe_le_coe_iff.mpr
      have hpx : Comparison.dx φ (x0, t0) = 0 := by
        have h0 : exp (-M.R t0) * Comparison.dx φ (x0, t0) = 0 := by rw [← hμdef, hμ]
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (exp_pos _).ne'
        · exact h
      have hH0 : ∀ c, 0 ≤ c → (1 ≤ M.γ → 0 < c) → util M.γ c - 0 * c ≤ H0 := by
        intro c hc hc'
        have := Htilde_ge (γ := M.γ) (μ := 0) hc hc'
        rw [hH0e] at this
        exact EReal.coe_le_coe_iff.mp this
      have := M.sub_conclude h1 h2 h3 h4 hp hpT' (K1 := H0 + Comparison.dt φ (x0, t0))
        (fun ε hε => M.A0_bound_zero h1 h2 hp hpT' hdiff hmax hpx hH0 hε)
      linarith
  · rw [Htilde_eq_hstar M.hγ hμ]
    apply EReal.coe_le_coe_iff.mpr
    have hpx : 0 < Comparison.dx φ (x0, t0) := by
      have : 0 < exp (-M.R t0) * Comparison.dx φ (x0, t0) := by rw [← hμdef]; exact hμ
      exact pos_of_mul_pos_right this (exp_pos _).le
    have := M.sub_conclude h1 h2 h3 h4 hp hpT'
      (K1 := hstar M.γ μ + μ * M.y j + Comparison.dt φ (x0, t0))
      (fun ε hε => by
        have hb := M.A0_bound_pos h1 h2 hp hpT' hdiff hmax hpx hε
        rw [← hμdef] at hb
        exact hb)
    linarith

end Model

end MFG.Household
