import MFGExistence.Assumption2
import MFGExistence.Lemma25Main

/-!
# The HJB equation holds classically where the value function is continuously differentiable

Lemma 25 shows that, at date zero prices, the value function `W_j(x, t) = v_j(e^{R(t)} x, t)` is a
constrained viscosity solution of (17) in the sense of Definition 22. Where `v_j` is continuously
differentiable and the rate path is continuous, `W_j` is continuously differentiable, and a bump
function times `W_j` is a test function that touches `W_j` both from above and from below. The two
viscosity inequalities then give the equation at the point, which in current units is the HJB
equation (12):
`ρ v = ∂ₜ v + H(∂ₐ v) + (y_j + r a) ∂ₐ v + λ_j (v_{-j} - v_j)`, with `H(μ) = hstar γ μ` the
maximized Hamiltonian, `H(μ) = u(c*) - μ c*` for `c* = μ^{-1/γ}`.

* `hjb_classical`: the equation at a state `(a, s)` above the limit with `s ∈ (0, T)`, when `v_j`
  is continuously differentiable near `(a, s)` and the rate path is continuous near `s`.
* `hjb_classical_of_regular`: under Assumption 2, for every rate path continuous on `[0, T]`, the
  equation holds at every state of `(a̲, ∞) × (0, T)`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open MFG.Comparison (dx dt dx_eq dt_eq)

namespace Model

variable (M : Model)

/-- `R` has derivative `r(s)` at a date where the rate path is continuous. -/
lemma hasDerivAt_R {s : ℝ} (hr : ContinuousAt M.r s) : HasDerivAt M.R (M.r s) s :=
  intervalIntegral.integral_hasDerivAt_right (M.intervalIntegrable_r 0 s)
    M.hr_meas.stronglyMeasurable.stronglyMeasurableAtFilter hr

/-- `R` is continuously differentiable on an open set of dates where the rate path is
continuous. -/
lemma contDiffOn_R {V : Set ℝ} (hV : IsOpen V) (hr : ∀ s ∈ V, ContinuousAt M.r s) :
    ContDiffOn ℝ 1 M.R V := by
  have hd : ∀ s ∈ V, HasDerivAt M.R (M.r s) s := fun s hs => M.hasDerivAt_R (hr s hs)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hV]
  refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine contDiffOn_zero.mpr fun s hs => ?_
  have heq : M.r =ᶠ[𝓝 s] deriv M.R := by
    filter_upwards [hV.mem_nhds hs] with u hu
    exact (hd u hu).deriv.symm
  exact ((hr s hs).congr heq).continuousWithinAt

lemma setup_Ht (μ : ℝ) : M.setup.Ht μ = Comparison.Htilde (utilE M.γ) μ := rfl

lemma setup_R_apply (t : ℝ) : M.setup.R t = M.R t := rfl

lemma setup_lhs (V : Bool → ℝ × ℝ → ℝ) (j : Bool) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    M.setup.lhs V j φ p = -dt φ p + M.ρ * V j p - M.y j * (exp (-M.R p.2) * dx φ p) -
      M.lam j * (V (!j) p - V j p) := rfl

/-- With `γ > 1`, `H̃(0) = sup_{c ≥ 0} u(c) = 0`. -/
lemma Htilde_zero_eq_zero {γ : ℝ} (hγ : 1 < γ) :
    Comparison.Htilde (utilE γ) 0 = ((0 : ℝ) : EReal) := by
  apply le_antisymm
  · refine Htilde_le_of fun c hc hc' => EReal.coe_le_coe_iff.mpr ?_
    have hc0 := hc' hγ.le
    rw [util_ne_one (ne_of_gt hγ), zero_mul, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (rpow_pos_of_pos hc0 _).le (by linarith)
  · refine le_of_forall_lt fun e he => ?_
    induction e using EReal.rec with
    | bot => exact bot_lt_iff_ne_bot.mpr Htilde_ne_bot
    | coe b =>
      have hb : b < 0 := EReal.coe_lt_coe_iff.mp he
      have hq : 0 < 1 - γ ∨ 1 - γ < 0 := Or.inr (by linarith)
      have hk : 0 < -b * (γ - 1) / 2 := by nlinarith
      set x := (-b * (γ - 1) / 2) ^ (1 / (1 - γ)) with hx
      have hxpos : 0 < x := rpow_pos_of_pos hk _
      have hxp : x ^ (1 - γ) = -b * (γ - 1) / 2 := by
        rw [hx, ← rpow_mul hk.le, one_div, inv_mul_cancel₀ (by linarith : (1 - γ) ≠ 0), rpow_one]
      have hlt : b < util γ x - 0 * x := by
        rw [util_ne_one (ne_of_gt hγ), hxp, zero_mul, sub_zero, lt_div_iff_of_neg (by linarith)]
        nlinarith
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (Htilde_ge hxpos.le (fun _ => hxpos))
    | top => exact absurd he (not_lt.mpr le_top)

/-- With `γ > 1`, `hstar γ 0 = u(0) = 0` (with `0^x = 0` for `x ≠ 0`). -/
lemma hstar_zero {γ : ℝ} (hγ : 1 < γ) : hstar γ 0 = 0 := by
  have h1 : (0 : ℝ) ^ (-γ⁻¹) = 0 := zero_rpow (by
    have : 0 < γ⁻¹ := inv_pos.mpr (by linarith)
    linarith)
  unfold hstar
  rw [h1, util_ne_one (ne_of_gt hγ), zero_rpow (by linarith : (1 - γ) ≠ 0)]
  simp

/-- Where the maximized Hamiltonian is finite, it is `hstar`. -/
lemma Htilde_eq_hstar_of_ne_top {γ μ : ℝ} (hγ : 0 < γ)
    (h : Comparison.Htilde (utilE γ) μ ≠ ⊤) :
    Comparison.Htilde (utilE γ) μ = (hstar γ μ : EReal) := by
  rcases lt_trichotomy μ 0 with hneg | hzero | hpos
  · exact absurd (Htilde_eq_top hγ (Or.inl hneg)) h
  · subst hzero
    by_cases hγ1 : γ ≤ 1
    · exact absurd (Htilde_eq_top hγ (Or.inr ⟨rfl, hγ1⟩)) h
    · have hγ1' : 1 < γ := not_le.mp hγ1
      rw [Htilde_zero_eq_zero hγ1', hstar_zero hγ1']
  · exact Htilde_eq_hstar hγ hpos

/-- The change of units `(x, σ) ↦ (e^{R(σ)} x, σ)` from date zero prices to current units. -/
noncomputable def toCur (p : ℝ × ℝ) : ℝ × ℝ := (exp (M.R p.2) * p.1, p.2)

lemma W_eq_comp (j : Bool) :
    M.W j = (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal) ∘ M.toCur := rfl

lemma contDiffOn_toCur {V : Set ℝ} (hV : IsOpen V) (hr : ∀ s ∈ V, ContinuousAt M.r s) :
    ContDiffOn ℝ 1 M.toCur (univ ×ˢ V) := by
  have hR : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => M.R p.2) (univ ×ˢ V) :=
    (M.contDiffOn_R hV hr).comp contDiff_snd.contDiffOn (fun p hp => hp.2)
  exact ((Real.contDiff_exp.comp_contDiffOn hR).mul contDiff_fst.contDiffOn).prodMk
    contDiff_snd.contDiffOn

/-- **The HJB equation holds classically.** At a state `(a, s)` above the limit with
`s ∈ (0, T)`, if `v_j` is continuously differentiable on an open set containing `(a, s)` and the
rate path is continuous near `s`, then
`ρ v_j = ∂ₜ v_j + H(∂ₐ v_j) + (y_j + r(s) a) ∂ₐ v_j + λ_j (v_{-j} - v_j)` at `(a, s)`, with
`H = hstar γ`. -/
theorem hjb_classical {j : Bool} {a s : ℝ} (ha : M.abar < a) (hs : s ∈ Ioo 0 M.T)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hp : (a, s) ∈ U)
    (hC1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal) U)
    (hr : ∀ᶠ s' in 𝓝 s, ContinuousAt M.r s') :
    M.ρ * (M.v j a s).toReal = M.vtime j a s + hstar M.γ (M.vderiv j a s) +
      (M.y j + M.r s * a) * M.vderiv j a s +
        M.lam j * ((M.v (!j) a s).toReal - (M.v j a s).toReal) := by
  set v' : ℝ × ℝ → ℝ := fun p => (M.v j p.1 p.2).toReal with hv'
  -- an open set of dates around `s` where the rate path is continuous
  obtain ⟨V, hVr, hVo, hsV⟩ := eventually_nhds_iff.mp hr
  have hrs : ContinuousAt M.r s := hVr s hsV
  -- the point at date zero prices
  set x0 := exp (-M.R s) * a with hx0
  have hx0a : exp (M.R s) * x0 = a := by
    rw [hx0, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  set p0 : ℝ × ℝ := (x0, s) with hp0
  have hcur : M.toCur p0 = (a, s) := by
    simp only [toCur, hp0, hx0a]
  -- `W_j` is continuously differentiable on an open neighbourhood `O` of `p0`
  set O := (univ ×ˢ V) ∩ M.toCur ⁻¹' U with hO
  have hcurC := M.contDiffOn_toCur hVo hVr
  have hOopen : IsOpen O := hcurC.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hVo) hU
  have hp0O : p0 ∈ O := ⟨⟨mem_univ _, hsV⟩, by rw [mem_preimage, hcur]; exact hp⟩
  have hWO : ContDiffOn ℝ 1 (M.W j) O := by
    rw [M.W_eq_comp]
    exact hC1.comp (hcurC.mono inter_subset_left) (fun q hq => hq.2)
  -- a bump function at `p0` supported in `O`, and the test function `φ = χ W_j`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOopen p0 hp0O
  let f : ContDiffBump p0 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set φ : ℝ × ℝ → ℝ := fun q => f q * M.W j q with hφdef
  have hφ : ContDiff ℝ 1 φ := by
    refine contDiff_iff_contDiffAt.mpr fun q => ?_
    by_cases hq : q ∈ O
    · exact f.contDiffAt.mul (hWO.contDiffAt (hOopen.mem_nhds hq))
    · have hq' : q ∉ Metric.closedBall p0 (ε / 2) := fun h =>
        hq (hball (Metric.closedBall_subset_ball (by linarith) h))
      have hev : φ =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq'] with z hz
        have hz' : ε / 2 < dist z p0 := by
          simpa only [mem_compl_iff, Metric.mem_closedBall, not_le] using hz
        have : f z = 0 := f.zero_of_le_dist hz'.le
        simp only [hφdef, this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφW : φ =ᶠ[𝓝 p0] M.W j := by
    filter_upwards [f.eventuallyEq_one] with z hz
    simp only [hφdef, hz, Pi.one_apply, one_mul]
  -- `W_j - φ` vanishes near `p0`: a local maximum and a local minimum relative to `𝒬`
  have hval : M.W j p0 - φ p0 = 0 := by rw [hφW.eq_of_nhds]; ring
  have hg0 : ∀ᶠ z in 𝓝 p0, M.W j z - φ z = M.W j p0 - φ p0 := by
    filter_upwards [hφW] with z hz
    rw [hz, hval, sub_self]
  have hmax : IsLocalMaxOn (fun q => M.W j q - φ q) M.setup.Q p0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hg0.mono fun z hz => le_of_eq hz)
  have hmin : IsLocalMinOn (fun q => M.W j q - φ q) M.setup.Q p0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hg0.mono fun z hz => ge_of_eq hz)
  -- the two viscosity inequalities of Lemma 25
  obtain ⟨-, -, -, -, hsub, hsuper, -⟩ := M.lemma25
  have hsT : s ∈ Icc 0 M.T := ⟨hs.1.le, hs.2.le⟩
  have hp0Q : p0 ∈ M.setup.Q := M.mem_Q_of hsT (by rw [hx0a]; exact ha.le)
  have hp0Qi : p0 ∈ M.setup.Qint := by
    refine M.mem_Qint.mpr ⟨hsT, ?_⟩
    exact mul_lt_mul_of_pos_left ha (exp_pos _)
  have h1 := hsub.2 j φ p0 hφ hp0Q hs.2 hmax
  have h2 := hsuper.2 j φ p0 hφ hp0Qi hs.2 hmin
  -- derivatives of `v_j` at `(a, s)`
  have hvd : DifferentiableAt ℝ v' (a, s) :=
    (hC1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have hxa : HasDerivAt (fun x => v' (x, s)) (M.vderiv j a s) a := by
    have h := hvd.hasFDerivAt.comp_hasDerivAt (x := a)
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a s))
    have hd1 : DifferentiableAt ℝ (fun x => v' (x, s)) a := h.differentiableAt
    exact hd1.hasDerivAt
  have hta : HasDerivAt (fun σ => v' (a, σ)) (M.vtime j a s) s := by
    have h := hvd.hasFDerivAt.comp_hasDerivAt (x := s)
      ((hasDerivAt_const s a).prodMk (hasDerivAt_id' s))
    have hd1 : DifferentiableAt ℝ (fun σ => v' (a, σ)) s := h.differentiableAt
    exact hd1.hasDerivAt
  have hdxv : fderiv ℝ v' (a, s) (1, 0) = M.vderiv j a s := dx_eq hvd hxa
  have hdtv : fderiv ℝ v' (a, s) (0, 1) = M.vtime j a s := dt_eq hvd hta
  have hlin : ∀ u w : ℝ, fderiv ℝ v' (a, s) (u, w) =
      u * fderiv ℝ v' (a, s) (1, 0) + w * fderiv ℝ v' (a, s) (0, 1) := by
    intro u w
    have e : ((u, w) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- derivatives of `W_j` at `p0`
  have hWd : DifferentiableAt ℝ (M.W j) p0 :=
    (hWO.differentiableOn one_ne_zero).differentiableAt (hOopen.mem_nhds hp0O)
  have hWx : HasDerivAt (fun x => M.W j (x, p0.2)) (M.vderiv j a s * exp (M.R s)) p0.1 := by
    have hlin' : HasDerivAt (fun x => exp (M.R s) * x) (exp (M.R s)) x0 := by
      simpa using (hasDerivAt_id x0).const_mul (exp (M.R s))
    have hv2 : HasDerivAt (fun x => v' (x, s)) (M.vderiv j a s) (exp (M.R s) * x0) := by
      rw [hx0a]; exact hxa
    exact hv2.comp x0 hlin'
  have hγ : HasDerivAt (fun σ => ((exp (M.R σ) * x0, σ) : ℝ × ℝ))
      ((exp (M.R s) * M.r s * x0, 1)) s :=
    (((M.hasDerivAt_R hrs).exp).mul_const x0).prodMk (hasDerivAt_id' s)
  have hWt : HasDerivAt (fun σ => M.W j (x0, σ))
      (fderiv ℝ v' (a, s) (exp (M.R s) * M.r s * x0, 1)) s := by
    have hvF : HasFDerivAt v' (fderiv ℝ v' (a, s)) (exp (M.R s) * x0, s) := by
      rw [hx0a]; exact hvd.hasFDerivAt
    have h := hvF.comp_hasDerivAt
      (f := fun σ => ((exp (M.R σ) * x0, σ) : ℝ × ℝ)) (x := s) hγ
    have hfun : (fun σ => M.W j (x0, σ)) = v' ∘ fun σ => ((exp (M.R σ) * x0, σ) : ℝ × ℝ) := by
      funext σ
      simp only [Function.comp_apply, W_eq, hv']
    rw [hfun]; exact h
  have hdxW : dx (M.W j) p0 = M.vderiv j a s * exp (M.R s) := dx_eq hWd hWx
  have hdtW : dt (M.W j) p0 = M.vtime j a s + M.r s * a * M.vderiv j a s := by
    rw [dt_eq hWd hWt, hlin, hdxv, hdtv]
    have : exp (M.R s) * M.r s * x0 = M.r s * a := by rw [← hx0a]; ring
    rw [this]; ring
  have hfd : fderiv ℝ φ p0 = fderiv ℝ (M.W j) p0 := hφW.fderiv_eq
  have hdx : dx φ p0 = M.vderiv j a s * exp (M.R s) := by
    rw [← hdxW]; simp only [dx, hfd]
  have hdt : dt φ p0 = M.vtime j a s + M.r s * a * M.vderiv j a s := by
    rw [← hdtW]; simp only [dt, hfd]
  -- `H̃` is finite at the marginal value, so it is `hstar` there
  have hμ : exp (-M.R s) * dx φ p0 = M.vderiv j a s := by
    rw [hdx, mul_comm (M.vderiv j a s), ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero,
      one_mul]
  have hH : M.setup.Ht (exp (-M.setup.R p0.2) * dx φ p0) =
      (hstar M.γ (M.vderiv j a s) : EReal) := by
    have hne : M.setup.Ht (exp (-M.setup.R p0.2) * dx φ p0) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
    rw [setup_Ht, setup_R_apply, hμ] at hne ⊢
    exact Htilde_eq_hstar_of_ne_top M.hγ hne
  rw [hH] at h1 h2
  have heq : M.setup.lhs M.W j φ p0 = hstar M.γ (M.vderiv j a s) :=
    le_antisymm (EReal.coe_le_coe_iff.mp h1) (EReal.coe_le_coe_iff.mp h2)
  -- back to current units
  have hWj : M.W j p0 = (M.v j a s).toReal := by
    simp only [W_eq, hp0, hx0a]
  have hWnj : M.W (!j) p0 = (M.v (!j) a s).toReal := by
    simp only [W_eq, hp0, hx0a]
  rw [setup_lhs] at heq
  rw [hμ, hdt, hWj, hWnj] at heq
  linarith

/-- **The HJB equation under Assumption 2.** For a rate path continuous on `[0, T]` (and equal to
`r∞` after `T`), Assumption 2 makes `v_j` continuously differentiable on `(a̲, ∞) × (0, T)`, so the
HJB equation holds classically at every state there. -/
theorem hjb_classical_of_regular (A2 : Regular M.toPrimitives) (hM : M.ContPath) {j : Bool}
    {p : ℝ × ℝ} (hp : p ∈ M.Dom) :
    M.ρ * (M.v j p.1 p.2).toReal = M.vtime j p.1 p.2 + hstar M.γ (M.vderiv j p.1 p.2) +
      (M.y j + M.r p.2 * p.1) * M.vderiv j p.1 p.2 +
        M.lam j * ((M.v (!j) p.1 p.2).toReal - (M.v j p.1 p.2).toReal) := by
  have hs : p.2 ∈ Ioo 0 M.T := hp.2
  have hr : ∀ᶠ s' in 𝓝 p.2, ContinuousAt M.r s' := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
    exact hM.2.continuousAt (Icc_mem_nhds hs'.1 hs'.2)
  exact M.hjb_classical hp.1 hs M.isOpen_Dom (by simpa using hp) (A2.smooth M rfl hM j).1 hr

end Model

end MFG.Household
