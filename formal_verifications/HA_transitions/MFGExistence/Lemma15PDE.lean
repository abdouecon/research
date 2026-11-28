import MFGExistence.Assumption2
import MFGExistence.Prop16

/-!
# Lemma 15: the equations for `μ`, `ζ` and `N`

The pointwise steps of the proof of Lemma 15, which differentiate the Hamilton–Jacobi–Bellman
equation in wealth and then in the rate path. The HJB equation enters in its classical form
(`HJBAt`), as a hypothesis on the states above the limit before `T`.

* `hasDerivAt_cfun`, `cderiv_eq`, `vderiv2_eq`, `vderiv2_nonpos`, `cderiv_nonneg`: the chain rule
  for the consumption function `c = μ^{-1/γ}`, `∂ₐ μ = u''(c) ∂ₐ c` with `u''(c) = -γ c^{-γ-1}`,
  and the propensity to consume is nonnegative because `v_j(·, t)` is concave.
* `hasDerivAt_hstar`: `H'(μ) = -c(μ)` for the maximized Hamiltonian `H(μ) = u(c(μ)) - μ c(μ)`.
* `mu_equation`: differentiating the HJB equation in `a` (with the mixed derivative, `MixedDeriv`),
  `(ρ - r) μ = ∂ₜ μ + s ∂ₐ μ + λ (μ_{-j} - μ_j)` (`MuEqAt`).
* `zeta_equation`: differentiating the equation for `μ` in the rate path (`RateDeriv`),
  `ξ ζ = ∂ₜ ζ + s ∂ₐ ζ + λ (ζ_{-j} - ζ_j) + h N`, that is `gen ζ = -h N`.
* `N_equation`, `gen_N_eq_drift`, `gen_N_nonpos`: differentiating the equation for `μ` in `a`
  again (`ThirdDeriv`), the drift of `N` with killing at the rate `ξ` is
  `-∂ₐ c · μ + (y - c) ∂ₐ μ = -∂ₐ c · (γ μ / c) (y + (1/γ - 1) c)`, which is nonpositive when
  `γ ≤ 1`; `hasDerivAt_Nfun_a`, `hasDerivAt_Nfun_t`: the partial derivatives of `N`.
* `Nfun_nonneg`: `N ≥ 0` when `γ ≤ 1` and consumption is concave in wealth (the step of Lemma A.6
  of Achdou et al. 2022 that the proof of Lemma 15 uses).

The `_of_regular` versions take the regularity bundle `Regular` and the facts `MixedDeriv`,
`ThirdDeriv` and `RateDeriv`, which `Assumption2Facts.lean` and `Lemma15.lean` derive from
Assumption 2.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-! ## The consumption function -/

lemma neg_one_div_eq (γ : ℝ) : -1 / γ = -γ⁻¹ := by rw [neg_div, one_div]

/-- **Chain rule for consumption.** `c = μ^{-1/γ}` has derivative `-(1/γ) μ^{-1/γ-1} ∂ₐ μ`. -/
theorem hasDerivAt_cfun {j : Bool} {a t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a)
    (hd : HasDerivAt (fun x => M.vderiv j x t) (M.vderiv2 j a t) a) :
    HasDerivAt (fun x => M.cfun j x t)
      (-1 / M.γ * M.vderiv j a t ^ (-1 / M.γ - 1) * M.vderiv2 j a t) a := by
  have h := hd.rpow_const (p := -1 / M.γ) (Or.inl (M.vderiv_pos h0t ht ha j).ne')
  unfold cfun
  convert h using 1
  ring

theorem cderiv_eq {j : Bool} {a t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a)
    (hd : HasDerivAt (fun x => M.vderiv j x t) (M.vderiv2 j a t) a) :
    M.cderiv j a t = -1 / M.γ * M.vderiv j a t ^ (-1 / M.γ - 1) * M.vderiv2 j a t :=
  (M.hasDerivAt_cfun h0t ht ha hd).deriv

/-- Consumption has derivative `∂ₐ c`. -/
theorem hasDerivAt_cfun' {j : Bool} {a t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a)
    (hd : HasDerivAt (fun x => M.vderiv j x t) (M.vderiv2 j a t) a) :
    HasDerivAt (fun x => M.cfun j x t) (M.cderiv j a t) a := by
  rw [M.cderiv_eq h0t ht ha hd]
  exact M.hasDerivAt_cfun h0t ht ha hd

/-- **`∂ₐ μ = u''(c) ∂ₐ c`**, with `u''(c) = -γ c^{-γ-1}`. -/
theorem vderiv2_eq {j : Bool} {a t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a)
    (hd : HasDerivAt (fun x => M.vderiv j x t) (M.vderiv2 j a t) a) :
    M.vderiv2 j a t = -M.γ * M.cfun j a t ^ (-M.γ - 1) * M.cderiv j a t := by
  rw [M.cderiv_eq h0t ht ha hd]
  have hμ := M.vderiv_pos h0t ht ha j
  have hγ0 : M.γ ≠ 0 := M.hγ.ne'
  have e1 : M.cfun j a t ^ (-M.γ - 1) = M.vderiv j a t ^ (1 + 1 / M.γ) := by
    unfold cfun
    rw [← rpow_mul hμ.le]
    congr 1
    field_simp
    ring
  have e2 : M.vderiv j a t ^ (1 + 1 / M.γ) * M.vderiv j a t ^ (-1 / M.γ - 1) = 1 := by
    rw [← rpow_add hμ]
    have : 1 + 1 / M.γ + (-1 / M.γ - 1) = 0 := by ring
    rw [this, rpow_zero]
  rw [e1]
  have e3 : -M.γ * M.vderiv j a t ^ (1 + 1 / M.γ) *
      (-1 / M.γ * M.vderiv j a t ^ (-1 / M.γ - 1) * M.vderiv2 j a t) =
      (M.γ / M.γ) * (M.vderiv j a t ^ (1 + 1 / M.γ) * M.vderiv j a t ^ (-1 / M.γ - 1)) *
        M.vderiv2 j a t := by ring
  rw [e3, e2, div_self hγ0, one_mul, one_mul]

/-- `∂ₐ μ ≤ 0`: `v_j(·, t)` is concave, so its derivative is nonincreasing. -/
theorem vderiv2_nonpos {j : Bool} {a t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a)
    (hd : HasDerivAt (fun x => M.vderiv j x t) (M.vderiv2 j a t) a) :
    M.vderiv2 j a t ≤ 0 := by
  have hconc : ConcaveOn ℝ (Ioi M.abar) (fun x => (M.v j x t).toReal) :=
    (M.v_concave j ⟨h0t, ht.le⟩).subset Ioi_subset_Ici_self (convex_Ioi _)
  have hanti : AntitoneOn (fun x => M.vderiv j x t) (Ioi M.abar) :=
    hconc.antitoneOn_deriv (fun x hx => (M.hasDerivAt_v h0t ht hx j).differentiableAt)
  exact hd.hasDerivWithinAt.nonpos_of_antitoneOn (isOpen_Ioi.preperfect a ha) hanti

/-- **The propensity to consume out of wealth is nonnegative.** -/
theorem cderiv_nonneg {j : Bool} {a t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a)
    (hd : HasDerivAt (fun x => M.vderiv j x t) (M.vderiv2 j a t) a) :
    0 ≤ M.cderiv j a t := by
  have hv2 := M.vderiv2_nonpos h0t ht ha hd
  rw [M.cderiv_eq h0t ht ha hd]
  have hμ := M.vderiv_pos h0t ht ha j
  have h1 : -1 / M.γ < 0 := div_neg_of_neg_of_pos (by norm_num) M.hγ
  have h2 : 0 < M.vderiv j a t ^ (-1 / M.γ - 1) := rpow_pos_of_pos hμ _
  exact mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_neg_of_pos h1 h2).le hv2

/-- **The derivative of the maximized Hamiltonian**: `H'(μ) = -μ^{-1/γ} = -c(μ)` for `μ > 0`. -/
theorem hasDerivAt_hstar {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    HasDerivAt (hstar γ) (-(μ ^ (-γ⁻¹))) μ := by
  have hc : HasDerivAt (fun x : ℝ => x ^ (-γ⁻¹)) (1 * (-γ⁻¹) * μ ^ (-γ⁻¹ - 1)) μ :=
    (hasDerivAt_id μ).rpow_const (Or.inl hμ.ne')
  have hcpos : 0 < μ ^ (-γ⁻¹) := rpow_pos_of_pos hμ _
  have hu0 : HasDerivAt (util γ) ((μ ^ (-γ⁻¹)) ^ (-γ)) (μ ^ (-γ⁻¹)) := hasDerivAt_util hcpos
  have hu1 := HasDerivAt.comp μ hu0 hc
  have hu : HasDerivAt (fun x : ℝ => util γ (x ^ (-γ⁻¹)))
      ((μ ^ (-γ⁻¹)) ^ (-γ) * (1 * (-γ⁻¹) * μ ^ (-γ⁻¹ - 1))) μ := hu1
  have hprod : HasDerivAt (fun x : ℝ => x * x ^ (-γ⁻¹))
      (1 * μ ^ (-γ⁻¹) + μ * (1 * (-γ⁻¹) * μ ^ (-γ⁻¹ - 1))) μ :=
    (hasDerivAt_id μ).mul hc
  have h := hu.sub hprod
  rw [cstar_rpow hγ hμ] at h
  have e : hstar γ = fun x : ℝ => util γ (x ^ (-γ⁻¹)) - x * x ^ (-γ⁻¹) := by
    funext x; rfl
  rw [e]
  convert h using 1
  ring

/-! ## The equation for `μ` -/

/-- **The HJB equation (12) at the state `(a, s)`**, in its classical form with the maximized
Hamiltonian `H(μ) = hstar γ μ`:
`ρ v = ∂ₜ v + H(∂ₐ v) + (y_j + r(s) a) ∂ₐ v + λ_j (v_{-j} - v_j)`. -/
def HJBAt (j : Bool) (a s : ℝ) : Prop :=
  M.ρ * (M.v j a s).toReal = M.vtime j a s + hstar M.γ (M.vderiv j a s) +
    (M.y j + M.r s * a) * M.vderiv j a s + M.lam j * ((M.v (!j) a s).toReal - (M.v j a s).toReal)

/-- **The equation for `μ = ∂ₐ v` at the state `(a, s)`**:
`(ρ - r(s)) μ = ∂ₜ μ + s_j ∂ₐ μ + λ_j (μ_{-j} - μ_j)`. -/
def MuEqAt (j : Bool) (a s : ℝ) : Prop :=
  (M.ρ - M.r s) * M.vderiv j a s = M.vmixed j a s + M.saving j a s * M.vderiv2 j a s +
    M.lam j * (M.vderiv (!j) a s - M.vderiv j a s)

/-- **The equation for `μ`**, by differentiating the HJB equation in `a` on the open set of
states above the limit before `T`. It uses that `∂ₜ v` is differentiable in `a` with derivative
`∂ₜ ∂ₐ v` (`MixedDeriv`) and that `v` is twice differentiable in `a`. -/
theorem mu_equation (hjb : ∀ i, ∀ q ∈ M.Dom, M.HJBAt i q.1 q.2)
    (hmix : ∀ i, ∀ q ∈ M.Dom, HasDerivAt (fun x => M.vtime i x q.2) (M.vmixed i q.1 q.2) q.1)
    (htwice : ∀ i, ∀ q ∈ M.Dom,
      HasDerivAt (fun x => M.vderiv i x q.2) (M.vderiv2 i q.1 q.2) q.1)
    {j : Bool} {p : ℝ × ℝ} (hp : p ∈ M.Dom) : M.MuEqAt j p.1 p.2 := by
  obtain ⟨a, s⟩ := p
  have ha : M.abar < a := hp.1
  have hs : s ∈ Ioo 0 M.T := hp.2
  have h0s : 0 ≤ s := hs.1.le
  have hsT : s < M.T := hs.2
  -- the HJB equation as `F = 0` near `a`
  set F : ℝ → ℝ := fun x => M.ρ * (M.v j x s).toReal - (M.vtime j x s +
    hstar M.γ (M.vderiv j x s) + (M.y j + M.r s * x) * M.vderiv j x s +
    M.lam j * ((M.v (!j) x s).toReal - (M.v j x s).toReal)) with hF
  have hF0 : F =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    have := hjb j (x, s) ⟨hx, hs⟩
    simp only [HJBAt] at this
    simp only [hF]
    linarith
  -- the derivative of `F` at `a`
  have hvj := M.hasDerivAt_v h0s hsT ha j
  have hvn := M.hasDerivAt_v h0s hsT ha (!j)
  have hmj := hmix j (a, s) hp
  have htj := htwice j (a, s) hp
  have hμ := M.vderiv_pos h0s hsT ha j
  have hH : HasDerivAt (fun x => hstar M.γ (M.vderiv j x s))
      (-(M.vderiv j a s ^ (-M.γ⁻¹)) * M.vderiv2 j a s) a :=
    (hasDerivAt_hstar M.hγ hμ).comp a htj
  have hl1 : HasDerivAt (fun x => M.y j + M.r s * x) (M.r s) a := by
    simpa using ((hasDerivAt_id a).const_mul (M.r s)).const_add (M.y j)
  have hlin : HasDerivAt (fun x => (M.y j + M.r s * x) * M.vderiv j x s)
      (M.r s * M.vderiv j a s + (M.y j + M.r s * a) * M.vderiv2 j a s) a := hl1.mul htj
  have hlam : HasDerivAt (fun x => M.lam j * ((M.v (!j) x s).toReal - (M.v j x s).toReal))
      (M.lam j * (M.vderiv (!j) a s - M.vderiv j a s)) a := (hvn.sub hvj).const_mul (M.lam j)
  have hFd : HasDerivAt F (M.ρ * M.vderiv j a s - (M.vmixed j a s +
      -(M.vderiv j a s ^ (-M.γ⁻¹)) * M.vderiv2 j a s +
      (M.r s * M.vderiv j a s + (M.y j + M.r s * a) * M.vderiv2 j a s) +
      M.lam j * (M.vderiv (!j) a s - M.vderiv j a s))) a :=
    (hvj.const_mul M.ρ).sub (((hmj.add hH).add hlin).add hlam)
  have hzero : HasDerivAt F 0 a := (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hF0
  have huniq := hFd.unique hzero
  simp only [MuEqAt, saving, cfun]
  rw [neg_one_div_eq]
  linarith

/-- **The equation for `μ`, from the regularity bundle and the mixed derivative**, given the HJB
equation. -/
theorem mu_equation_of_regular {P : Primitives} (A2 : Regular P) (hmix : MixedDeriv P)
    (hP : M.toPrimitives = P) (hM : M.ContPath) (hjb : ∀ i, ∀ q ∈ M.Dom, M.HJBAt i q.1 q.2)
    {j : Bool} {p : ℝ × ℝ} (hp : p ∈ M.Dom) : M.MuEqAt j p.1 p.2 := by
  subst hP
  exact M.mu_equation hjb (fun i q hq => (hmix M rfl hM i q hq).2)
    (fun i q hq => A2.twice M rfl hM i q.1 q.2 hq.1 ⟨hq.2.1.le, hq.2.2⟩) hp

/-! ## Perturbations of the rate path -/

/-- Two models with the same primitives and the same rate path are equal. -/
lemma model_ext {M1 M2 : Model} (hP : M1.toPrimitives = M2.toPrimitives) (hr : M1.r = M2.r) :
    M1 = M2 := by
  cases M1; cases M2; cases hP; cases hr; rfl

/-- If `|ε| K ≤ η`, with `r` at distance `η` from the ends of the band and `|h| ≤ K`, the
perturbation is not clipped. -/
lemma perturb_r_eq {h : ℝ → ℝ} (hh : Measurable h) {η K ε : ℝ}
    (hin : ∀ s, M.rlo + η ≤ M.r s ∧ M.r s ≤ M.rhi - η) (hK : ∀ s, |h s| ≤ K)
    (hε : |ε| * K ≤ η) (s : ℝ) : (M.perturb h hh ε).r s = M.r s + ε * h s := by
  have h1 : |ε * h s| ≤ η := by
    rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left (hK s) (abs_nonneg ε)) hε
  have h2 := abs_le.mp h1
  have h3 := hin s
  change max M.rlo (min M.rhi (M.r s + ε * h s)) = M.r s + ε * h s
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- **For small `ε`, the perturbed rate path is `r + ε h`.** -/
lemma eventually_perturb_r (hin : M.Inner) {h : ℝ → ℝ} (hh : Measurable h)
    (hK : ∃ K, ∀ s, |h s| ≤ K) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s, (M.perturb h hh ε).r s = M.r s + ε * h s := by
  obtain ⟨η, hη, hin⟩ := hin
  obtain ⟨K, hK⟩ := hK
  have hcont : Tendsto (fun ε : ℝ => |ε| * K) (𝓝 0) (𝓝 (|(0 : ℝ)| * K)) :=
    (continuous_abs.mul continuous_const).tendsto 0
  rw [abs_zero, zero_mul] at hcont
  filter_upwards [hcont.eventually (gt_mem_nhds hη)] with ε hε s
  exact M.perturb_r_eq hh hin hK hε.le s

/-- The perturbation by `0` is the model itself. -/
lemma perturb_zero {h : ℝ → ℝ} (hh : Measurable h) : M.perturb h hh 0 = M := by
  refine model_ext rfl (funext fun s => ?_)
  change max M.rlo (min M.rhi (M.r s + 0 * h s)) = M.r s
  rw [zero_mul, add_zero, min_eq_right (M.hr_hi s), max_eq_right (M.hr_lo s)]

/-- The perturbed models have the same primitives. -/
lemma perturb_toPrimitives {h : ℝ → ℝ} (hh : Measurable h) (ε : ℝ) :
    (M.perturb h hh ε).toPrimitives = M.toPrimitives := rfl

/-- **A perturbation of a continuous rate path in a direction is a continuous rate path.** -/
lemma perturb_contPath (hM : M.ContPath) {h : ℝ → ℝ} (hd : Direction M.T h) (hh : Measurable h)
    (ε : ℝ) : (M.perturb h hh ε).ContPath := by
  refine ⟨fun s hs => ?_, ?_⟩
  · change max M.rlo (min M.rhi (M.r s + ε * h s)) = M.rinf
    rw [hM.1 s hs, hd.tail s hs, mul_zero, add_zero, min_eq_right M.hhi, max_eq_right M.hlo]
  · change ContinuousOn (fun s => max M.rlo (min M.rhi (M.r s + ε * h s))) (Icc 0 M.T)
    have hclip : Continuous (fun x : ℝ => max M.rlo (min M.rhi x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact hclip.comp_continuousOn (hM.2.add (continuousOn_const.mul hd.cont))

/-! ## The equation for `ζ` -/

/-- **The equation for `ζ`**, by differentiating the equation for `μ` in the rate path in the
direction `h` (`RateDeriv`): `ξ ζ = ∂ₜ ζ + s ∂ₐ ζ + λ (ζ_{-j} - ζ_j) + h N`, that is
`gen ζ = -h N`. Here `hmu` is the equation for `μ` of the perturbed models at the state. -/
theorem zeta_equation (hin : M.Inner) {h : ℝ → ℝ} (hd : Direction M.T h) (hh : Measurable h)
    {ζ ζa ζt : Bool → ℝ → ℝ → ℝ} (hrate : M.RateDeriv h hh ζ ζa ζt)
    {j : Bool} {p : ℝ × ℝ} (hp : p ∈ M.Dom)
    (htwice : HasDerivAt (fun x => M.vderiv j x p.2) (M.vderiv2 j p.1 p.2) p.1)
    (hmu : ∀ᶠ ε in 𝓝 (0 : ℝ), (M.perturb h hh ε).MuEqAt j p.1 p.2) :
    M.gen ζ ζa ζt j p.1 p.2 = -(h p.2) * M.Nfun j p.1 p.2 := by
  obtain ⟨a, s⟩ := p
  have ha : M.abar < a := hp.1
  have hs : s ∈ Ioo 0 M.T := hp.2
  have h0s : 0 ≤ s := hs.1.le
  have hsT : s < M.T := hs.2
  have hr := M.eventually_perturb_r hin hh hd.bdd
  -- derivatives in the rate path
  have hμj : HasDerivAt (fun ε => (M.perturb h hh ε).vderiv j a s) (ζ j a s) 0 :=
    (hrate j).1 a s ha ⟨h0s, hsT⟩
  have hμn : HasDerivAt (fun ε => (M.perturb h hh ε).vderiv (!j) a s) (ζ (!j) a s) 0 :=
    (hrate (!j)).1 a s ha ⟨h0s, hsT⟩
  have hv2 : HasDerivAt (fun ε => (M.perturb h hh ε).vderiv2 j a s) (ζa j a s) 0 :=
    ((hrate j).2 (a, s) hp).1
  have hvm : HasDerivAt (fun ε => (M.perturb h hh ε).vmixed j a s) (ζt j a s) 0 :=
    ((hrate j).2 (a, s) hp).2.1
  -- values at `ε = 0`
  have e0 := M.perturb_zero hh
  have hμ0 : (M.perturb h hh 0).vderiv j a s = M.vderiv j a s := by rw [e0]
  have hv20 : (M.perturb h hh 0).vderiv2 j a s = M.vderiv2 j a s := by rw [e0]
  have hμ := M.vderiv_pos h0s hsT ha j
  -- the equation for `μ` of the perturbed models, `L ε = R ε` near `0`
  set L : ℝ → ℝ := fun ε => (M.ρ - (M.r s + ε * h s)) * (M.perturb h hh ε).vderiv j a s with hL
  set R : ℝ → ℝ := fun ε => (M.perturb h hh ε).vmixed j a s +
    (M.y j + (M.r s + ε * h s) * a - (M.perturb h hh ε).vderiv j a s ^ (-1 / M.γ)) *
      (M.perturb h hh ε).vderiv2 j a s +
    M.lam j * ((M.perturb h hh ε).vderiv (!j) a s - (M.perturb h hh ε).vderiv j a s) with hR
  have hLR : L =ᶠ[𝓝 0] R := by
    filter_upwards [hmu, hr] with ε hε hrε
    have e := hε
    simp only [MuEqAt, saving, cfun] at e
    rw [hrε s] at e
    simp only [hL, hR]
    exact e
  -- derivatives at `0`
  have hlin : HasDerivAt (fun ε : ℝ => M.r s + ε * h s) (h s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h s)).const_add (M.r s)
  have hLd : HasDerivAt L (-(h s) * (M.perturb h hh 0).vderiv j a s +
      (M.ρ - (M.r s + 0 * h s)) * ζ j a s) 0 :=
    (hlin.const_sub M.ρ).mul hμj
  have hpow : HasDerivAt (fun ε => (M.perturb h hh ε).vderiv j a s ^ (-1 / M.γ))
      (ζ j a s * (-1 / M.γ) * (M.perturb h hh 0).vderiv j a s ^ (-1 / M.γ - 1)) 0 :=
    hμj.rpow_const (Or.inl (by rw [hμ0]; exact hμ.ne'))
  have hsav : HasDerivAt (fun ε => M.y j + (M.r s + ε * h s) * a -
      (M.perturb h hh ε).vderiv j a s ^ (-1 / M.γ))
      (h s * a - ζ j a s * (-1 / M.γ) * (M.perturb h hh 0).vderiv j a s ^ (-1 / M.γ - 1)) 0 :=
    ((hlin.mul_const a).const_add (M.y j)).sub hpow
  have hRd : HasDerivAt R (ζt j a s +
      ((h s * a - ζ j a s * (-1 / M.γ) * (M.perturb h hh 0).vderiv j a s ^ (-1 / M.γ - 1)) *
        (M.perturb h hh 0).vderiv2 j a s +
      (M.y j + (M.r s + 0 * h s) * a - (M.perturb h hh 0).vderiv j a s ^ (-1 / M.γ)) *
        ζa j a s) +
      M.lam j * (ζ (!j) a s - ζ j a s)) 0 :=
    (hvm.add (hsav.mul hv2)).add ((hμn.sub hμj).const_mul (M.lam j))
  have huniq := hLd.unique (hRd.congr_of_eventuallyEq hLR)
  rw [hμ0, hv20] at huniq
  -- the chain rule for consumption at the state
  have hcd := M.cderiv_eq h0s hsT ha htwice
  simp only [gen, saving, xi, Nfun, cfun]
  linear_combination (-1 : ℝ) * huniq + (-ζ j a s) * hcd

/-- **The equation for `ζ`, from the regularity bundle, `MixedDeriv` and `RateDeriv`**, given the
HJB equation for the
perturbed models near `ε = 0`. -/
theorem zeta_equation_of_regular {P : Primitives} (A2 : Regular P) (hmix : MixedDeriv P)
    (hP : M.toPrimitives = P) (hM : M.ContPath) (hin : M.Inner) {h : ℝ → ℝ}
    (hd : Direction M.T h) (hh : Measurable h) {ζ ζa ζt : Bool → ℝ → ℝ → ℝ}
    (hrate : M.RateDeriv h hh ζ ζa ζt)
    (hjb : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ M.Dom, (M.perturb h hh ε).HJBAt i q.1 q.2)
    {j : Bool} {p : ℝ × ℝ} (hp : p ∈ M.Dom) :
    M.gen ζ ζa ζt j p.1 p.2 = -(h p.2) * M.Nfun j p.1 p.2 := by
  subst hP
  refine M.zeta_equation hin hd hh hrate hp
    (A2.twice M rfl hM j p.1 p.2 hp.1 ⟨hp.2.1.le, hp.2.2⟩) ?_
  filter_upwards [hjb] with ε hε
  exact (M.perturb h hh ε).mu_equation_of_regular A2 hmix rfl (M.perturb_contPath hM hd hh ε) hε hp

/-! ## The equation for `N` -/

/-- **The partial derivative of `N` in wealth**: `∂ₐ N = 2 ∂ₐ μ + a ∂ₐ² μ`. -/
theorem hasDerivAt_Nfun_a {j : Bool} {a s : ℝ}
    (htw : HasDerivAt (fun x => M.vderiv j x s) (M.vderiv2 j a s) a)
    (h3 : HasDerivAt (fun x => M.vderiv2 j x s) (M.vderiv3 j a s) a) :
    HasDerivAt (fun x => M.Nfun j x s) (M.Nda j a s) a := by
  have h := htw.add ((hasDerivAt_id' a).mul h3)
  unfold Nfun Nda
  exact h.congr_deriv (by ring)

/-- **The partial derivative of `N` in time**: `∂ₜ N = ∂ₜ μ + a ∂ₜ ∂ₐ μ`. -/
theorem hasDerivAt_Nfun_t {j : Bool} {a s : ℝ}
    (hmt : HasDerivAt (fun s' => M.vderiv j a s') (M.vmixed j a s) s)
    (h2t : HasDerivAt (fun s' => M.vderiv2 j a s') (M.vmixed2 j a s) s) :
    HasDerivAt (fun s' => M.Nfun j a s') (M.Ndt j a s) s := by
  unfold Nfun Ndt
  exact hmt.add (h2t.const_mul a)

/-- **The partial derivatives of `N`, from the regularity bundle, `MixedDeriv` and `ThirdDeriv`.**
-/
theorem hasDerivAt_Nfun_of_regular {P : Primitives} (A2 : Regular P)
    (hmix : MixedDeriv P) (hthird : ThirdDeriv P) (hP : M.toPrimitives = P)
    (hM : M.ContPath) (i : Bool) {p : ℝ × ℝ} (hp : p ∈ M.Dom) :
    HasDerivAt (fun x => M.Nfun i x p.2) (M.Nda i p.1 p.2) p.1 ∧
      HasDerivAt (fun s => M.Nfun i p.1 s) (M.Ndt i p.1 p.2) p.2 := by
  subst hP
  have g5 := hthird M rfl hM i p hp
  exact ⟨M.hasDerivAt_Nfun_a (A2.twice M rfl hM i p.1 p.2 hp.1 ⟨hp.2.1.le, hp.2.2⟩) g5.1,
    M.hasDerivAt_Nfun_t (hmix M rfl hM i p hp).1 g5.2.2⟩

/-- **The equation for `N`**, by differentiating the equation for `μ` in `a` (`ThirdDeriv` for the
derivatives of `∂ₐ μ` and `∂ₜ μ` in `a`): the generator of `N` with killing at the rate `ξ` is
`-∂ₐ c · μ + (y_j - c) ∂ₐ μ`. -/
theorem N_equation (hmu : ∀ i, ∀ q ∈ M.Dom, M.MuEqAt i q.1 q.2)
    (htwice : ∀ i, ∀ q ∈ M.Dom,
      HasDerivAt (fun x => M.vderiv i x q.2) (M.vderiv2 i q.1 q.2) q.1)
    (h3 : ∀ i, ∀ q ∈ M.Dom, HasDerivAt (fun x => M.vderiv2 i x q.2) (M.vderiv3 i q.1 q.2) q.1)
    (hm2 : ∀ i, ∀ q ∈ M.Dom, HasDerivAt (fun x => M.vmixed i x q.2) (M.vmixed2 i q.1 q.2) q.1)
    {j : Bool} {p : ℝ × ℝ} (hp : p ∈ M.Dom) :
    M.gen M.Nfun M.Nda M.Ndt j p.1 p.2 =
      -M.cderiv j p.1 p.2 * M.vderiv j p.1 p.2 +
        (M.y j - M.cfun j p.1 p.2) * M.vderiv2 j p.1 p.2 := by
  obtain ⟨a, s⟩ := p
  have ha : M.abar < a := hp.1
  have hs : s ∈ Ioo 0 M.T := hp.2
  have h0s : 0 ≤ s := hs.1.le
  have hsT : s < M.T := hs.2
  -- the equation for `μ` as `G = 0` near `a`
  set G : ℝ → ℝ := fun x => (M.ρ - M.r s) * M.vderiv j x s - (M.vmixed j x s +
    (M.y j + M.r s * x - M.cfun j x s) * M.vderiv2 j x s +
    M.lam j * (M.vderiv (!j) x s - M.vderiv j x s)) with hG
  have hG0 : G =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    have := hmu j (x, s) ⟨hx, hs⟩
    simp only [MuEqAt, saving] at this
    simp only [hG]
    linarith
  have htj := htwice j (a, s) hp
  have htn := htwice (!j) (a, s) hp
  have h3j := h3 j (a, s) hp
  have hm2j := hm2 j (a, s) hp
  have hcd := M.hasDerivAt_cfun' h0s hsT ha htj
  have hsav : HasDerivAt (fun x => M.y j + M.r s * x - M.cfun j x s)
      (M.r s - M.cderiv j a s) a := by
    have h1 : HasDerivAt (fun x => M.y j + M.r s * x) (M.r s) a := by
      simpa using ((hasDerivAt_id a).const_mul (M.r s)).const_add (M.y j)
    exact h1.sub hcd
  have hGd : HasDerivAt G ((M.ρ - M.r s) * M.vderiv2 j a s - (M.vmixed2 j a s +
      ((M.r s - M.cderiv j a s) * M.vderiv2 j a s +
        (M.y j + M.r s * a - M.cfun j a s) * M.vderiv3 j a s) +
      M.lam j * (M.vderiv2 (!j) a s - M.vderiv2 j a s))) a :=
    (htj.const_mul (M.ρ - M.r s)).sub ((hm2j.add (hsav.mul h3j)).add
      ((htn.sub htj).const_mul (M.lam j)))
  have hzero : HasDerivAt G 0 a := (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hG0
  have hD := hGd.unique hzero
  have hM := hmu j (a, s) hp
  simp only [MuEqAt, saving] at hM
  simp only [gen, Nfun, Nda, Ndt, xi, saving]
  linear_combination (-1 : ℝ) * hM + (-a) * hD

/-- **The drift of `N` in the form of Lemma 15**:
`-∂ₐ c · μ + (y - c) ∂ₐ μ = -∂ₐ c · (μ / (IES · c)) (y + (IES - 1) c)` with `IES = 1/γ`. -/
theorem gen_N_eq_drift {j : Bool} {a s : ℝ} (h0s : 0 ≤ s) (hsT : s < M.T) (ha : M.abar < a)
    (htw : HasDerivAt (fun x => M.vderiv j x s) (M.vderiv2 j a s) a) :
    -M.cderiv j a s * M.vderiv j a s + (M.y j - M.cfun j a s) * M.vderiv2 j a s =
      -M.cderiv j a s * (M.vderiv j a s / (1 / M.γ * M.cfun j a s)) *
        (M.y j + (1 / M.γ - 1) * M.cfun j a s) := by
  have hc := M.cfun_pos h0s hsT ha j
  have hγ := M.hγ
  -- `∂ₐ μ = -μ / (IES · c) · ∂ₐ c`
  have hv2 : M.vderiv2 j a s =
      -M.vderiv j a s / (1 / M.γ * M.cfun j a s) * M.cderiv j a s := by
    rw [M.vderiv2_eq h0s hsT ha htw, ← M.util_deriv_cfun h0s hsT ha j]
    have e : M.cfun j a s ^ (-M.γ) = M.cfun j a s ^ (-M.γ - 1) * M.cfun j a s := by
      rw [← rpow_add_one hc.ne']; congr 1; ring
    rw [e]
    field_simp
  have h := lemma15_drift (M.r s) a (M.y j) (M.cfun j a s) (M.cderiv j a s) (M.vderiv j a s)
    (1 / M.γ) hc.ne' (by positivity)
  rw [hv2, ← h]
  ring

/-- **The drift of `N` is nonpositive** when `γ ≤ 1`: `∂ₐ c ≥ 0`, `μ, c > 0`, and
`y + (1/γ - 1) c > 0`. -/
theorem drift_N_nonpos (hγ1 : M.γ ≤ 1) {j : Bool} {a s : ℝ} (h0s : 0 ≤ s) (hsT : s < M.T)
    (ha : M.abar < a) (htw : HasDerivAt (fun x => M.vderiv j x s) (M.vderiv2 j a s) a) :
    -M.cderiv j a s * M.vderiv j a s + (M.y j - M.cfun j a s) * M.vderiv2 j a s ≤ 0 := by
  rw [M.gen_N_eq_drift h0s hsT ha htw]
  have hc := M.cfun_pos h0s hsT ha j
  have hμ := M.vderiv_pos h0s hsT ha j
  have hcd := M.cderiv_nonneg h0s hsT ha htw
  have hγ := M.hγ
  have hies : 0 ≤ 1 / M.γ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hγ, one_mul]; exact hγ1
  have hy := M.y_pos j
  have h1 : 0 < M.vderiv j a s / (1 / M.γ * M.cfun j a s) := by positivity
  have h2 : 0 < M.y j + (1 / M.γ - 1) * M.cfun j a s := by
    have := mul_nonneg hies hc.le; linarith
  have h3 : 0 ≤ M.cderiv j a s * (M.vderiv j a s / (1 / M.γ * M.cfun j a s)) *
      (M.y j + (1 / M.γ - 1) * M.cfun j a s) := by positivity
  linarith

/-- **The generator of `N` is nonpositive above the limit before `T`** when `γ ≤ 1`. -/
theorem gen_N_nonpos (hγ1 : M.γ ≤ 1) (hmu : ∀ i, ∀ q ∈ M.Dom, M.MuEqAt i q.1 q.2)
    (htwice : ∀ i, ∀ q ∈ M.Dom,
      HasDerivAt (fun x => M.vderiv i x q.2) (M.vderiv2 i q.1 q.2) q.1)
    (h3 : ∀ i, ∀ q ∈ M.Dom, HasDerivAt (fun x => M.vderiv2 i x q.2) (M.vderiv3 i q.1 q.2) q.1)
    (hm2 : ∀ i, ∀ q ∈ M.Dom, HasDerivAt (fun x => M.vmixed i x q.2) (M.vmixed2 i q.1 q.2) q.1)
    {j : Bool} {p : ℝ × ℝ} (hp : p ∈ M.Dom) : M.gen M.Nfun M.Nda M.Ndt j p.1 p.2 ≤ 0 := by
  rw [M.N_equation hmu htwice h3 hm2 hp]
  exact M.drift_N_nonpos hγ1 hp.2.1.le hp.2.2 hp.1 (htwice j p hp)

/-- **The equation for `N`, from the regularity bundle, `MixedDeriv` and `ThirdDeriv`**, given the
HJB equation, and its
sign when `γ ≤ 1`. -/
theorem N_equation_of_regular {P : Primitives} (A2 : Regular P) (hmix : MixedDeriv P)
    (hthird : ThirdDeriv P) (hP : M.toPrimitives = P) (hM : M.ContPath)
    (hjb : ∀ i, ∀ q ∈ M.Dom, M.HJBAt i q.1 q.2) {j : Bool} {p : ℝ × ℝ} (hp : p ∈ M.Dom) :
    M.gen M.Nfun M.Nda M.Ndt j p.1 p.2 =
        -M.cderiv j p.1 p.2 * M.vderiv j p.1 p.2 +
          (M.y j - M.cfun j p.1 p.2) * M.vderiv2 j p.1 p.2 ∧
      (M.γ ≤ 1 → M.gen M.Nfun M.Nda M.Ndt j p.1 p.2 ≤ 0) := by
  have hmu : ∀ i, ∀ q ∈ M.Dom, M.MuEqAt i q.1 q.2 := fun i q hq =>
    M.mu_equation_of_regular A2 hmix hP hM hjb hq
  subst hP
  have htwice : ∀ i, ∀ q ∈ M.Dom,
      HasDerivAt (fun x => M.vderiv i x q.2) (M.vderiv2 i q.1 q.2) q.1 :=
    fun i q hq => A2.twice M rfl hM i q.1 q.2 hq.1 ⟨hq.2.1.le, hq.2.2⟩
  have h3 : ∀ i, ∀ q ∈ M.Dom,
      HasDerivAt (fun x => M.vderiv2 i x q.2) (M.vderiv3 i q.1 q.2) q.1 :=
    fun i q hq => (hthird M rfl hM i q hq).1
  have hm2 : ∀ i, ∀ q ∈ M.Dom,
      HasDerivAt (fun x => M.vmixed i x q.2) (M.vmixed2 i q.1 q.2) q.1 :=
    fun i q hq => (hthird M rfl hM i q hq).2.1
  exact ⟨M.N_equation hmu htwice h3 hm2 hp,
    fun hγ1 => M.gen_N_nonpos hγ1 hmu htwice h3 hm2 hp⟩

/-! ## `N ≥ 0` -/

/-- **`N ≥ 0`** when `γ ≤ 1` and consumption is concave in wealth: with `c' = ∂ₐ c ≥ 0`,
concavity and `c ≥ 0` give `(a - a̲) c' ≤ c`, so `N = c^{-γ-1} (c - γ a c') ≥ 0`. This is the
step of Lemma A.6 of Achdou et al. (2022) that the proof of Lemma 15 uses for `G_t ≥ 0`. -/
theorem Nfun_nonneg (hγ1 : M.γ ≤ 1) {j : Bool} {a t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T)
    (ha : M.abar < a) (htw : HasDerivAt (fun x => M.vderiv j x t) (M.vderiv2 j a t) a)
    (hconc : ConcaveOn ℝ (Ioi M.abar) (fun x => M.cfun j x t)) :
    0 ≤ M.Nfun j a t := by
  have hc := M.cfun_pos h0t ht ha j
  have hcd := M.cderiv_nonneg h0t ht ha htw
  have hcder := M.hasDerivAt_cfun' h0t ht ha htw
  have hγ := M.hγ
  have habar := M.habar
  -- `(a - a̲) c' ≤ c`, from the chords of the concave function `c` and `c > 0`
  have hlim : (a - M.abar) * M.cderiv j a t ≤ M.cfun j a t := by
    have hT : Tendsto (fun b => (a - b) * M.cderiv j a t) (𝓝[>] M.abar)
        (𝓝 ((a - M.abar) * M.cderiv j a t)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with b hb
    have hs := hconc.le_slope_of_hasDerivAt (mem_Ioi.mpr hb.1) (mem_Ioi.mpr ha) hb.2 hcder
    rw [slope_def_field] at hs
    have hab : 0 < a - b := by linarith [hb.2]
    have hcb : 0 < M.cfun j b t := M.cfun_pos h0t ht hb.1 j
    rw [le_div_iff₀ hab] at hs
    nlinarith
  -- `γ a c' ≤ (a - a̲) c'`
  have hle : M.γ * a * M.cderiv j a t ≤ (a - M.abar) * M.cderiv j a t := by
    rcases le_or_gt 0 a with h0 | h0
    · have : M.γ * a ≤ a - M.abar := by nlinarith
      exact mul_le_mul_of_nonneg_right this hcd
    · have : M.γ * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le h0.le
      have : 0 ≤ a - M.abar := by linarith
      nlinarith
  -- `N = c^{-γ-1} (c - γ a c')`
  have hv2 := M.vderiv2_eq h0t ht ha htw
  have hμ := M.util_deriv_cfun h0t ht ha j
  have e : M.cfun j a t ^ (-M.γ) = M.cfun j a t ^ (-M.γ - 1) * M.cfun j a t := by
    rw [← rpow_add_one hc.ne']; congr 1; ring
  have hpow : 0 < M.cfun j a t ^ (-M.γ - 1) := rpow_pos_of_pos hc _
  have hN : M.Nfun j a t = M.cfun j a t ^ (-M.γ - 1) *
      (M.cfun j a t - M.γ * a * M.cderiv j a t) := by
    unfold Nfun
    rw [hv2, ← hμ, e]
    ring
  rw [hN]
  exact mul_nonneg hpow.le (by linarith)

/-- **`N ≥ 0`, from the regularity bundle.** -/
theorem Nfun_nonneg_of_regular {P : Primitives} (A2 : Regular P) (hP : M.toPrimitives = P)
    (hM : M.ContPath) (hγ1 : M.γ ≤ 1) {j : Bool} {a t : ℝ} (ht : t ∈ Ico 0 M.T)
    (ha : M.abar < a) : 0 ≤ M.Nfun j a t := by
  subst hP
  exact M.Nfun_nonneg hγ1 ht.1 ht.2 ha (A2.twice M rfl hM j a t ha ht) (A2.concave M rfl hM j t ht)

end Model

end MFG.Household
