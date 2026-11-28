import MFGExistence.Lemma19
import MFGExistence.PathBounds

/-!
# Tools for the deviation arguments of Lemmas 2, 7 and 20

The bounds on consumption in Lemmas 2, 7 and 20 are proved here by deviations from the optimal
plan of the problem on `[0, ∞)` that change consumption on a whole set of dates and households at
once, rather than on a short interval after one date. This avoids Lebesgue points and right
continuous versions of the value of the future. This file collects what those arguments share:

* marginal utility: the tangent line of `u` and of `x ↦ x^{-γ}`;
* the propensity `m_r(t)` of equation (3), written with the cumulative return `R`:
  `∫_t^s θ(r) = Θ(s) - Θ(t)` with `Θ(s) = (ρ s - (1-γ) R(s))/γ`, and the consumption profile of a
  household without income, `e^{(R(s) - R(t) - ρ (s-t))/γ}`, whose present value at `t` is
  `1/m_r(t)`;
* the integral form of the product rule, from Mathlib's fundamental theorem of calculus for
  absolutely continuous functions.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## Marginal utility -/

/-- **The tangent line of `x ↦ x^{-γ}`**, which is convex: for `x, y > 0`,
`(1+γ) x^{-γ} - γ x^{-γ-1} y ≤ y^{-γ}` (weighted AM–GM). -/
lemma rpow_neg_tangent {γ x y : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hy : 0 < y) :
    (1 + γ) * x ^ (-γ) - γ * x ^ (-γ - 1) * y ≤ y ^ (-γ) := by
  set t := y / x with ht
  have htpos : 0 < t := div_pos hy hx
  -- `1 ≤ (γ/(1+γ)) t + (1/(1+γ)) t^{-γ}`
  have hw1 : 0 ≤ γ / (1 + γ) := by positivity
  have hw2 : 0 ≤ 1 / (1 + γ) := by positivity
  have hw : γ / (1 + γ) + 1 / (1 + γ) = 1 := by field_simp; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 htpos.le
    (Real.rpow_nonneg htpos.le (-γ)) hw
  have hprod : t ^ (γ / (1 + γ)) * (t ^ (-γ)) ^ (1 / (1 + γ)) = 1 := by
    rw [← Real.rpow_mul htpos.le, ← Real.rpow_add htpos]
    have : γ / (1 + γ) + -γ * (1 / (1 + γ)) = 0 := by field_simp; ring
    rw [this, Real.rpow_zero]
  rw [hprod] at hamgm
  have hkey : 1 + γ - γ * t ≤ t ^ (-γ) := by
    have h1 : (1 + γ) * 1 ≤ (1 + γ) * (γ / (1 + γ) * t + 1 / (1 + γ) * t ^ (-γ)) :=
      mul_le_mul_of_nonneg_left hamgm (by positivity)
    have e : (1 + γ) * (γ / (1 + γ) * t + 1 / (1 + γ) * t ^ (-γ)) = γ * t + t ^ (-γ) := by
      field_simp
    linarith
  -- scale back by `x^{-γ}`
  have hxg : 0 < x ^ (-γ) := Real.rpow_pos_of_pos hx _
  have hty : t ^ (-γ) = y ^ (-γ) / x ^ (-γ) := by
    rw [ht, Real.div_rpow hy.le hx.le]
  have hx1 : x ^ (-γ - 1) = x ^ (-γ) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hty] at hkey
  rw [le_div_iff₀ hxg] at hkey
  rw [hx1]
  have e : (1 + γ) * x ^ (-γ) - γ * (x ^ (-γ) / x) * y = (1 + γ - γ * t) * x ^ (-γ) := by
    rw [ht]; field_simp
  rw [e]
  exact hkey

/-- `(1-γ) u(x) = x^{1-γ}` when `γ ≠ 1`. -/
lemma one_sub_mul_util {γ x : ℝ} (hγ1 : γ ≠ 1) : (1 - γ) * util γ x = x ^ (1 - γ) := by
  unfold util
  simp only [hγ1, ↓reduceIte]
  have : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
  field_simp

/-- `x^{-γ} x = x^{1-γ}` for `x > 0`. -/
lemma rpow_neg_mul_self {γ x : ℝ} (hx : 0 < x) : x ^ (-γ) * x = x ^ (1 - γ) := by
  rw [show (1 - γ) = -γ + 1 by ring, Real.rpow_add hx, Real.rpow_one]

/-! ## The integral form of the product rule -/

/-- **Product rule for indefinite integrals.** If `f, g` are integrable on `[0, b]`, then
`(∫₀ᵇ f)(∫₀ᵇ g) = ∫₀ᵇ (f(x) ∫₀ˣ g + g(x) ∫₀ˣ f)`. -/
lemma integral_product_rule {f g : ℝ → ℝ} {b : ℝ}
    (hf : IntervalIntegrable f volume 0 b) (hg : IntervalIntegrable g volume 0 b) :
    (∫ x in (0:ℝ)..b, f x) * (∫ x in (0:ℝ)..b, g x) =
      ∫ x in (0:ℝ)..b, (f x * (∫ y in (0:ℝ)..x, g y) + (∫ y in (0:ℝ)..x, f y) * g x) := by
  have h0 : (0:ℝ) ∈ uIcc 0 b := left_mem_uIcc
  have hFac := hf.absolutelyContinuousOnInterval_intervalIntegral h0
  have hGac := hg.absolutelyContinuousOnInterval_intervalIntegral h0
  have hmain := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hFac hGac
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at hmain
  rw [← hmain]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with x hfx hgx hx
  have hxI : x ∈ uIcc 0 b := uIoc_subset_uIcc hx
  rw [(hfx hxI 0 h0).deriv, (hgx hxI 0 h0).deriv]

/-- Change of variables `s = t + u` on `(t, ∞)`. -/
lemma setIntegral_Ioi_shift (f : ℝ → ℝ) (t : ℝ) :
    ∫ u in Ioi (0:ℝ), f (t + u) = ∫ s in Ioi t, f s := by
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Ioi (a := t))
  have e : (fun u : ℝ => t + u) ⁻¹' Ioi t = Ioi 0 := by
    ext u; simp
  rw [e] at hmp
  exact hmp.integral_comp (measurableEmbedding_addLeft t) f

lemma integrableOn_Ioi_shift {f : ℝ → ℝ} {t : ℝ} :
    IntegrableOn (fun u => f (t + u)) (Ioi 0) ↔ IntegrableOn f (Ioi t) := by
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Ioi (a := t))
  have e : (fun u : ℝ => t + u) ⁻¹' Ioi t = Ioi 0 := by
    ext u; simp
  rw [e] at hmp
  exact hmp.integrable_comp_emb (measurableEmbedding_addLeft t)

lemma measurable_state_comp {α : Type*} [MeasurableSpace α] (b : Bool) {f : α → ℝ}
    {g : α → Path} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => state b (f a) (g a) := by
  have := (measurable_state b).comp (hf.prodMk hg)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using this

/-- A function that depends measurably on a measurable boolean is measurable. -/
lemma measurable_bool_dep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : α → Bool}
    (hg : Measurable g) {f : Bool → α → β} (hf : ∀ b, Measurable (f b)) :
    Measurable fun a => f (g a) a := by
  have e : (fun a => f (g a) a) = fun a => if g a = true then f true a else f false a := by
    funext a
    cases h : g a
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
  rw [e]
  exact Measurable.ite (measurableSet_eq_fun hg measurable_const) (hf true) (hf false)

/-- Joint measurability of `(σ, a) ↦ ∫₀^σ f(τ, a) dτ`. -/
lemma measurable_intervalIntegral_param' {α : Type*} [MeasurableSpace α] {f : ℝ → α → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × α => ∫ τ in (0:ℝ)..q.1, f τ q.2 := by
  have hset : ∀ (lo hi : ℝ × α → ℝ), Measurable lo → Measurable hi →
      Measurable fun q : ℝ × α => ∫ τ in Ioc (lo q) (hi q), f τ q.2 := by
    intro lo hi hlo hhi
    let F : ℝ × α → ℝ → ℝ := fun q τ => if lo q < τ ∧ τ ≤ hi q then f τ q.2 else 0
    have hF : StronglyMeasurable (Function.uncurry F) := by
      refine Measurable.stronglyMeasurable (Measurable.ite ?_ ?_ measurable_const)
      · exact (measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hhi.comp measurable_fst))
      · exact hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have h := (hF.integral_prod_right (ν := volume)).measurable
    convert h using 1
    funext q
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext τ; simp [F, Set.indicator, Set.mem_Ioc]
  have h1 := hset (fun _ => 0) (fun q => q.1) measurable_const measurable_fst
  have h2 := hset (fun q => q.1) (fun _ => 0) measurable_fst measurable_const
  convert h1.sub h2 using 1
  funext q
  rfl

namespace Model

variable (M : Model)

/-! ## The propensity `m_r` and consumption without income -/

/-- `Θ(s) = (ρ s - (1-γ) R(s))/γ`: `∫_t^s θ(r) = Θ(s) - Θ(t)` for `θ(x) = (ρ - (1-γ) x)/γ`. -/
noncomputable def Th (s : ℝ) : ℝ := (M.ρ * s - (1 - M.γ) * M.R s) / M.γ

/-- `g(s) = (R(s) - ρ s)/γ = R(s) - Θ(s)`: consumption of a household without income grows at
the rate `(r - ρ)/γ`. -/
noncomputable def gE (s : ℝ) : ℝ := (M.R s - M.ρ * s) / M.γ

lemma R_sub_Th (s : ℝ) : M.R s - M.Th s = M.gE s := by
  have := M.hγ.ne'
  unfold Th gE; field_simp; ring

lemma integral_theta (t s : ℝ) :
    ∫ τ in t..s, PathBounds.thetaCRRA M.ρ M.γ (M.r τ) = M.Th s - M.Th t := by
  have hγ := M.hγ.ne'
  unfold PathBounds.thetaCRRA
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    ((M.intervalIntegrable_r t s).const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, ← M.R_sub s t, smul_eq_mul]
  unfold Th; field_simp; ring

/-- The profile of consumption without income from date `t`: `ψ_t(s) = e^{g(s) - g(t)}`. -/
noncomputable def psi (t s : ℝ) : ℝ := exp (M.gE s - M.gE t)

lemma psi_pos (t s : ℝ) : 0 < M.psi t s := exp_pos _

/-- Its present value at `t` is discounted by `Θ`: `e^{-R(t,s)} ψ_t(s) = e^{-(Θ(s) - Θ(t))}`. -/
lemma exp_R_psi (t s : ℝ) :
    exp (-(M.R s - M.R t)) * M.psi t s = exp (-(M.Th s - M.Th t)) := by
  unfold psi; rw [← exp_add]; congr 1
  have h1 := M.R_sub_Th s; have h2 := M.R_sub_Th t; linarith

/-- Marginal utility along the profile is proportional to the deflator:
`e^{-ρ s} ψ_t(s)^{-γ} = e^{-ρ t} e^{-R(t,s)}`. -/
lemma exp_rho_psi_neg (t s : ℝ) :
    exp (-(M.ρ * s)) * M.psi t s ^ (-M.γ) = exp (-(M.ρ * t)) * exp (-(M.R s - M.R t)) := by
  have hγ := M.hγ.ne'
  unfold psi
  rw [← Real.exp_mul, ← exp_add, ← exp_add]; congr 1
  unfold gE; field_simp; ring

/-- Utility along the profile is discounted by `Θ`: `e^{-ρ s} ψ_t(s)^{1-γ} = e^{-ρ t} e^{-(Θ(s) - Θ(t))}`. -/
lemma exp_rho_psi_one_sub (t s : ℝ) :
    exp (-(M.ρ * s)) * M.psi t s ^ (1 - M.γ) = exp (-(M.ρ * t)) * exp (-(M.Th s - M.Th t)) := by
  have hγ := M.hγ.ne'
  unfold psi
  rw [← Real.exp_mul, ← exp_add, ← exp_add]; congr 1
  unfold gE Th; field_simp; ring

/-! ## The propensity along the rate path -/

section Tail

variable {M}

/-- With the tail `r = r∞` after `T`, the rate path is in the band of `PathBounds`. -/
lemma inBand (htail : M.Tail) : PathBounds.InBand M.r M.rlo M.rhi M.rinf M.T where
  measurable := M.hr_meas
  band := ae_of_all _ fun s => ⟨M.hr_lo s, M.hr_hi s⟩
  tail := htail

end Tail

/-- The propensity `m_r(t)` of equation (3) along the rate path. -/
noncomputable def mr (t : ℝ) : ℝ := PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t

lemma mr_eq (t : ℝ) : M.mr t = (∫ s in Ioi t, exp (-(M.Th s - M.Th t)))⁻¹ := by
  unfold mr PathBounds.mpc
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  simp only [M.integral_theta]

lemma theta_bound {x : ℝ} (h1 : M.rlo ≤ x) (h2 : x ≤ M.rhi) :
    |PathBounds.thetaCRRA M.ρ M.γ x| ≤ (M.ρ + |1 - M.γ| * M.rhat) / M.γ := by
  unfold PathBounds.thetaCRRA
  rw [abs_div, abs_of_pos M.hγ]
  refine div_le_div_of_nonneg_right ?_ M.hγ.le
  have hx := M.abs_le_rhat h1 h2
  calc |M.ρ - (1 - M.γ) * x| ≤ |M.ρ| + |(1 - M.γ) * x| := abs_sub _ _
    _ ≤ M.ρ + |1 - M.γ| * M.rhat := by
        rw [abs_of_pos M.hρ, abs_mul]
        have := mul_le_mul_of_nonneg_left hx (abs_nonneg (1 - M.γ))
        linarith

section Tail

variable {M}

lemma goodRate_theta (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    PathBounds.GoodRate (fun s => PathBounds.thetaCRRA M.ρ M.γ (M.r s)) t M.T
      (PathBounds.thetaCRRA M.ρ M.γ M.rinf) ((M.ρ + |1 - M.γ| * M.rhat) / M.γ) :=
  (inBand htail).goodRate_comp (PathBounds.continuous_thetaCRRA _ _)
    (fun _ h1 h2 => M.theta_bound h1 h2)
    (by have := M.rhat_nonneg; have := M.hρ; have := M.hγ; positivity)
    (PathBounds.thetaCRRA_pos M.hγ M.hrinf M.hrinfρ) ht

lemma integrableOn_exp_Th (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    IntegrableOn (fun s => exp (-(M.Th s - M.Th t))) (Ioi t) := by
  have := (goodRate_theta htail ht).integrableOn_disc
  refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [M.integral_theta]

lemma mr_pos (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) : 0 < M.mr t :=
  PathBounds.mpc_crra_pos M.hγ M.hrinf M.hrinfρ (inBand htail) ht

lemma integral_exp_Th (t : ℝ) :
    ∫ s in Ioi t, exp (-(M.Th s - M.Th t)) = (M.mr t)⁻¹ := by
  rw [M.mr_eq, inv_inv]

/-- The present value at `t` of the profile `ψ_t` is `1/m_r(t)`. -/
lemma integral_psi (t : ℝ) :
    ∫ s in Ioi t, exp (-(M.R s - M.R t)) * M.psi t s = (M.mr t)⁻¹ := by
  simp_rw [M.exp_R_psi]; exact M.integral_exp_Th t

lemma integrableOn_psi (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    IntegrableOn (fun s => exp (-(M.R s - M.R t)) * M.psi t s) (Ioi t) := by
  simp_rw [M.exp_R_psi]; exact integrableOn_exp_Th htail ht

lemma integrableOn_exp_R (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    IntegrableOn (fun s => exp (-(M.R s - M.R t))) (Ioi t) := by
  have := PathBounds.integrableOn_pvUnit (inBand htail) M.hrinf ht
  refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [PathBounds.cumRet, ← M.R_sub]

/-- `e^{-R(t,S)} → 0` as `S → ∞`. -/
lemma tendsto_exp_neg_R (htail : M.Tail) (t : ℝ) :
    Tendsto (fun S => exp (-(M.R S - M.R t))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h : ∀ᶠ S in atTop, -(M.R M.T + M.rinf * (S - M.T) - M.R t) = -(M.R S - M.R t) := by
    filter_upwards [eventually_ge_atTop M.T] with S hS
    rw [M.R_tail htail hS]
  refine Tendsto.congr' h ?_
  refine tendsto_neg_atTop_atBot.comp ?_
  refine tendsto_atTop_add_const_right _ _ ?_
  refine tendsto_atTop_add_const_left _ _ ?_
  exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop M.hrinf

end Tail

lemma continuous_Th : Continuous M.Th := by
  unfold Th; exact ((continuous_const.mul continuous_id).sub
    (continuous_const.mul M.continuous_R)).div_const _

lemma continuous_gE : Continuous M.gE := by
  unfold gE; exact (M.continuous_R.sub (continuous_const.mul continuous_id)).div_const _

lemma measurable_mr : Measurable M.mr := by
  have e : M.mr = fun t => (∫ s, if t < s then exp (-(M.Th s - M.Th t)) else 0)⁻¹ := by
    funext t
    rw [M.mr_eq, ← integral_indicator measurableSet_Ioi]
    rfl
  rw [e]
  refine Measurable.inv ?_
  have hf : StronglyMeasurable (Function.uncurry fun t s : ℝ =>
      if t < s then exp (-(M.Th s - M.Th t)) else 0) := by
    refine Measurable.stronglyMeasurable (Measurable.ite
      (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const)
    exact ((M.continuous_Th.measurable.comp measurable_snd).sub
      (M.continuous_Th.measurable.comp measurable_fst)).neg.exp
  exact (hf.integral_prod_right (ν := volume)).measurable

/-- The bound `L_θ = (ρ + |1-γ| r̂)/γ` on `|θ|` along the band. -/
noncomputable def Lth : ℝ := (M.ρ + |1 - M.γ| * M.rhat) / M.γ

lemma Lth_pos : 0 < M.Lth := by
  unfold Lth; have := M.rhat_nonneg; have := M.hρ; have := M.hγ; positivity

lemma intervalIntegrable_theta (t s : ℝ) :
    IntervalIntegrable (fun u => PathBounds.thetaCRRA M.ρ M.γ (M.r u)) volume t s := by
  refine (intervalIntegrable_const (c := M.Lth)).mono_fun
    ((PathBounds.continuous_thetaCRRA M.ρ M.γ).measurable.comp M.hr_meas).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  show ‖PathBounds.thetaCRRA M.ρ M.γ (M.r u)‖ ≤ |M.Lth|
  rw [Real.norm_eq_abs, abs_of_pos M.Lth_pos]
  exact M.theta_bound (M.hr_lo u) (M.hr_hi u)

lemma Th_sub_le {t s : ℝ} (hts : t ≤ s) : M.Th s - M.Th t ≤ M.Lth * (s - t) := by
  rw [← M.integral_theta]
  calc ∫ u in t..s, PathBounds.thetaCRRA M.ρ M.γ (M.r u) ≤ ∫ _u in t..s, M.Lth :=
        intervalIntegral.integral_mono_on hts (M.intervalIntegrable_theta t s)
          intervalIntegrable_const
          (fun u _ => (abs_le.mp (M.theta_bound (M.hr_lo u) (M.hr_hi u))).2)
    _ = M.Lth * (s - t) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma integral_exp_neg_Ioi' {a t : ℝ} (ha : 0 < a) :
    ∫ s in Ioi t, exp (-(a * (s - t))) = 1 / a := by
  rw [← setIntegral_Ioi_shift, ← integral_Ici_eq_integral_Ioi]
  simp only [add_sub_cancel_left]
  exact integral_Ici_exp_neg ha

section Tail

variable {M}

/-- `m_r(t) ≤ L_θ`. -/
lemma mr_le (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) : M.mr t ≤ M.Lth := by
  rw [M.mr_eq]
  have hI := integrableOn_exp_Th htail ht
  have hge : 1 / M.Lth ≤ ∫ s in Ioi t, exp (-(M.Th s - M.Th t)) := by
    rw [← integral_exp_neg_Ioi' M.Lth_pos (t := t)]
    refine setIntegral_mono_on ?_ hI measurableSet_Ioi (fun s hs => ?_)
    · rw [← integrableOn_Ioi_shift]
      have := (integrableOn_Ici_exp_neg M.Lth_pos).mono_set Ioi_subset_Ici_self
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
      simp only [add_sub_cancel_left]
    · exact exp_le_exp.mpr (by linarith [M.Th_sub_le (le_of_lt hs)])
  have hpos : 0 < 1 / M.Lth := by have := M.Lth_pos; positivity
  calc (∫ s in Ioi t, exp (-(M.Th s - M.Th t)))⁻¹ ≤ (1 / M.Lth)⁻¹ :=
        inv_anti₀ hpos hge
    _ = M.Lth := by rw [one_div, inv_inv]

end Tail

/-! ## Wealth of a household and the budget from a date -/

lemma pw_eq (c : ℝ → IState × Path → ℝ) (σ : ℝ) (p : IState × Path) :
    M.pw c σ p = exp (M.R σ) *
      (p.1.1 + ∫ τ in (0:ℝ)..σ, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p)) := by
  unfold pw wealth sec
  simp only [Dt0_eq]

lemma intervalIntegrable_ey (j : Bool) (ω : Path) (u w : ℝ) :
    IntervalIntegrable (fun τ => exp (-M.R τ) * M.y (state j τ ω)) volume u w := by
  have := M.intervalIntegrable_ey_t 0 j ω u w
  simpa only [Dt0_eq] using this

/-- **Wealth after a date.** `e^{-R(t,S)} a(S) = a(t) + ∫_t^S e^{-R(t,s)} (y - c)`. -/
lemma pw_split {c : ℝ → IState × Path → ℝ} {p : IState × Path} {t S : ℝ} (ht : 0 ≤ t)
    (hS : 0 ≤ S) (hI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ) :
    exp (-(M.R S - M.R t)) * M.pw c S p = M.pw c t p +
      ∫ s in t..S, exp (-(M.R s - M.R t)) * (M.y (state p.1.2 s p.2) - c s p) := by
  have hcE : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => exp (-M.R s) * c s p) volume 0 σ :=
    fun σ hσ => (hI σ hσ).continuousOn_mul M.continuous_R.neg.rexp.continuousOn
  have hint : ∀ σ, 0 ≤ σ → IntervalIntegrable
      (fun s => exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p)) volume 0 σ := by
    intro σ hσ
    have := (M.intervalIntegrable_ey p.1.2 p.2 0 σ).sub (hcE σ hσ)
    refine this.congr (fun s _ => ?_)
    ring
  rw [M.pw_eq, M.pw_eq]
  have e1 : ∫ s in t..S, exp (-(M.R s - M.R t)) * (M.y (state p.1.2 s p.2) - c s p) =
      exp (M.R t) * ∫ s in t..S, exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [show -(M.R s - M.R t) = M.R t + -M.R s by ring, exp_add]; ring
  rw [e1, ← intervalIntegral.integral_interval_sub_left (hint S hS) (hint t ht)]
  rw [show -(M.R S - M.R t) = M.R t + -M.R S by ring, exp_add]
  have : exp (-M.R S) * exp (M.R S) = 1 := by rw [← exp_add]; simp
  linear_combination (exp (M.R t) * (p.1.1 +
    ∫ τ in (0:ℝ)..S, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p))) * this

/-- Present value at `t` of the income of household `p` after `t`. -/
noncomputable def pvInc (t : ℝ) (p : IState × Path) : ℝ :=
  ∫ s in Ioi t, exp (-(M.R s - M.R t)) * M.y (state p.1.2 s p.2)

section Tail

variable {M}

lemma integrableOn_pvInc (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) (p : IState × Path) :
    IntegrableOn (fun s => exp (-(M.R s - M.R t)) * M.y (state p.1.2 s p.2)) (Ioi t) := by
  refine Integrable.mul_bdd (c := M.y true) (integrableOn_exp_R htail ht)
    (((measurable_from_top (f := M.y)).comp
      (measurable_state_time p.1.2 p.2)).aestronglyMeasurable) ?_
  exact ae_of_all _ fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _

lemma pvInc_nonneg (t : ℝ) (p : IState × Path) : 0 ≤ M.pvInc t p :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => mul_nonneg (exp_pos _).le (M.y_nonneg _)

/-- **The budget from date `t`.** If wealth stays above the limit at all dates, consumption after
`t` discounted to `t` is at most wealth at `t` plus the present value of income after `t`. -/
theorem budget_from (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) {c : ℝ → IState × Path → ℝ}
    {p : IState × Path} (hc0 : ∀ s, 0 ≤ c s p)
    (hI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ)
    (hw : ∀ σ, 0 ≤ σ → M.abar ≤ M.pw c σ p) :
    IntegrableOn (fun s => exp (-(M.R s - M.R t)) * c s p) (Ioi t) ∧
      ∫ s in Ioi t, exp (-(M.R s - M.R t)) * c s p ≤ M.pw c t p + M.pvInc t p := by
  have hyI := integrableOn_pvInc htail ht p
  have hcE : ∀ S, t ≤ S → IntervalIntegrable (fun s => exp (-(M.R s - M.R t)) * c s p)
      volume t S :=
    fun S hS => ((hI t ht.1).symm.trans (hI S (le_trans ht.1 hS))).continuousOn_mul
      ((M.continuous_R.sub continuous_const).neg.rexp.continuousOn)
  have hyE : ∀ u w, IntervalIntegrable
      (fun s => exp (-(M.R s - M.R t)) * M.y (state p.1.2 s p.2)) volume u w := by
    intro u w
    have := (M.intervalIntegrable_ey p.1.2 p.2 u w).const_mul (exp (M.R t))
    refine this.congr (fun s _ => ?_)
    show exp (M.R t) * (exp (-M.R s) * M.y (state p.1.2 s p.2)) =
      exp (-(M.R s - M.R t)) * M.y (state p.1.2 s p.2)
    rw [show -(M.R s - M.R t) = M.R t + -M.R s by ring, exp_add]; ring
  -- the bound on `[t, S]`
  have hS : ∀ S, t ≤ S → ∫ s in t..S, exp (-(M.R s - M.R t)) * c s p ≤
      M.pw c t p + M.pvInc t p + (-M.abar) * exp (-(M.R S - M.R t)) := by
    intro S hS
    have hsplit := M.pw_split (c := c) (p := p) (t := t) (S := S) ht.1 (le_trans ht.1 hS) hI
    rw [show (fun s => exp (-(M.R s - M.R t)) * (M.y (state p.1.2 s p.2) - c s p)) =
      fun s => exp (-(M.R s - M.R t)) * M.y (state p.1.2 s p.2) -
        exp (-(M.R s - M.R t)) * c s p by funext s; ring,
      intervalIntegral.integral_sub (hyE t S) (hcE S hS)] at hsplit
    have hy : ∫ s in t..S, exp (-(M.R s - M.R t)) * M.y (state p.1.2 s p.2) ≤ M.pvInc t p := by
      rw [intervalIntegral.integral_of_le hS]
      exact setIntegral_mono_set hyI
        (ae_of_all _ fun s => mul_nonneg (exp_pos _).le (M.y_nonneg _))
        (ae_of_all _ fun s hs => Ioc_subset_Ioi_self hs)
    have hwS := hw S (le_trans ht.1 hS)
    have he := exp_pos (-(M.R S - M.R t))
    nlinarith [mul_le_mul_of_nonneg_left hwS he.le]
  have hlim := tendsto_exp_neg_R htail t
  have hb : Tendsto (fun n : ℕ => t + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ t tendsto_natCast_atTop_atTop
  have hint : IntegrableOn (fun s => exp (-(M.R s - M.R t)) * c s p) (Ioi t) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (M.pw c t p + M.pvInc t p + (-M.abar) * exp (M.rhat * M.T + M.rhat * M.T)) t
      (fun i : ℕ => (hcE (t + i) (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])).1) hb ?_
    filter_upwards with i
    have hti : t ≤ t + (i : ℝ) := by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have e : ∫ s in t..t + (i : ℝ), ‖exp (-(M.R s - M.R t)) * c s p‖ =
        ∫ s in t..t + (i : ℝ), exp (-(M.R s - M.R t)) * c s p := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [Real.norm_eq_abs]
      exact abs_of_nonneg (mul_nonneg (exp_pos _).le (hc0 s))
    rw [e]
    refine le_trans (hS _ hti) ?_
    have hb : exp (-(M.R (t + i) - M.R t)) ≤ exp (M.rhat * M.T + M.rhat * M.T) := by
      refine exp_le_exp.mpr ?_
      have h1 := M.neg_R_le M.T M.hT.le
      have h2 := M.R_le M.T M.hT.le
      rcases le_total (t + i) M.T with h | h
      · have := M.R_lip (t + i) t
        have h3 : |t + ↑i - t| ≤ M.T := by
          rw [show t + (i : ℝ) - t = i by ring, abs_of_nonneg (Nat.cast_nonneg i)]; linarith [ht.1]
        have := mul_le_mul_of_nonneg_left h3 M.rhat_nonneg
        have := neg_abs_le (M.R (t + ↑i) - M.R t)
        nlinarith [M.rhat_nonneg, M.hT]
      · rw [M.R_tail htail h]
        have := M.R_lip M.T t
        have h3 : |M.T - t| ≤ M.T := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
        have := mul_le_mul_of_nonneg_left h3 M.rhat_nonneg
        have := neg_abs_le (M.R M.T - M.R t)
        have : 0 ≤ M.rinf * (t + ↑i - M.T) := mul_nonneg M.hrinf.le (by linarith)
        nlinarith [M.rhat_nonneg, M.hT]
    have ha := M.habar
    nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : (0:ℝ) ≤ -M.abar)]
  refine ⟨hint, ?_⟩
  have hconv := intervalIntegral_tendsto_integral_Ioi t hint tendsto_id
  have h2 : Tendsto (fun S => M.pw c t p + M.pvInc t p + (-M.abar) * exp (-(M.R S - M.R t)))
      atTop (𝓝 (M.pw c t p + M.pvInc t p + (-M.abar) * 0)) :=
    (hlim.const_mul (-M.abar)).const_add (M.pw c t p + M.pvInc t p)
  rw [mul_zero, add_zero] at h2
  refine le_of_tendsto_of_tendsto hconv h2 ?_
  filter_upwards [eventually_ge_atTop t] with S h
  exact hS S h

end Tail

/-! ## Human wealth and the Markov property at a date -/

/-- The present value at `t` of income after `t` of a household in state `j` at `t`, along the
holding times `ω` after `t`. -/
noncomputable def pvIncAfter (t : ℝ) (j : Bool) (ω : Path) : ℝ :=
  ∫ u in Ioi (0:ℝ), exp (-(M.R (t + u) - M.R t)) * M.y (state j u ω)

/-- **Human wealth** `H_{j,r}(t)`: the expected present value at `t` of income after `t`, for a
household in state `j` at `t`. -/
noncomputable def Hum (j : Bool) (t : ℝ) : ℝ := ∫ ω, M.pvIncAfter t j ω ∂(M.P j)

lemma measurable_state_pop (t : ℝ) : Measurable fun p : IState × Path => state p.1.2 t p.2 :=
  measurable_bool_dep (f := fun b (p : IState × Path) => state b t p.2) measurable_fst.snd
    (fun b => (measurable_state_path b t).comp measurable_snd)

lemma measurable_pvIncAfter (j : Bool) :
    Measurable fun q : ℝ × Path => M.pvIncAfter q.1 j q.2 := by
  have hf : StronglyMeasurable (Function.uncurry fun (q : ℝ × Path) (u : ℝ) =>
      exp (-(M.R (q.1 + u) - M.R q.1)) * M.y (state j u q.2)) := by
    refine Measurable.stronglyMeasurable ?_
    refine (Measurable.exp (Measurable.neg ?_)).mul ?_
    · exact (M.continuous_R.measurable.comp (measurable_fst.fst.add measurable_snd)).sub
        (M.continuous_R.measurable.comp measurable_fst.fst)
    · exact (measurable_from_top (f := M.y)).comp
        (measurable_state_comp j measurable_snd measurable_fst.snd)
  exact (hf.integral_prod_right (ν := volume.restrict (Ioi (0:ℝ)))).measurable

lemma measurable_Hum (j : Bool) : Measurable fun t => M.Hum j t := by
  have hf : StronglyMeasurable (Function.uncurry fun (t : ℝ) (ω : Path) => M.pvIncAfter t j ω) :=
    (M.measurable_pvIncAfter j).stronglyMeasurable
  exact (hf.integral_prod_right (ν := M.P j)).measurable

lemma measurable_Hum_pop :
    Measurable fun q : ℝ × (IState × Path) => M.Hum (state q.2.1.2 q.1 q.2.2) q.1 := by
  have hst : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
      measurable_snd.fst.snd
      (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
  exact measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => M.Hum b q.1) hst
    (fun b => (M.measurable_Hum b).comp measurable_fst)

lemma measurable_pvInc (t : ℝ) : Measurable (M.pvInc t) := by
  have hf : StronglyMeasurable (Function.uncurry fun (p : IState × Path) (s : ℝ) =>
      exp (-(M.R s - M.R t)) * M.y (state p.1.2 s p.2)) := by
    refine Measurable.stronglyMeasurable ?_
    refine (Measurable.exp (Measurable.neg ?_)).mul ?_
    · exact (M.continuous_R.measurable.comp measurable_snd).sub measurable_const
    · have hst : Measurable fun q : (IState × Path) × ℝ => state q.1.1.2 q.2 q.1.2 :=
        measurable_bool_dep (f := fun b (q : (IState × Path) × ℝ) => state b q.2 q.1.2)
          measurable_fst.fst.snd
          (fun b => measurable_state_comp b measurable_snd measurable_fst.snd)
      exact (measurable_from_top (f := M.y)).comp hst
  exact (hf.integral_prod_right (ν := volume.restrict (Ioi t))).measurable

/-- Along a path of the canonical space, income after `t` is that of the chain started at `t` in
the state at `t`, along the holding times after `t`. -/
lemma pvInc_eq_after {t : ℝ} (ht : 0 ≤ t) (x : IState) {ω : Path} (hω : Nice ω) :
    M.pvInc t (x, ω) = M.pvIncAfter t (state x.2 t ω) (shift t ω) := by
  unfold pvInc pvIncAfter
  rw [← setIntegral_Ioi_shift]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  simp only
  rw [state_shift hω ht x.2 (le_of_lt hu)]

/-- The present value of a unit stream after `t`. -/
noncomputable def pvUnitM (t : ℝ) : ℝ := ∫ s in Ioi t, exp (-(M.R s - M.R t))

lemma pvUnitM_nonneg (t : ℝ) : 0 ≤ M.pvUnitM t :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le

section Tail

variable {M}

lemma pvInc_le (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) (p : IState × Path) :
    M.pvInc t p ≤ M.y true * M.pvUnitM t := by
  unfold pvInc pvUnitM
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_pvInc htail ht p)
    ((integrableOn_exp_R htail ht).const_mul _) measurableSet_Ioi (fun s _ => ?_)
  rw [mul_comm (M.y true)]
  exact mul_le_mul_of_nonneg_left (M.y_le _) (exp_pos _).le

lemma pvIncAfter_nonneg (t : ℝ) (j : Bool) (ω : Path) : 0 ≤ M.pvIncAfter t j ω :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (exp_pos _).le (M.y_nonneg _)

lemma pvIncAfter_le (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) (j : Bool) (ω : Path) :
    M.pvIncAfter t j ω ≤ M.y true * M.pvUnitM t := by
  unfold pvIncAfter pvUnitM
  rw [← setIntegral_Ioi_shift (fun s => exp (-(M.R s - M.R t))), ← integral_const_mul]
  have hI : IntegrableOn (fun u => exp (-(M.R (t + u) - M.R t))) (Ioi 0) :=
    integrableOn_Ioi_shift.mpr (integrableOn_exp_R htail ht)
  refine setIntegral_mono_on ?_ (hI.const_mul _) measurableSet_Ioi (fun u _ => ?_)
  · refine Integrable.mul_bdd (c := M.y true) hI
      (((measurable_from_top (f := M.y)).comp
        (measurable_state_time j ω)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _
  · rw [mul_comm (M.y true)]
    exact mul_le_mul_of_nonneg_left (M.y_le _) (exp_pos _).le

lemma Hum_nonneg (j : Bool) (t : ℝ) : 0 ≤ M.Hum j t :=
  integral_nonneg fun ω => M.pvIncAfter_nonneg t j ω

lemma Hum_le (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) (j : Bool) :
    M.Hum j t ≤ M.y true * M.pvUnitM t := by
  unfold Hum
  calc ∫ ω, M.pvIncAfter t j ω ∂(M.P j) ≤ ∫ _ω, M.y true * M.pvUnitM t ∂(M.P j) :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => M.pvIncAfter_nonneg t j ω)
          (integrable_const _) (ae_of_all _ fun ω => pvIncAfter_le htail ht j ω)
    _ = M.y true * M.pvUnitM t := by simp

end Tail

lemma measurable_pvIncAfter_at (t : ℝ) (j : Bool) : Measurable (M.pvIncAfter t j) := by
  have := (M.measurable_pvIncAfter j).comp (measurable_const.prodMk measurable_id (f := fun _ : Path => t))
  simpa only [Function.comp_def, id] using this

section Tail

variable {M}

/-- **The Markov property at a date, for income.** For a bounded weight `G` that depends on the
household only through its initial state and its history up to `t`,
`E[G · ∫_t^∞ e^{-R(t,s)} y(s) ds] = E[G · H_{j(t),r}(t)]`. -/
theorem markov_pvInc (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {t : ℝ}
    (ht : t ∈ Icc 0 M.T) {G : IState × Path → ℝ} (hGm : Measurable G) {C : ℝ}
    (hGb : ∀ p, |G p| ≤ C)
    (hGad : ∀ x ω ω', Nice ω → Nice ω' → SameHist t ω ω' → G (x, ω) = G (x, ω')) :
    ∫ p, G p * M.pvInc t p ∂(M.popP ν) =
      ∫ p, G p * M.Hum (state p.1.2 t p.2) t ∂(M.popP ν) := by
  obtain ⟨K, hK⟩ : ∃ K, K = M.y true * M.pvUnitM t := ⟨_, rfl⟩
  have hbound : ∀ (f : IState × Path → ℝ), (∀ p, 0 ≤ f p ∧ f p ≤ K) →
      ∀ p, ‖G p * f p‖ ≤ C * K := by
    intro f hf p
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf p).1]
    exact mul_le_mul (hGb p) (hf p).2 (hf p).1 (le_trans (abs_nonneg _) (hGb p))
  have hHm : Measurable fun p : IState × Path => M.Hum (state p.1.2 t p.2) t :=
    measurable_bool_dep (f := fun b (_ : IState × Path) => M.Hum b t) (measurable_state_pop t)
      (fun _ => measurable_const)
  have hb1 : ∀ p, 0 ≤ M.pvInc t p ∧ M.pvInc t p ≤ K :=
    fun p => ⟨M.pvInc_nonneg t p, hK ▸ pvInc_le htail ht p⟩
  have hb2 : ∀ p : IState × Path, 0 ≤ M.Hum (state p.1.2 t p.2) t ∧
      M.Hum (state p.1.2 t p.2) t ≤ K :=
    fun p => ⟨M.Hum_nonneg _ t, hK ▸ Hum_le htail ht _⟩
  have hint1 : Integrable (fun p => G p * M.pvInc t p) (M.popP ν) :=
    Integrable.of_bound (hGm.mul (M.measurable_pvInc t)).aestronglyMeasurable (C * K)
      (ae_of_all _ (hbound _ hb1))
  have hint2 : Integrable (fun p => G p * M.Hum (state p.1.2 t p.2) t) (M.popP ν) :=
    Integrable.of_bound (hGm.mul hHm).aestronglyMeasurable (C * K)
      (ae_of_all _ (hbound _ hb2))
  unfold popP
  rw [Measure.integral_compProd hint1, Measure.integral_compProd hint2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [initKer_apply]
  -- the Markov property along the holding times of household `x`
  obtain ⟨F, hF⟩ : ∃ F : Path × Path → ℝ,
      F = fun q => G (x, q.1) * M.pvIncAfter t (state x.2 t q.1) q.2 := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    have hG1 : Measurable fun q : Path × Path => G (x, q.1) :=
      hGm.comp (measurable_const.prodMk measurable_fst)
    refine hG1.mul ?_
    exact measurable_bool_dep (f := fun b (q : Path × Path) => M.pvIncAfter t b q.2)
      ((measurable_state_path x.2 t).comp measurable_fst)
      (fun b => (M.measurable_pvIncAfter_at t b).comp measurable_snd)
  have hhist : ∀ ω ω', Nice ω → Nice ω' → F (glue t ω ω', ω') = F (ω, ω') := by
    intro ω ω' hn hn'
    rw [hF]
    show G (x, glue t ω ω') * M.pvIncAfter t (state x.2 t (glue t ω ω')) ω' =
      G (x, ω) * M.pvIncAfter t (state x.2 t ω) ω'
    rw [state_glue_of_le hn ht.1 hn' x.2 ⟨ht.1, le_rfl⟩,
      hGad x _ _ (nice_glue hn ht.1 hn') hn (sameHist_glue hn ht.1 hn')]
  have hFb : ∀ ω, ‖F (ω, shift t ω)‖ ≤ C * K := by
    intro ω
    rw [hF]
    exact hbound (fun q => M.pvIncAfter t (state x.2 t q.2) (shift t q.2))
      (fun q => ⟨M.pvIncAfter_nonneg _ _ _, hK ▸ pvIncAfter_le htail ht _ _⟩) (x, ω)
  have hFshift : Integrable (fun ω => F (ω, shift t ω)) (M.P x.2) :=
    Integrable.of_bound (hFm.comp (measurable_id.prodMk (measurable_shift t))).aestronglyMeasurable
      (C * K) (ae_of_all _ hFb)
  have key := M.markov_shift_integral x.2 ht.1 hhist hFshift
  have e1 : ∫ ω, G (x, ω) * M.pvInc t (x, ω) ∂(M.P x.2) = ∫ ω, F (ω, shift t ω) ∂(M.P x.2) := by
    refine integral_congr_ae ?_
    filter_upwards [M.ae_nice x.2] with ω hn
    rw [hF, M.pvInc_eq_after ht.1 x hn]
  rw [e1, key]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  rw [hF]
  show ∫ ω', G (x, ω) * M.pvIncAfter t (state x.2 t ω) ω' ∂(M.P (state x.2 t ω)) =
    G (x, ω) * M.Hum (state x.2 t ω) t
  rw [integral_const_mul]
  rfl

end Tail

end Model

end MFG.Household
