import MFGExistence.Conditions

/-!
# Bounds on the propensity and human wealth along a rate path

The proofs of Theorems 5 and 8 (Appendix B, "Proofs of the Theorems" and "Proofs for an
Elasticity of at Least One") use two facts about a rate path `r` in the band `𝒦(r̲, r̄)`,
extended by `r∞` after `T`:

* the propensity `m_r(t)` of equation (3) lies between the propensities `m(r̲;t)` and
  `m(r̄;t)` of the constant paths, in the order set by the monotonicity of `θ`;
* human wealth is at most `y₂ P(r̲;t)`, because the present value of every income path with
  `0 ≤ y ≤ y₂` is.

This file defines the cumulative return `R(t,s)`, the propensity `m_r(t)`, the present value of
an income path and human wealth as an expectation over income paths, and proves both facts
(`mpc_bounds_of_one_le_gamma`, `mpc_bounds_of_gamma_le_one`, `pvIncome_le`, `humanWealth_le`).
All integrals over `(t, ∞)` are stated on `Set.Ioi t`, and their integrands are proved
integrable there.

It then combines the facts with `theorem5_pointwise` and `theorem8_pointwise`, so that the only
inputs left are the household bounds of Lemmas 7 and 20: `theorem5_along_path` and
`theorem8_along_path` at a date, `theorem5_maps_band` and `theorem8_maps_band` at almost every
date of `[0,T]`, and the same chain for the conditions of Corollaries 6 and 9
(`corollary6_maps_band`, `corollary9_maps_band`).

A rate path is a function `r : ℝ → ℝ` (`InBand`); `MFGExistence/BandCompact.lean` shows that
every element of the band `𝒦 ⊆ L∞(0,T)`, extended by `r∞` after `T`, is one (`inBand_extend`).
-/

namespace MFG

namespace PathBounds

open Real Set MeasureTheory Filter Topology

/-! ### Discounting along a rate -/

/-- A rate `g` on `[t, ∞)` that is bounded by `L` almost everywhere on `[t, T]` and equals the
constant `c > 0` after `T`. Both `θ ∘ r` and `r` are such rates for a path `r` in the band. -/
structure GoodRate (g : ℝ → ℝ) (t T c L : ℝ) : Prop where
  measurable : Measurable g
  le : t ≤ T
  bound : ∀ᵐ s ∂volume, s ∈ Icc t T → |g s| ≤ L
  nonneg : 0 ≤ L
  tail : ∀ s, T < s → g s = c
  pos : 0 < c

variable {g g' : ℝ → ℝ} {t T c c' L L' : ℝ}

lemma GoodRate.integrableOn_Icc (hg : GoodRate g t T c L) (S : ℝ) :
    IntegrableOn g (Icc t S) := by
  refine Measure.integrableOn_of_bounded (M := max L |c|) (by simp)
    hg.measurable.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hg.bound] with s hs hsI
  rw [Real.norm_eq_abs]
  by_cases hsT : s ≤ T
  · exact le_trans (hs ⟨hsI.1, hsT⟩) (le_max_left _ _)
  · rw [hg.tail s (lt_of_not_ge hsT)]; exact le_max_right _ _

lemma GoodRate.intervalIntegrable (hg : GoodRate g t T c L) {a b : ℝ} (ha : t ≤ a)
    (hb : t ≤ b) : IntervalIntegrable g volume a b := by
  refine ((hg.integrableOn_Icc (max a b)).mono_set ?_).intervalIntegrable
  intro x hx
  rw [mem_uIcc] at hx
  rcases hx with hx | hx
  · exact ⟨le_trans ha hx.1, le_trans hx.2 (le_max_right _ _)⟩
  · exact ⟨le_trans hb hx.1, le_trans hx.2 (le_max_left _ _)⟩

/-- On `[t, T]` the rate integrates to at least `-L (s - t)`. -/
lemma GoodRate.integral_ge (hg : GoodRate g t T c L) {s : ℝ} (hts : t ≤ s) (hsT : s ≤ T) :
    -(L * (s - t)) ≤ ∫ τ in t..s, g τ := by
  have h1 : ∫ τ in t..s, (-L) ≤ ∫ τ in t..s, g τ := by
    refine intervalIntegral.integral_mono_ae_restrict hts intervalIntegrable_const
      (hg.intervalIntegrable le_rfl hts) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hg.bound] with τ hτ hτI
    exact (abs_le.mp (hτ ⟨hτI.1, le_trans hτI.2 hsT⟩)).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- After `T` the rate integrates to `c (s - T)`. -/
lemma GoodRate.integral_tail (hg : GoodRate g t T c L) {s : ℝ} (hTs : T ≤ s) :
    ∫ τ in T..s, g τ = c * (s - T) := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  · refine Eventually.of_forall (fun τ hτ => ?_)
    rw [uIoc_of_le hTs] at hτ
    exact hg.tail τ hτ.1

/-- The discount exponent is at most `L (T - t) - c (s - T)`. -/
lemma GoodRate.neg_integral_le (hg : GoodRate g t T c L) {s : ℝ} (hts : t ≤ s) :
    -∫ τ in t..s, g τ ≤ L * (T - t) - c * (s - T) := by
  rcases le_or_gt s T with hsT | hsT
  · have h1 := hg.integral_ge hts hsT
    have h2 : L * (s - t) ≤ L * (T - t) := mul_le_mul_of_nonneg_left (by linarith) hg.nonneg
    have h3 : 0 ≤ c * (T - s) := mul_nonneg hg.pos.le (by linarith)
    nlinarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable le_rfl hg.le) (hg.intervalIntegrable hg.le hts)
    have h1 := hg.integral_ge (s := T) hg.le le_rfl
    rw [hg.integral_tail hsT.le] at hsplit
    linarith

lemma GoodRate.continuousOn_primitive (hg : GoodRate g t T c L) :
    ContinuousOn (fun s => ∫ τ in t..s, g τ) (Ici t) := by
  intro x hx
  have hx' : t ≤ x := hx
  have hcont : ContinuousOn (fun s => ∫ τ in t..s, g τ) (Icc t (x + 1)) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g)
      (a := t) (b := x + 1) (by
        rw [uIcc_of_le (by linarith)]; exact hg.integrableOn_Icc (x + 1))
    rwa [uIcc_of_le (by linarith)] at h
  have hmem : Icc t (x + 1) ∈ 𝓝[Ici t] x := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  exact (hcont x ⟨hx', by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- The discount factor `exp(-∫_t^s g)` is integrable on `(t, ∞)`. -/
lemma GoodRate.integrableOn_disc (hg : GoodRate g t T c L) :
    IntegrableOn (fun s => exp (-∫ τ in t..s, g τ)) (Ioi t) := by
  have hdom : IntegrableOn (fun s => exp (L * (T - t) + c * T) * exp (-c * s)) (Ioi t) :=
    (exp_neg_integrableOn_Ioi t hg.pos).const_mul _
  refine Integrable.mono' hdom ?_ ?_
  · exact ((continuous_exp.comp_continuousOn hg.continuousOn_primitive.neg).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    apply exp_le_exp.mpr
    have := hg.neg_integral_le (le_of_lt hs)
    linarith

/-- The discounted integral `∫_t^∞ exp(-∫_t^s g)` is positive. -/
lemma GoodRate.disc_pos (hg : GoodRate g t T c L) :
    0 < ∫ s in Ioi t, exp (-∫ τ in t..s, g τ) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun s => (exp_pos _).le) hg.integrableOn_disc]
  have : Function.support (fun s => exp (-∫ τ in t..s, g τ)) = univ := by
    ext s; simp [(exp_pos _).ne']
  rw [this, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- A higher rate discounts more: if `g ≤ g'` almost everywhere after `t`, the discounted
integral of `g'` is at most that of `g`. -/
lemma GoodRate.disc_anti (hg : GoodRate g t T c L) (hg' : GoodRate g' t T c' L')
    (hle : ∀ᵐ s ∂volume, t ≤ s → g s ≤ g' s) :
    ∫ s in Ioi t, exp (-∫ τ in t..s, g' τ) ≤ ∫ s in Ioi t, exp (-∫ τ in t..s, g τ) := by
  refine setIntegral_mono_on hg'.integrableOn_disc hg.integrableOn_disc measurableSet_Ioi
    (fun s hs => ?_)
  apply exp_le_exp.mpr
  have hts : t ≤ s := le_of_lt hs
  have : ∫ τ in t..s, g τ ≤ ∫ τ in t..s, g' τ := by
    refine intervalIntegral.integral_mono_ae_restrict hts
      (hg.intervalIntegrable le_rfl hts) (hg'.intervalIntegrable le_rfl hts) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hle] with τ hτ hτI using hτ hτI.1
  linarith

/-- The step rate: `a` up to `T`, then `c`. -/
lemma goodRate_step {a c t T : ℝ} (hc : 0 < c) (htT : t ≤ T) :
    GoodRate (fun s => if s ≤ T then a else c) t T c |a| where
  measurable := Measurable.ite measurableSet_Iic measurable_const measurable_const
  le := htT
  bound := Eventually.of_forall (fun s hs => by simp [hs.2])
  nonneg := abs_nonneg a
  tail := fun s hs => by simp [not_le.mpr hs]
  pos := hc

/-- The present value `P` of Section 4 in its integral form,
`P(ϱ;t) = ∫_0^{T-t} e^{-ϱ u} du + e^{-ϱ(T-t)}/r∞`, evaluated at the remaining horizon
`τ = T - t`. It equals the closed form `PV` when `ϱ ≠ 0` (`Pint_eq_PV`). -/
noncomputable def Pint (ϱ rinf τ : ℝ) : ℝ := (∫ u in (0:ℝ)..τ, exp (-ϱ * u)) + exp (-ϱ * τ) / rinf

lemma Pint_eq_PV {ϱ rinf τ : ℝ} (hϱ : ϱ ≠ 0) : Pint ϱ rinf τ = PV ϱ rinf τ :=
  (PV_eq_integral hϱ).symm

/-- The discounted integral of a step rate, in closed form. -/
lemma disc_step {a c t T : ℝ} (hc : 0 < c) (htT : t ≤ T) :
    ∫ s in Ioi t, exp (-∫ τ in t..s, (if τ ≤ T then a else c)) = Pint a c (T - t) := by
  have hg := goodRate_step (a := a) hc htT
  have hint := hg.integrableOn_disc
  rw [← Ioc_union_Ioi_eq_Ioi htT, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi htT))]
  have hfirst : ∀ s, t ≤ s → s ≤ T → ∫ τ in t..s, (if τ ≤ T then a else c) = a * (s - t) := by
    intro s hts hsT
    rw [intervalIntegral.integral_congr (g := fun _ => a)]
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    · intro τ hτ
      rw [uIcc_of_le hts] at hτ
      simp [le_trans hτ.2 hsT]
  have h1 : ∫ s in Ioc t T, exp (-∫ τ in t..s, (if τ ≤ T then a else c))
      = ∫ u in (0:ℝ)..(T - t), exp (-a * u) := by
    rw [← intervalIntegral.integral_of_le htT]
    have hc1 : ∀ s ∈ uIcc t T, exp (-∫ τ in t..s, (if τ ≤ T then a else c))
        = exp (-a * (s - t)) := by
      intro s hs
      rw [uIcc_of_le htT] at hs
      rw [hfirst s hs.1 hs.2]; ring_nf
    rw [intervalIntegral.integral_congr hc1,
      intervalIntegral.integral_comp_sub_right (fun u => exp (-a * u)) t, sub_self]
  have h2 : ∫ s in Ioi T, exp (-∫ τ in t..s, (if τ ≤ T then a else c))
      = exp (-a * (T - t)) / c := by
    have hc2 : ∀ s ∈ Ioi T, exp (-∫ τ in t..s, (if τ ≤ T then a else c))
        = exp (-a * (T - t) + c * T) * exp (-c * s) := by
      intro s hs
      have hTs : T ≤ s := le_of_lt hs
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable le_rfl htT) (hg.intervalIntegrable htT (le_trans htT hTs)),
        hfirst T htT le_rfl, hg.integral_tail hTs, ← exp_add]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hc2, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -c < 0)]
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    rw [← exp_add]
    ring_nf
  rw [h1, h2]
  rfl

/-! ### The objects of the paper -/

/-- The function `θ(x) = (ρ - (1-γ) x)/γ` of equation (3). -/
noncomputable def thetaCRRA (ρ γ x : ℝ) : ℝ := (ρ - (1 - γ) * x) / γ

lemma thetaCRRA_eq_theta {ρ γ : ℝ} (hγ : 0 < γ) : thetaCRRA ρ γ = theta ρ ((1 - γ) / γ) := by
  funext x; unfold thetaCRRA; rw [theta_eq_crra hγ]

lemma continuous_thetaCRRA (ρ γ : ℝ) : Continuous (thetaCRRA ρ γ) := by
  unfold thetaCRRA; fun_prop

/-- With `γ ≥ 1`, `θ` is nondecreasing. -/
lemma monotone_thetaCRRA {ρ γ : ℝ} (hγ : 1 ≤ γ) : Monotone (thetaCRRA ρ γ) := by
  intro x y hxy
  unfold thetaCRRA
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith

/-- With `γ ≤ 1`, `θ` is nonincreasing. -/
lemma antitone_thetaCRRA {ρ γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1) : Antitone (thetaCRRA ρ γ) := by
  intro x y hxy
  unfold thetaCRRA
  apply div_le_div_of_nonneg_right _ hγ0.le
  nlinarith

/-- `θ(r∞) > 0` under Assumption 1 (`γ > 0` and `0 < r∞ < ρ`). -/
lemma thetaCRRA_pos {ρ γ rinf : ℝ} (hγ : 0 < γ) (hrinf : 0 < rinf) (hrinfρ : rinf < ρ) :
    0 < thetaCRRA ρ γ rinf := by
  unfold thetaCRRA
  apply div_pos _ hγ
  nlinarith [mul_pos hγ hrinf]

/-- A rate path in the band `𝒦(r̲, r̄)`: a measurable `r` with `r̲ ≤ r ≤ r̄` almost everywhere
on `[0,T]`, extended by `r∞` after `T`. Values before `0` play no role. -/
structure InBand (r : ℝ → ℝ) (lr hr rinf T : ℝ) : Prop where
  measurable : Measurable r
  band : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), lr ≤ r s ∧ r s ≤ hr
  tail : ∀ s, T < s → r s = rinf

/-- The constant rate `ϱ` on `[0,T]`, followed by `r∞`. -/
noncomputable def constPath (ϱ rinf T : ℝ) (s : ℝ) : ℝ := if s ≤ T then ϱ else rinf

/-- The cumulative return `R(t,s) = ∫_t^s r`. -/
noncomputable def cumRet (r : ℝ → ℝ) (t s : ℝ) : ℝ := ∫ τ in t..s, r τ

/-- The propensity of equation (3),
`m_r(t) = (∫_t^∞ exp(-∫_t^s θ(r(τ)) dτ) ds)⁻¹`. -/
noncomputable def mpc (θ r : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Ioi t, exp (-∫ τ in t..s, θ (r τ)))⁻¹

/-- `m(ϱ;t)`: the propensity (3) for the constant rate `ϱ` on `[t,T]`, followed by `r∞`. -/
noncomputable def mRate (θ : ℝ → ℝ) (ϱ rinf T t : ℝ) : ℝ := mpc θ (constPath ϱ rinf T) t

/-- The present value of a unit income stream along `r`, `∫_t^∞ e^{-R(t,s)} ds`. -/
noncomputable def pvUnit (r : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioi t, exp (-cumRet r t s)

/-- The present value of an income path `y` along `r`, `∫_t^∞ e^{-R(t,s)} y(s) ds`. -/
noncomputable def pvIncome (r y : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioi t, exp (-cumRet r t s) * y s

/-- Human wealth, the expected present value of income: `y ω` is the income path of household
`ω` and `μ` the probability measure over households (or, for `H_{j,r}(t)`, the conditional
law given `j(t) = j`). -/
noncomputable def humanWealth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℝ → ℝ)
    (y : Ω → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, pvIncome r (y ω) t ∂μ

variable {r : ℝ → ℝ} {lr hr rinf ϱ : ℝ}

lemma InBand.ae_band (hb : InBand r lr hr rinf T) :
    ∀ᵐ s ∂volume, s ∈ Icc 0 T → lr ≤ r s ∧ r s ≤ hr :=
  (ae_restrict_iff' measurableSet_Icc).mp hb.band

lemma abs_le_of_between {a x b : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : |x| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩

/-- A path in the band is a good rate after any date `t ∈ [0,T]`. -/
lemma InBand.goodRate (hb : InBand r lr hr rinf T) (hrinf : 0 < rinf) (ht : t ∈ Icc 0 T) :
    GoodRate r t T rinf (|lr| + |hr|) where
  measurable := hb.measurable
  le := ht.2
  bound := by
    filter_upwards [hb.ae_band] with s hs hsI
    obtain ⟨h1, h2⟩ := hs ⟨le_trans ht.1 hsI.1, hsI.2⟩
    exact abs_le_of_between h1 h2
  nonneg := by positivity
  tail := hb.tail
  pos := hrinf

/-- So is `θ ∘ r`, for a continuous `θ` bounded on `[r̲, r̄]` with `θ(r∞) > 0`. -/
lemma InBand.goodRate_comp {θ : ℝ → ℝ} (hb : InBand r lr hr rinf T) (hθc : Continuous θ)
    (hθb : ∀ x, lr ≤ x → x ≤ hr → |θ x| ≤ L) (hL : 0 ≤ L) (hθinf : 0 < θ rinf)
    (ht : t ∈ Icc 0 T) : GoodRate (fun s => θ (r s)) t T (θ rinf) L where
  measurable := hθc.measurable.comp hb.measurable
  le := ht.2
  bound := by
    filter_upwards [hb.ae_band] with s hs hsI
    obtain ⟨h1, h2⟩ := hs ⟨le_trans ht.1 hsI.1, hsI.2⟩
    exact hθb _ h1 h2
  nonneg := hL
  tail := fun s hs => by simp only [hb.tail s hs]
  pos := hθinf

lemma comp_constPath (θ : ℝ → ℝ) (ϱ rinf T : ℝ) :
    (fun s => θ (constPath ϱ rinf T s)) = fun s => if s ≤ T then θ ϱ else θ rinf := by
  funext s; unfold constPath; split_ifs <;> rfl

/-- `m(ϱ;t)` is the reciprocal of `P` evaluated at the rates `θ(ϱ)` and `θ(r∞)`. -/
lemma mRate_eq_inv_Pint {θ : ℝ → ℝ} (hθinf : 0 < θ rinf) (htT : t ≤ T) :
    mRate θ ϱ rinf T t = (Pint (θ ϱ) (θ rinf) (T - t))⁻¹ := by
  unfold mRate mpc
  rw [comp_constPath]
  exact congrArg _ (disc_step hθinf htT)

/-- When `θ(ϱ) ≠ 0`, `m(ϱ;t)` is the closed form `mConst` of `Conditions.lean`. -/
lemma mRate_eq_mConst {θ : ℝ → ℝ} (hθinf : 0 < θ rinf) (hθϱ : θ ϱ ≠ 0) (htT : t ≤ T) :
    mRate θ ϱ rinf T t = mConst (θ ϱ) (θ rinf) (T - t) := by
  rw [mRate_eq_inv_Pint hθinf htT, Pint_eq_PV hθϱ]
  unfold mConst PV
  rw [one_div]

/-- `P(ϱ;t)` is the present value of a unit income stream along the constant path. -/
lemma pvUnit_constPath (hrinf : 0 < rinf) (htT : t ≤ T) :
    pvUnit (constPath ϱ rinf T) t = Pint ϱ rinf (T - t) := by
  unfold pvUnit cumRet constPath
  exact disc_step hrinf htT

/-! ### (i) The propensity along a path in the band -/

section Propensity

variable {θ : ℝ → ℝ}

lemma mpc_pos (hb : InBand r lr hr rinf T) (hθc : Continuous θ)
    (hθb : ∀ x, lr ≤ x → x ≤ hr → |θ x| ≤ L) (hL : 0 ≤ L) (hθinf : 0 < θ rinf)
    (ht : t ∈ Icc 0 T) : 0 < mpc θ r t :=
  inv_pos.mpr (hb.goodRate_comp hθc hθb hL hθinf ht).disc_pos

lemma mRate_le_mpc_of_ae (hG : GoodRate (fun s => θ (r s)) t T (θ rinf) L)
    (hle : ∀ᵐ s ∂volume, s ∈ Icc t T → θ ϱ ≤ θ (r s)) :
    mRate θ ϱ rinf T t ≤ mpc θ r t := by
  have hS := goodRate_step (a := θ ϱ) hG.pos hG.le
  have hle' : ∀ᵐ s ∂volume, t ≤ s → (if s ≤ T then θ ϱ else θ rinf) ≤ θ (r s) := by
    filter_upwards [hle] with s hs hts
    split_ifs with hsT
    · exact hs ⟨hts, hsT⟩
    · exact le_of_eq (hG.tail s (lt_of_not_ge hsT)).symm
  unfold mRate mpc
  rw [comp_constPath]
  exact inv_anti₀ hG.disc_pos (hS.disc_anti hG hle')

lemma mpc_le_mRate_of_ae (hG : GoodRate (fun s => θ (r s)) t T (θ rinf) L)
    (hle : ∀ᵐ s ∂volume, s ∈ Icc t T → θ (r s) ≤ θ ϱ) :
    mpc θ r t ≤ mRate θ ϱ rinf T t := by
  have hS := goodRate_step (a := θ ϱ) hG.pos hG.le
  have hle' : ∀ᵐ s ∂volume, t ≤ s → θ (r s) ≤ (if s ≤ T then θ ϱ else θ rinf) := by
    filter_upwards [hle] with s hs hts
    split_ifs with hsT
    · exact hs ⟨hts, hsT⟩
    · exact le_of_eq (hG.tail s (lt_of_not_ge hsT))
  unfold mRate mpc
  rw [comp_constPath]
  exact inv_anti₀ hS.disc_pos (hG.disc_anti hS hle')

/-- **Bounds on the propensity, `θ` nondecreasing.** For a path in the band,
`m(r̲;t) ≤ m_r(t) ≤ m(r̄;t)`. -/
theorem mpc_bounds_of_monotone (hb : InBand r lr hr rinf T) (hθc : Continuous θ)
    (hθ : Monotone θ) (hθinf : 0 < θ rinf) (ht : t ∈ Icc 0 T) :
    mRate θ lr rinf T t ≤ mpc θ r t ∧ mpc θ r t ≤ mRate θ hr rinf T t := by
  have hG := hb.goodRate_comp hθc (L := |θ lr| + |θ hr|)
    (fun x h1 h2 => abs_le_of_between (hθ h1) (hθ h2)) (by positivity) hθinf ht
  constructor
  · refine mRate_le_mpc_of_ae hG ?_
    filter_upwards [hb.ae_band] with s hs hsI
    exact hθ (hs ⟨le_trans ht.1 hsI.1, hsI.2⟩).1
  · refine mpc_le_mRate_of_ae hG ?_
    filter_upwards [hb.ae_band] with s hs hsI
    exact hθ (hs ⟨le_trans ht.1 hsI.1, hsI.2⟩).2

/-- **Bounds on the propensity, `θ` nonincreasing.** For a path in the band,
`m(r̄;t) ≤ m_r(t) ≤ m(r̲;t)`. -/
theorem mpc_bounds_of_antitone (hb : InBand r lr hr rinf T) (hθc : Continuous θ)
    (hθ : Antitone θ) (hθinf : 0 < θ rinf) (ht : t ∈ Icc 0 T) :
    mRate θ hr rinf T t ≤ mpc θ r t ∧ mpc θ r t ≤ mRate θ lr rinf T t := by
  have hG := hb.goodRate_comp hθc (L := |θ hr| + |θ lr|)
    (fun x h1 h2 => abs_le_of_between (hθ h2) (hθ h1)) (by positivity) hθinf ht
  constructor
  · refine mRate_le_mpc_of_ae hG ?_
    filter_upwards [hb.ae_band] with s hs hsI
    exact hθ (hs ⟨le_trans ht.1 hsI.1, hsI.2⟩).2
  · refine mpc_le_mRate_of_ae hG ?_
    filter_upwards [hb.ae_band] with s hs hsI
    exact hθ (hs ⟨le_trans ht.1 hsI.1, hsI.2⟩).1

end Propensity

variable {ρ γ : ℝ}

/-- **(i), `γ ≥ 1`.** `m(r̲;t) ≤ m_r(t) ≤ m(r̄;t)` for every path in the band and
every `t ∈ [0,T]`. -/
theorem mpc_bounds_of_one_le_gamma (hγ : 1 ≤ γ) (hrinf : 0 < rinf) (hrinfρ : rinf < ρ)
    (hb : InBand r lr hr rinf T) (ht : t ∈ Icc 0 T) :
    mRate (thetaCRRA ρ γ) lr rinf T t ≤ mpc (thetaCRRA ρ γ) r t ∧
      mpc (thetaCRRA ρ γ) r t ≤ mRate (thetaCRRA ρ γ) hr rinf T t :=
  mpc_bounds_of_monotone hb (continuous_thetaCRRA ρ γ) (monotone_thetaCRRA hγ)
    (thetaCRRA_pos (by linarith) hrinf hrinfρ) ht

/-- **(i), `γ ≤ 1`.** `m(r̄;t) ≤ m_r(t) ≤ m(r̲;t)` for every path in the band and
every `t ∈ [0,T]`. -/
theorem mpc_bounds_of_gamma_le_one (hγ0 : 0 < γ) (hγ : γ ≤ 1) (hrinf : 0 < rinf)
    (hrinfρ : rinf < ρ) (hb : InBand r lr hr rinf T) (ht : t ∈ Icc 0 T) :
    mRate (thetaCRRA ρ γ) hr rinf T t ≤ mpc (thetaCRRA ρ γ) r t ∧
      mpc (thetaCRRA ρ γ) r t ≤ mRate (thetaCRRA ρ γ) lr rinf T t :=
  mpc_bounds_of_antitone hb (continuous_thetaCRRA ρ γ) (antitone_thetaCRRA hγ0 hγ)
    (thetaCRRA_pos hγ0 hrinf hrinfρ) ht

/-- The propensity is positive along every path in the band. -/
theorem mpc_crra_pos (hγ0 : 0 < γ) (hrinf : 0 < rinf) (hrinfρ : rinf < ρ)
    (hb : InBand r lr hr rinf T) (ht : t ∈ Icc 0 T) : 0 < mpc (thetaCRRA ρ γ) r t := by
  rcases le_total 1 γ with hγ | hγ
  · exact mpc_pos hb (continuous_thetaCRRA ρ γ)
      (fun x h1 h2 => abs_le_of_between (monotone_thetaCRRA hγ h1) (monotone_thetaCRRA hγ h2))
      (by positivity) (thetaCRRA_pos hγ0 hrinf hrinfρ) ht
  · exact mpc_pos hb (continuous_thetaCRRA ρ γ)
      (fun x h1 h2 => abs_le_of_between (antitone_thetaCRRA hγ0 hγ h2)
        (antitone_thetaCRRA hγ0 hγ h1))
      (by positivity) (thetaCRRA_pos hγ0 hrinf hrinfρ) ht

/-- With logarithmic utility the propensity is `ρ` along every path. -/
theorem mpc_log (hρ : 0 < ρ) (htT : t ≤ T) : mpc (thetaCRRA ρ 1) r t = ρ := by
  have hθ : (fun s => thetaCRRA ρ 1 (r s)) = fun s => if s ≤ T then ρ else ρ := by
    funext s; unfold thetaCRRA; split_ifs <;> ring
  unfold mpc
  rw [hθ, disc_step hρ htT, Pint_eq_PV hρ.ne']
  unfold PV
  field_simp
  ring

/-! ### (ii) Present values and human wealth -/

lemma integrableOn_pvUnit (hb : InBand r lr hr rinf T) (hrinf : 0 < rinf) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => exp (-cumRet r t s)) (Ioi t) :=
  (hb.goodRate hrinf ht).integrableOn_disc

lemma integrableOn_pvIncome {y : ℝ → ℝ} {y2 : ℝ} (hb : InBand r lr hr rinf T)
    (hrinf : 0 < rinf) (ht : t ∈ Icc 0 T) (hymeas : Measurable y)
    (hy : ∀ s, t < s → 0 ≤ y s ∧ y s ≤ y2) :
    IntegrableOn (fun s => exp (-cumRet r t s) * y s) (Ioi t) := by
  refine Integrable.mul_bdd (c := y2) (integrableOn_pvUnit hb hrinf ht)
    hymeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun s hs => ?_)
  obtain ⟨h0, h2⟩ := hy s hs
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h2

/-- Human wealth falls with the rate path: `∫_t^∞ e^{-R(t,s)} ds ≤ P(r̲;t)`. -/
theorem pvUnit_le (hb : InBand r lr hr rinf T) (hrinf : 0 < rinf) (ht : t ∈ Icc 0 T) :
    pvUnit r t ≤ Pint lr rinf (T - t) := by
  rw [← pvUnit_constPath hrinf ht.2]
  have hG := hb.goodRate hrinf ht
  have hS := goodRate_step (a := lr) hrinf ht.2
  have hle : ∀ᵐ s ∂volume, t ≤ s → (if s ≤ T then lr else rinf) ≤ r s := by
    filter_upwards [hb.ae_band] with s hs hts
    split_ifs with hsT
    · exact (hs ⟨le_trans ht.1 hts, hsT⟩).1
    · exact le_of_eq (hb.tail s (lt_of_not_ge hsT)).symm
  unfold pvUnit cumRet constPath
  exact hS.disc_anti hG hle

lemma pvIncome_nonneg {y : ℝ → ℝ} (hy : ∀ s, t < s → 0 ≤ y s) : 0 ≤ pvIncome r y t :=
  setIntegral_nonneg measurableSet_Ioi (fun s hs => mul_nonneg (exp_pos _).le (hy s hs))

/-- **(ii).** For an income path with `0 ≤ y ≤ y₂`,
`∫_t^∞ e^{-R(t,s)} y(s) ds ≤ y₂ P(r̲;t)`. -/
theorem pvIncome_le {y : ℝ → ℝ} {y2 : ℝ} (hb : InBand r lr hr rinf T) (hrinf : 0 < rinf)
    (ht : t ∈ Icc 0 T) (hymeas : Measurable y) (hy : ∀ s, t < s → 0 ≤ y s ∧ y s ≤ y2) :
    pvIncome r y t ≤ y2 * Pint lr rinf (T - t) := by
  have hy2 : 0 ≤ y2 := le_trans (hy (t + 1) (by linarith)).1 (hy (t + 1) (by linarith)).2
  calc pvIncome r y t ≤ ∫ s in Ioi t, y2 * exp (-cumRet r t s) := by
        refine setIntegral_mono_on (integrableOn_pvIncome hb hrinf ht hymeas hy)
          ((integrableOn_pvUnit hb hrinf ht).const_mul y2) measurableSet_Ioi (fun s hs => ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hy s hs).2 (exp_pos _).le
    _ = y2 * pvUnit r t := integral_const_mul _ _
    _ ≤ y2 * Pint lr rinf (T - t) := mul_le_mul_of_nonneg_left (pvUnit_le hb hrinf ht) hy2

/-- **(ii) in the closed form of Section 4**, when `r̲ ≠ 0`. -/
theorem pvIncome_le_PV {y : ℝ → ℝ} {y2 : ℝ} (hb : InBand r lr hr rinf T) (hrinf : 0 < rinf)
    (hlr : lr ≠ 0) (ht : t ∈ Icc 0 T) (hymeas : Measurable y)
    (hy : ∀ s, t < s → 0 ≤ y s ∧ y s ≤ y2) :
    pvIncome r y t ≤ y2 * PV lr rinf (T - t) := by
  rw [← Pint_eq_PV hlr]
  exact pvIncome_le hb hrinf ht hymeas hy

section HumanWealth

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → ℝ → ℝ} {y2 : ℝ}

lemma humanWealth_nonneg (hy : ∀ ω s, t < s → 0 ≤ y ω s) : 0 ≤ humanWealth μ r y t :=
  integral_nonneg (fun ω => pvIncome_nonneg (hy ω))

/-- **Human wealth along a path in the band.** The bound holds path by path, and passes
through the expectation by monotonicity: `𝓗_r(t) ≤ y₂ P(r̲;t)`. -/
theorem humanWealth_le [IsProbabilityMeasure μ] (hb : InBand r lr hr rinf T)
    (hrinf : 0 < rinf) (ht : t ∈ Icc 0 T) (hymeas : ∀ ω, Measurable (y ω))
    (hy : ∀ ω s, t < s → 0 ≤ y ω s ∧ y ω s ≤ y2) :
    humanWealth μ r y t ≤ y2 * Pint lr rinf (T - t) := by
  unfold humanWealth
  calc ∫ ω, pvIncome r (y ω) t ∂μ ≤ ∫ _ω, y2 * Pint lr rinf (T - t) ∂μ :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun ω => pvIncome_nonneg (fun s hs => (hy ω s hs).1))
          (integrable_const _)
          (Eventually.of_forall fun ω => pvIncome_le hb hrinf ht (hymeas ω) (hy ω))
    _ = y2 * Pint lr rinf (T - t) := by simp

/-- The same bound for `𝓗_r(t) = π₁ H_{1,r}(t) + π₂ H_{2,r}(t)`, with `H_{j,r}(t)` the
expectation under the conditional law `μⱼ` of income paths given `j(t) = j`. -/
theorem humanWealth_two_state_le {μ₁ μ₂ : Measure Ω} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {π₁ π₂ : ℝ} (hπ₁ : 0 ≤ π₁) (hπ₂ : 0 ≤ π₂) (hπ : π₁ + π₂ = 1)
    (hb : InBand r lr hr rinf T) (hrinf : 0 < rinf) (ht : t ∈ Icc 0 T)
    (hymeas : ∀ ω, Measurable (y ω)) (hy : ∀ ω s, t < s → 0 ≤ y ω s ∧ y ω s ≤ y2) :
    π₁ * humanWealth μ₁ r y t + π₂ * humanWealth μ₂ r y t ≤ y2 * Pint lr rinf (T - t) := by
  have h1 := mul_le_mul_of_nonneg_left (humanWealth_le (μ := μ₁) hb hrinf ht hymeas hy) hπ₁
  have h2 := mul_le_mul_of_nonneg_left (humanWealth_le (μ := μ₂) hb hrinf ht hymeas hy) hπ₂
  calc π₁ * humanWealth μ₁ r y t + π₂ * humanWealth μ₂ r y t
      ≤ π₁ * (y2 * Pint lr rinf (T - t)) + π₂ * (y2 * Pint lr rinf (T - t)) := by linarith
    _ = y2 * Pint lr rinf (T - t) := by rw [← add_mul, hπ, one_mul]

end HumanWealth

lemma Pint_pos (hrinf : 0 < rinf) (htT : t ≤ T) : 0 < Pint ϱ rinf (T - t) := by
  rw [← disc_step hrinf htT]
  exact (goodRate_step hrinf htT).disc_pos

lemma mRate_pos {θ : ℝ → ℝ} (hθinf : 0 < θ rinf) (htT : t ≤ T) : 0 < mRate θ ϱ rinf T t := by
  rw [mRate_eq_inv_Pint hθinf htT]
  exact inv_pos.mpr (Pint_pos hθinf htT)

end PathBounds

open PathBounds

/-! ### Theorems 5 and 8 with the path bounds proved -/

/-- **Theorem 5 at a date, with the propensity and human wealth bounds proved.** Let `r` be a
path in the band, `t ∈ [0,T]`, `γ ≥ 1`, and let human wealth be the expected present value of
income paths with `0 ≤ y ≤ y₂`. If the two bounds of Lemma 20 hold at `t` (the only household
inputs), `m̲ ≤ m(r̲;t)`, `m(r̄;t) ≤ m̄`, `y₂ P(r̲;t) ≤ H̄`, and conditions (5) and (6) hold, then
`Φ(r)(t) ∈ [r̲, r̄]`. The paper's `m̲ = min_t m(r̲;t)`, `m̄ = max_t m(r̄;t)` and
`H̄ = y₂ max_t P(r̲;t)` satisfy the three inequalities at every date. -/
theorem theorem5_along_path
    {ρ γ T lr hr rinf t B absA M C Y mlo mhi Hbar Ymin Ymax y2 : ℝ} {r : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {y : Ω → ℝ → ℝ}
    (hγ : 1 ≤ γ) (hrinf : 0 < rinf) (hrinfρ : rinf < ρ)
    (hb : InBand r lr hr rinf T) (ht : t ∈ Set.Icc 0 T)
    (hymeas : ∀ ω, Measurable (y ω)) (hy : ∀ ω s, t < s → 0 ≤ y ω s ∧ y ω s ≤ y2)
    (hB : 0 < B) (habsA : 0 ≤ absA) (hYmin : Ymin ≤ Y) (hYmax : Y ≤ Ymax)
    (lemma20_lower : mpc (thetaCRRA ρ γ) r t * (M + absA) ≤ C)
    (lemma20_upper : C ≤ mpc (thetaCRRA ρ γ) r t * (M + humanWealth μ r y t))
    (hmlo : mlo ≤ mRate (thetaCRRA ρ γ) lr rinf T t)
    (hmhi : mRate (thetaCRRA ρ γ) hr rinf T t ≤ mhi)
    (hHbar : y2 * Pint lr rinf (T - t) ≤ Hbar)
    (condL : mlo * (B + absA) - Ymax ≥ lr * B)
    (condU : mhi * (B + Hbar) - Ymin ≤ hr * B) :
    lr ≤ phiAt B (mpc (thetaCRRA ρ γ) r t) M C Y ∧
      phiAt B (mpc (thetaCRRA ρ γ) r t) M C Y ≤ hr := by
  obtain ⟨h1, h2⟩ := mpc_bounds_of_one_le_gamma hγ hrinf hrinfρ hb ht
  have hpos : 0 < mpc (thetaCRRA ρ γ) r t := mpc_crra_pos (by linarith) hrinf hrinfρ hb ht
  have hH0 : 0 ≤ humanWealth μ r y t := humanWealth_nonneg (fun ω s hs => (hy ω s hs).1)
  have hH := humanWealth_le (μ := μ) hb hrinf ht hymeas hy
  refine theorem5_pointwise (mlo := max mlo 0) hB habsA hH0
    (max_le (le_trans hmlo h1) hpos.le) (le_trans h2 hmhi) (le_max_right _ _)
    (le_trans hH hHbar) hYmin hYmax lemma20_lower lemma20_upper ?_ condU
  rcases le_total 0 mlo with h | h
  · rw [max_eq_left h]; exact condL
  · rw [max_eq_right h]
    have : mlo * (B + absA) ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨h, by linarith⟩)
    linarith

/-- **Theorem 8 at a date, with the propensity and human wealth bounds proved**
(`γ ≤ 1`, `p = (1-γ)/γ`). The household inputs are the lower bound of Lemma 7 and the upper
bound of Lemma 20 at `t`; `m̲' ≤ m(r̄;t)` and `y₂ P(r̲;t) ≤ H̄` hold at every date for the
paper's `m̲' = min_t m(r̄;t)` and `H̄ = y₂ max_t P(r̲;t)`, and `condU` is condition (9) at `t`. -/
theorem theorem8_along_path
    {ρ γ p T lr hr rinf t B absA M C Y mlo' Hbar Ymax y2 : ℝ} {r : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {y : Ω → ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hp : p = (1 - γ) / γ) (hrinf : 0 < rinf) (hrinfρ : rinf < ρ)
    (hb : InBand r lr hr rinf T) (ht : t ∈ Set.Icc 0 T)
    (hymeas : ∀ ω, Measurable (y ω)) (hy : ∀ ω s, t < s → 0 ≤ y ω s ∧ y ω s ≤ y2)
    (hB : 0 < B) (hYmax : Y ≤ Ymax)
    (lemma7_lower : mpc (thetaCRRA ρ γ) r t *
      (M + absA - p * (humanWealth μ r y t - absA)) ≤ C)
    (lemma20_upper : C ≤ mpc (thetaCRRA ρ γ) r t * (M + humanWealth μ r y t))
    (hmlo : mlo' ≤ mRate (thetaCRRA ρ γ) hr rinf T t)
    (hHbar : y2 * Pint lr rinf (T - t) ≤ Hbar)
    (sign : B + (1 + p) * absA - p * Hbar ≥ 0)
    (condL : mlo' * (B + (1 + p) * absA - p * Hbar) - Ymax ≥ lr * B)
    (condU : mRate (thetaCRRA ρ γ) lr rinf T t * (B + y2 * Pint lr rinf (T - t)) - Y ≤ hr * B) :
    lr ≤ phiAt B (mpc (thetaCRRA ρ γ) r t) M C Y ∧
      phiAt B (mpc (thetaCRRA ρ γ) r t) M C Y ≤ hr := by
  have hp0 : 0 ≤ p := by rw [hp]; exact div_nonneg (by linarith) hγ0.le
  obtain ⟨h1, h2⟩ := mpc_bounds_of_gamma_le_one hγ0 hγ1 hrinf hrinfρ hb ht
  have hpos := mpc_crra_pos hγ0 hrinf hrinfρ hb ht
  have hH0 : 0 ≤ humanWealth μ r y t := humanWealth_nonneg (fun ω s hs => (hy ω s hs).1)
  have hH := humanWealth_le (μ := μ) hb hrinf ht hymeas hy
  refine theorem8_pointwise (mlo' := max mlo' 0) hB hp0 hH0 hpos.le
    (max_le (le_trans hmlo h1) hpos.le) h2 (le_max_right _ _) (le_trans hH hHbar) hH hYmax
    lemma7_lower lemma20_upper sign ?_ condU
  rcases le_total 0 mlo' with h | h
  · rw [max_eq_left h]; exact condL
  · rw [max_eq_right h]
    have : mlo' * (B + (1 + p) * absA - p * Hbar) ≤ 0 :=
      mul_nonpos_iff.mpr (Or.inr ⟨h, sign⟩)
    linarith

/-- **Theorem 5: `Φ` maps the band into itself, given Lemma 20.** For a path `r` in the band
with `γ ≥ 1`: if the bounds of Lemma 20 hold at almost every date of `[0,T]` and conditions (5)
and (6) hold with `m̲ ≤ m(r̲;t)`, `m(r̄;t) ≤ m̄`, `y₂ P(r̲;t) ≤ H̄` and `Y_min ≤ Y(t) ≤ Y_max` on
`[0,T]`, then `r̲ ≤ Φ(r)(t) ≤ r̄` for almost every `t ∈ [0,T]`. -/
theorem theorem5_maps_band
    {ρ γ T lr hr rinf B absA mlo mhi Hbar Ymin Ymax y2 : ℝ} {r M C Y : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {y : Ω → ℝ → ℝ}
    (hγ : 1 ≤ γ) (hrinf : 0 < rinf) (hrinfρ : rinf < ρ) (hb : InBand r lr hr rinf T)
    (hymeas : ∀ ω, Measurable (y ω)) (hy : ∀ ω s, 0 < s → 0 ≤ y ω s ∧ y ω s ≤ y2)
    (hB : 0 < B) (habsA : 0 ≤ absA) (hY : ∀ t ∈ Set.Icc 0 T, Ymin ≤ Y t ∧ Y t ≤ Ymax)
    (lemma20 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      mpc (thetaCRRA ρ γ) r t * (M t + absA) ≤ C t ∧
        C t ≤ mpc (thetaCRRA ρ γ) r t * (M t + humanWealth μ r y t))
    (hmlo : ∀ t ∈ Set.Icc 0 T, mlo ≤ mRate (thetaCRRA ρ γ) lr rinf T t)
    (hmhi : ∀ t ∈ Set.Icc 0 T, mRate (thetaCRRA ρ γ) hr rinf T t ≤ mhi)
    (hHbar : ∀ t ∈ Set.Icc 0 T, y2 * Pint lr rinf (T - t) ≤ Hbar)
    (condL : mlo * (B + absA) - Ymax ≥ lr * B)
    (condU : mhi * (B + Hbar) - Ymin ≤ hr * B) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      lr ≤ phiAt B (mpc (thetaCRRA ρ γ) r t) (M t) (C t) (Y t) ∧
        phiAt B (mpc (thetaCRRA ρ γ) r t) (M t) (C t) (Y t) ≤ hr := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at lemma20 ⊢
  filter_upwards [lemma20] with t h ht
  exact theorem5_along_path hγ hrinf hrinfρ hb ht hymeas
    (fun ω s hs => hy ω s (lt_of_le_of_lt ht.1 hs)) hB habsA (hY t ht).1 (hY t ht).2
    (h ht).1 (h ht).2 (hmlo t ht) (hmhi t ht) (hHbar t ht) condL condU

/-- **Theorem 8: `Φ` maps the band into itself, given Lemmas 7 and 20** (`γ ≤ 1`,
`p = (1-γ)/γ`). Conditions (8) and (9) are `condL` (with `sign`) and `condU`. -/
theorem theorem8_maps_band
    {ρ γ p T lr hr rinf B absA mlo' Hbar Ymax y2 : ℝ} {r M C Y : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {y : Ω → ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hp : p = (1 - γ) / γ) (hrinf : 0 < rinf) (hrinfρ : rinf < ρ)
    (hb : InBand r lr hr rinf T)
    (hymeas : ∀ ω, Measurable (y ω)) (hy : ∀ ω s, 0 < s → 0 ≤ y ω s ∧ y ω s ≤ y2)
    (hB : 0 < B) (hY : ∀ t ∈ Set.Icc 0 T, Y t ≤ Ymax)
    (lemmas : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      mpc (thetaCRRA ρ γ) r t * (M t + absA - p * (humanWealth μ r y t - absA)) ≤ C t ∧
        C t ≤ mpc (thetaCRRA ρ γ) r t * (M t + humanWealth μ r y t))
    (hmlo : ∀ t ∈ Set.Icc 0 T, mlo' ≤ mRate (thetaCRRA ρ γ) hr rinf T t)
    (hHbar : ∀ t ∈ Set.Icc 0 T, y2 * Pint lr rinf (T - t) ≤ Hbar)
    (sign : B + (1 + p) * absA - p * Hbar ≥ 0)
    (condL : mlo' * (B + (1 + p) * absA - p * Hbar) - Ymax ≥ lr * B)
    (condU : ∀ t ∈ Set.Icc 0 T,
      mRate (thetaCRRA ρ γ) lr rinf T t * (B + y2 * Pint lr rinf (T - t)) - Y t ≤ hr * B) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      lr ≤ phiAt B (mpc (thetaCRRA ρ γ) r t) (M t) (C t) (Y t) ∧
        phiAt B (mpc (thetaCRRA ρ γ) r t) (M t) (C t) (Y t) ≤ hr := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at lemmas ⊢
  filter_upwards [lemmas] with t h ht
  exact theorem8_along_path hγ0 hγ1 hp hrinf hrinfρ hb ht hymeas
    (fun ω s hs => hy ω s (lt_of_le_of_lt ht.1 hs)) hB (hY t ht) (h ht).1 (h ht).2
    (hmlo t ht) (hHbar t ht) sign condL (condU t ht)

/-- **Corollary 6 along a path (logarithmic utility).** With `γ = 1`, constant aggregate income
`Y`, and `r∞` a stationary equilibrium rate (the stationary Lemma 20,
`Y + r∞ B ≥ ρ (B + |a̲|)`), let `r̲_B = ρ - (Y - ρ|a̲|)/B > 0` and
`r̄_B = ρ + (ρ y₂/r̲_B - Y)/B`. For every path in the band `[r̲_B, r̄_B]` along which Lemma 20
holds at almost every date, `Φ(r)(t) ∈ [r̲_B, r̄_B]` for almost every `t ∈ [0,T]`, for every
horizon `T`. -/
theorem corollary6_maps_band
    {ρ T lo hi rinf B absA Y y2 : ℝ} {r M C : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {y : Ω → ℝ → ℝ}
    (hρ : 0 < ρ) (hB : 0 < B) (hY0 : 0 < Y) (hY : Y ≤ y2) (hrinf : 0 < rinf)
    (hrinfρ : rinf < ρ) (habsA : 0 ≤ absA)
    (stationary_lemma20 : Y + rinf * B ≥ ρ * (B + absA))
    (hlo_def : lo = ρ - (Y - ρ * absA) / B) (hhi_def : hi = ρ + (ρ * y2 / lo - Y) / B)
    (hlo : 0 < lo) (hb : InBand r lo hi rinf T)
    (hymeas : ∀ ω, Measurable (y ω)) (hy : ∀ ω s, 0 < s → 0 ≤ y ω s ∧ y ω s ≤ y2)
    (lemma20 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      mpc (thetaCRRA ρ 1) r t * (M t + absA) ≤ C t ∧
        C t ≤ mpc (thetaCRRA ρ 1) r t * (M t + humanWealth μ r y t)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      lo ≤ phiAt B (mpc (thetaCRRA ρ 1) r t) (M t) (C t) Y ∧
        phiAt B (mpc (thetaCRRA ρ 1) r t) (M t) (C t) Y ≤ hi := by
  obtain ⟨hlo_le, -, hcondL, -⟩ := corollary6_band hρ hB hY0 hY hrinfρ stationary_lemma20
    (by rw [← hlo_def]; exact hlo)
  rw [← hlo_def] at hlo_le hcondL
  have hy2 : 0 ≤ y2 := by linarith
  have hmlo : ∀ t ∈ Set.Icc 0 T, ρ ≤ mRate (thetaCRRA ρ 1) lo rinf T t :=
    fun t ht => le_of_eq (mpc_log (r := constPath lo rinf T) hρ ht.2).symm
  have hmhi : ∀ t ∈ Set.Icc 0 T, mRate (thetaCRRA ρ 1) hi rinf T t ≤ ρ :=
    fun t ht => le_of_eq (mpc_log (r := constPath hi rinf T) hρ ht.2)
  have hHbar : ∀ t ∈ Set.Icc 0 T, y2 * Pint lo rinf (T - t) ≤ y2 / lo := by
    intro t _
    rw [Pint_eq_PV hlo.ne', div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (PV_le_inv hlo hlo_le) hy2
  have hcondU : ρ * (B + y2 / lo) - Y ≤ hi * B := by
    rw [hhi_def, add_mul, div_mul_cancel₀ _ hB.ne']
    have : ρ * (B + y2 / lo) = ρ * B + ρ * y2 / lo := by ring
    linarith
  exact theorem5_maps_band (γ := 1) (Ymin := Y) (Ymax := Y) le_rfl hrinf hrinfρ hb hymeas hy hB
    habsA (fun _ _ => ⟨le_rfl, le_rfl⟩) lemma20 hmlo hmhi hHbar hcondL hcondU

/-- **Corollary 9 along a path** (`γ ≤ 1`, `p = (1-γ)/γ`, constant aggregate income `Y`).
If `0 < r̲ ≤ r∞ ≤ r̄`, `θ(r̄) > 0`, and conditions (10) and (11) hold, then for every path in the
band along which Lemma 7 and Lemma 20 hold at almost every date, `Φ(r)(t) ∈ [r̲, r̄]` for almost
every `t ∈ [0,T]`, for every horizon `T`. -/
theorem corollary9_maps_band
    {ρ γ p T lr hr rinf B absA Y y2 : ℝ} {r M C : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {y : Ω → ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hp : p = (1 - γ) / γ) (hrinf : 0 < rinf) (hrinfρ : rinf < ρ)
    (hlo : 0 < lr) (hlorinf : lr ≤ rinf) (hrinfhi : rinf ≤ hr) (hthhi : 0 < theta ρ p hr)
    (hb : InBand r lr hr rinf T)
    (hymeas : ∀ ω, Measurable (y ω)) (hy : ∀ ω s, 0 < s → 0 ≤ y ω s ∧ y ω s ≤ y2)
    (hB : 0 < B) (hY : 0 ≤ Y) (hy2 : 0 ≤ y2)
    (lemmas : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      mpc (thetaCRRA ρ γ) r t * (M t + absA - p * (humanWealth μ r y t - absA)) ≤ C t ∧
        C t ≤ mpc (thetaCRRA ρ γ) r t * (M t + humanWealth μ r y t))
    (condLstar : theta ρ p hr * (B + (1 + p) * absA - p * y2 / lr) - Y ≥ lr * B)
    (condUstar : theta ρ p lr * (B + y2 / lr) - Y ≤ hr * B) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      lr ≤ phiAt B (mpc (thetaCRRA ρ γ) r t) (M t) (C t) Y ∧
        phiAt B (mpc (thetaCRRA ρ γ) r t) (M t) (C t) Y ≤ hr := by
  have hp0 : 0 ≤ p := by rw [hp]; exact div_nonneg (by linarith) hγ0.le
  have hθ : thetaCRRA ρ γ = theta ρ p := by rw [hp]; exact thetaCRRA_eq_theta hγ0
  have hanti := antitone_thetaCRRA (ρ := ρ) hγ0 hγ1
  have hθinf : 0 < thetaCRRA ρ γ rinf := thetaCRRA_pos hγ0 hrinf hrinfρ
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at lemmas ⊢
  filter_upwards [lemmas] with t h ht
  have hτ : 0 ≤ T - t := by linarith [ht.2]
  -- the propensities of the constant paths, from their closed forms
  have hθhi : thetaCRRA ρ γ hr ≤ thetaCRRA ρ γ rinf := hanti hrinfhi
  have hθlo : thetaCRRA ρ γ rinf ≤ thetaCRRA ρ γ lr := hanti hlorinf
  have hθhi0 : 0 < thetaCRRA ρ γ hr := by rw [hθ]; exact hthhi
  have hmhi : theta ρ p hr ≤ mRate (thetaCRRA ρ γ) hr rinf T t := by
    rw [mRate_eq_mConst hθinf hθhi0.ne' ht.2, ← hθ]
    exact mConst_ge hθhi0 hθhi hτ
  have hmlo : mRate (thetaCRRA ρ γ) lr rinf T t ≤ theta ρ p lr := by
    rw [mRate_eq_mConst hθinf (lt_of_lt_of_le hθinf hθlo).ne' ht.2, ← hθ]
    exact mConst_le hθinf hθlo hτ
  have hmlo0 : 0 ≤ mRate (thetaCRRA ρ γ) lr rinf T t := (mRate_pos hθinf ht.2).le
  have hP : Pint lr rinf (T - t) ≤ 1 / lr := by
    rw [Pint_eq_PV hlo.ne']; exact PV_le_inv hlo hlorinf
  have hP0 : 0 ≤ Pint lr rinf (T - t) := (Pint_pos hrinf ht.2).le
  have hthlo : 0 ≤ theta ρ p lr := by rw [← hθ]; exact (lt_of_lt_of_le hθinf hθlo).le
  obtain ⟨hsign, hcondL, hcondU⟩ := corollary9_conditions (Hbar := y2 * (1 / lr)) hB hp0 hlo hY
    hy2 hthhi hthlo hmhi hmlo hmlo0 hP hP0 le_rfl condLstar condUstar
  exact theorem8_along_path hγ0 hγ1 hp hrinf hrinfρ hb ht hymeas
    (fun ω s hs => hy ω s (lt_of_le_of_lt ht.1 hs)) hB le_rfl (h ht).1 (h ht).2 le_rfl
    (mul_le_mul_of_nonneg_left hP hy2) hsign hcondL hcondU

end MFG
