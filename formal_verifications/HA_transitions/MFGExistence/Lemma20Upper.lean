import MFGExistence.UpperDev

/-!
# Lemma 20, the upper bound (14)

From the first order condition of the deviation of `MFGExistence/UpperDev.lean`, letting `ε → 0`
by Fatou's lemma (`foc_upDev_lim`), the marginal utility of the optimal plan, weighted by the
extra consumption `δ`, has finite expectation. Writing `δ` as an integral over the dates `τ` of
the saving and exchanging the order of integration, the tangent line of the convex function
`x ↦ x^{-γ}` at the profile `c(τ) ψ_τ(s)` of a household without income gives

`E ∫_E e^{-ρτ} c(τ)^{-γ} (c(τ) - m_r(τ) ∫_τ^∞ e^{-R(τ,s)} c(s) ds) dτ ≤ 0`.

The budget from `τ` and the Markov property at `τ` replace the integral by wealth plus human
wealth, and the choice `E = {c > m_r (a + H_{j,r})}` proves (14).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for an integrable `f`. -/
lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  calc ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal)
      ≤ ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal) :=
        ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := ∫⁻ x,
          ENNReal.ofReal (-f x) ∂μ)])
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := ENNReal.ofReal_toReal_le

/-- Marginal utility in `[0, ∞]`: `x^{-γ}` for `x > 0` and `∞` at `0`. -/
noncomputable def muE (γ x : ℝ) : ℝ≥0∞ := if 0 < x then ENNReal.ofReal (x ^ (-γ)) else ⊤

lemma measurable_muE (γ : ℝ) : Measurable (muE γ) := by
  unfold muE
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)) measurable_const

namespace Model

variable {M : Model}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {η K : ℝ}

/-! ## Letting `ε → 0` -/

/-- **The first order condition in the limit `ε → 0`**:
`E ∫ e^{-ρs} δ(s) u'(c(s)) ds ≤ E ∫_E e^{-ρs} c^{1-γ}`, with `u'(0) = ∞`. -/
theorem foc_upDev_lim (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hE : M.DevSet c η K E) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∫⁻ q, ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.upD E c q.1 q.2) * muE M.γ (c q.1 q.2)
      ∂(M.pmeasI ν) ≤ ENNReal.ofReal (M.LE ν E c) := by
  obtain ⟨εn, hεn⟩ : ∃ εn : ℕ → ℝ, εn = fun n : ℕ => 1 / ((n : ℝ) + 2) := ⟨_, rfl⟩
  have hε0 : ∀ n, 0 < εn n := fun n => by rw [hεn]; positivity
  have hε1 : ∀ n, εn n ≤ 1 / 2 := fun n => by
    rw [hεn]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hεlim : Tendsto εn atTop (𝓝 0) := by
    rw [hεn]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring_nf
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ × (IState × Path) → ℝ, A = fun n q =>
      exp (-(M.ρ * q.1)) * (M.upDev E c (εn n) q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2) :=
    ⟨_, rfl⟩
  have hfoc := fun n => foc_upDev htail hsupp hE hc hf hJb hopt (hε0 n) (hε1 n)
  have hA0 : ∀ n q, 0 ≤ A n q := fun n q => by
    rw [hA]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (Real.rpow_nonneg
      ((isPPlan_upDev hE hc (hε0 n).le (by linarith [hε1 n])).nonneg _ _) _)
      (upD_nonneg hE hc _ _))
  have hAm : ∀ n, Measurable (A n) := fun n => by
    rw [hA]
    exact (measurable_fst.const_mul M.ρ).neg.exp.mul
      (((isPPlan_upDev hE hc (hε0 n).le (by linarith [hε1 n])).meas.pow_const _).mul
        (measurable_upD hE hc))
  -- the lintegrals are bounded by `(1 - ε)^{-γ} L_E`
  have hbound : ∀ n, ∫⁻ q, ENNReal.ofReal (A n q) ∂(M.pmeasI ν) ≤
      ENNReal.ofReal ((1 - εn n) ^ (-M.γ) * M.LE ν E c) := by
    intro n
    obtain ⟨hi, hle⟩ := hfoc n
    rw [← ofReal_integral_eq_lintegral_ofReal (by rw [hA]; exact hi)
      (ae_of_all _ fun q => hA0 n q)]
    exact ENNReal.ofReal_le_ofReal (by rw [hA]; exact hle)
  have hlimB : Tendsto (fun n => ENNReal.ofReal ((1 - εn n) ^ (-M.γ) * M.LE ν E c)) atTop
      (𝓝 (ENNReal.ofReal (M.LE ν E c))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n => (1 - εn n) ^ (-M.γ)) atTop (𝓝 ((1 - 0) ^ (-M.γ))) :=
      (tendsto_const_nhds.sub hεlim).rpow_const (Or.inl (by norm_num))
    rw [sub_zero, Real.one_rpow] at h1
    simpa using h1.mul_const (M.LE ν E c)
  -- Fatou
  have hfatou : ∫⁻ q, liminf (fun n => ENNReal.ofReal (A n q)) atTop ∂(M.pmeasI ν) ≤
      ENNReal.ofReal (M.LE ν E c) := by
    refine le_trans (lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hAm n))) ?_
    rw [← hlimB.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hbound)
  refine le_trans (lintegral_mono fun q => ?_) hfatou
  -- the pointwise liminf
  have hD := upD_nonneg hE hc q.1 q.2
  have hc0 := hc.nonneg q.1 q.2
  have he := exp_pos (-(M.ρ * q.1))
  have hdevlim : Tendsto (fun n => M.upDev E c (εn n) q.1 q.2) atTop (𝓝 (c q.1 q.2)) := by
    unfold upDev
    have := ((tendsto_const_nhds (x := c q.1 q.2)).sub (hεlim.mul_const (cE E c q.1 q.2))).add
      (hεlim.mul_const (M.upD E c q.1 q.2))
    simpa using this
  unfold muE
  by_cases hcpos : 0 < c q.1 q.2
  · simp only [hcpos, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (mul_nonneg he.le hD)]
    have hlim : Tendsto (fun n => ENNReal.ofReal (A n q)) atTop
        (𝓝 (ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.upD E c q.1 q.2 * c q.1 q.2 ^ (-M.γ)))) := by
      refine ENNReal.tendsto_ofReal ?_
      rw [hA]
      have h1 := ((Real.continuousAt_rpow_const _ (-M.γ) (Or.inl hcpos.ne')).tendsto.comp
        hdevlim)
      have := (h1.mul_const (M.upD E c q.1 q.2)).const_mul (exp (-(M.ρ * q.1)))
      refine this.congr' (Eventually.of_forall fun n => rfl) |>.trans ?_
      rw [show exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2) =
        exp (-(M.ρ * q.1)) * M.upD E c q.1 q.2 * c q.1 q.2 ^ (-M.γ) by ring]
    rw [hlim.liminf_eq]
  · simp only [hcpos, ↓reduceIte]
    have hc00 : c q.1 q.2 = 0 := le_antisymm (not_lt.mp hcpos) hc0
    rcases eq_or_lt_of_le hD with hD0 | hDpos
    · rw [← hD0, mul_zero, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    · rw [ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      have hcE : cE E c q.1 q.2 = 0 :=
        le_antisymm (hc00 ▸ cE_le hc q.1 q.2) (cE_nonneg hc q.1 q.2)
      have hlim : Tendsto (fun n => ENNReal.ofReal (A n q)) atTop (𝓝 ⊤) := by
        refine ENNReal.tendsto_ofReal_atTop.comp ?_
        have hpos : Tendsto εn atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε0⟩
        have h1 := (tendsto_rpow_neg_nhdsGT_zero (y := -M.γ) (by linarith [M.hγ])).comp hpos
        have h2 := h1.atTop_mul_const (r := exp (-(M.ρ * q.1)) * M.upD E c q.1 q.2 *
          M.upD E c q.1 q.2 ^ (-M.γ)) (by positivity)
        refine h2.congr fun n => ?_
        rw [hA]
        simp only [Function.comp]
        unfold upDev
        rw [hc00, hcE, mul_zero, sub_zero, zero_add,
          Real.mul_rpow (hε0 n).le hD]
        ring
      rw [hlim.liminf_eq]

/-! ## The tangent line at the profile without income -/

/-- **The tangent line of `x^{-γ}` at the profile of a household without income.** For `τ < s`,
`c(τ) > 0` and `y > 0`, the saving at `τ` spent at `s`, valued at `u'(y) = y^{-γ}`, is at least
`e^{-ρτ} m (1+γ) c(τ)^{1-γ} e^{-(Θ(s)-Θ(τ))} - e^{-ρτ} m γ c(τ)^{-γ} e^{-R(τ,s)} y`. -/
lemma tangent_profile (M : Model) {τ s cτ m y : ℝ} (hcτ : 0 < cτ) (hm : 0 ≤ m) (hy : 0 < y) :
    exp (-(M.ρ * τ)) * m * ((1 + M.γ) * cτ ^ (1 - M.γ) * exp (-(M.Th s - M.Th τ)) -
      M.γ * cτ ^ (-M.γ) * exp (-(M.R s - M.R τ)) * y) ≤
    cτ * m * exp (-M.gE τ) * (exp (-(M.ρ * s)) * exp (M.gE s)) * y ^ (-M.γ) := by
  have hψ := M.psi_pos τ s
  set x0 := cτ * M.psi τ s with hx0
  have hx0pos : 0 < x0 := mul_pos hcτ hψ
  have htan := rpow_neg_tangent M.hγ hx0pos hy
  set W := cτ * m * exp (-M.gE τ) * (exp (-(M.ρ * s)) * exp (M.gE s)) with hW
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hψe : exp (-M.gE τ) * exp (M.gE s) = M.psi τ s := by
    unfold psi; rw [← exp_add]; congr 1; ring
  -- `W x0^{-γ} = e^{-ρτ} m c(τ)^{1-γ} e^{-(Θ(s)-Θ(τ))}`
  have h1 : W * x0 ^ (-M.γ) = exp (-(M.ρ * τ)) * m * cτ ^ (1 - M.γ) *
      exp (-(M.Th s - M.Th τ)) := by
    rw [hW, hx0, Real.mul_rpow hcτ.le hψ.le]
    have e1 : cτ * m * exp (-M.gE τ) * (exp (-(M.ρ * s)) * exp (M.gE s)) *
        (cτ ^ (-M.γ) * M.psi τ s ^ (-M.γ)) =
        m * (cτ ^ (-M.γ) * cτ) * (exp (-(M.ρ * s)) *
          (M.psi τ s ^ (-M.γ) * (exp (-M.gE τ) * exp (M.gE s)))) := by ring
    rw [e1, hψe, rpow_neg_mul_self hcτ, rpow_neg_mul_self hψ, M.exp_rho_psi_one_sub]; ring
  -- `W x0^{-γ-1} = e^{-ρτ} m c(τ)^{-γ} e^{-R(τ,s)}`
  have h2 : W * x0 ^ (-M.γ - 1) = exp (-(M.ρ * τ)) * m * cτ ^ (-M.γ) *
      exp (-(M.R s - M.R τ)) := by
    rw [Real.rpow_sub_one hx0pos.ne', ← mul_div_assoc, h1, hx0]
    have hR := M.exp_R_psi τ s
    have hcne := hcτ.ne'
    have hψne := hψ.ne'
    rw [← hR]
    have e2 : cτ ^ (1 - M.γ) = cτ ^ (-M.γ) * cτ := (rpow_neg_mul_self hcτ).symm
    rw [e2]
    field_simp
  calc exp (-(M.ρ * τ)) * m * ((1 + M.γ) * cτ ^ (1 - M.γ) * exp (-(M.Th s - M.Th τ)) -
        M.γ * cτ ^ (-M.γ) * exp (-(M.R s - M.R τ)) * y)
      = (1 + M.γ) * (W * x0 ^ (-M.γ)) - M.γ * (W * x0 ^ (-M.γ - 1)) * y := by
        rw [h1, h2]; ring
    _ = W * ((1 + M.γ) * x0 ^ (-M.γ) - M.γ * x0 ^ (-M.γ - 1) * y) := by ring
    _ ≤ W * y ^ (-M.γ) := mul_le_mul_of_nonneg_left htan hW0

/-! ## Wealth and human wealth: measurability and bounds -/

lemma measurable_pw_joint (M : Model) {c : ℝ → IState × Path → ℝ}
    (hc : Measurable (Function.uncurry c)) :
    Measurable fun q : ℝ × (IState × Path) => M.pw c q.1 q.2 := by
  have hst : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
      measurable_snd.fst.snd
      (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
  have hf : Measurable (Function.uncurry fun (τ : ℝ) (p : IState × Path) =>
      exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p)) :=
    (M.continuous_R.measurable.comp measurable_fst).neg.exp.mul
      (((measurable_from_top (f := M.y)).comp hst).sub hc)
  have hI := measurable_intervalIntegral_param' hf
  have e : (fun q : ℝ × (IState × Path) => M.pw c q.1 q.2) = fun q =>
      exp (M.R q.1) * (q.2.1.1 + ∫ τ in (0:ℝ)..q.1,
        exp (-M.R τ) * (M.y (state q.2.1.2 τ q.2.2) - c τ q.2)) := by
    funext q; exact M.pw_eq c q.1 q.2
  rw [e]
  exact (M.continuous_R.measurable.comp measurable_fst).exp.mul
    (measurable_snd.fst.fst.add hI)

lemma pw_adapted (M : Model) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {τ : ℝ}
    (hτ : 0 ≤ τ) (x : IState) {ω ω' : Path} (hn : Nice ω) (hn' : Nice ω')
    (hs : SameHist τ ω ω') : M.pw c τ (x, ω) = M.pw c τ (x, ω') :=
  wealth_congr M.y (M.Dt 0) x.1 x.2 (hc.isPlan_sec x) hτ hn hn' hs

lemma R_sub_ge (M : Model) (htail : M.Tail) {t s : ℝ} (ht : t ∈ Icc 0 M.T) (hts : t ≤ s) :
    M.rinf * (s - t) - (M.rhat + M.rinf) * M.T ≤ M.R s - M.R t := by
  have hlip := M.R_lip
  rcases le_total s M.T with h | h
  · have := hlip s t
    rw [abs_le] at this
    have h1 : |s - t| ≤ M.T := by rw [abs_of_nonneg (by linarith)]; linarith [ht.1]
    have h2 := mul_le_mul_of_nonneg_left h1 M.rhat_nonneg
    have h3 : M.rinf * (s - t) ≤ M.rinf * M.T := mul_le_mul_of_nonneg_left (by linarith [ht.1])
      M.hrinf.le
    have h4 := neg_abs_le (M.R s - M.R t)
    nlinarith [M.rhat_nonneg, M.hrinf]
  · rw [M.R_tail htail h]
    have := hlip M.T t
    have h1 : |M.T - t| ≤ M.T := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have h2 := mul_le_mul_of_nonneg_left h1 M.rhat_nonneg
    have h4 := neg_abs_le (M.R M.T - M.R t)
    have h5 : M.rinf * (s - t) ≤ M.rinf * (s - M.T) + M.rinf * M.T := by
      nlinarith [M.hrinf, ht.1]
    nlinarith [M.rhat_nonneg, M.hrinf]

lemma R_sub_le_rhi (M : Model) {t s : ℝ} (hts : t ≤ s) : M.R s - M.R t ≤ M.rhi * (s - t) := by
  rw [M.R_sub s t]
  calc ∫ u in t..s, M.r u ≤ ∫ _u in t..s, M.rhi :=
        intervalIntegral.integral_mono_on hts (M.intervalIntegrable_r t s) intervalIntegrable_const
          fun u _ => M.hr_hi u
    _ = M.rhi * (s - t) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma pvUnitM_le (M : Model) (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.pvUnitM t ≤ M.KR / M.rinf := by
  unfold pvUnitM
  have hI := integrableOn_exp_R htail ht
  calc ∫ s in Ioi t, exp (-(M.R s - M.R t)) ≤ ∫ s in Ioi t, M.KR * exp (-(M.rinf * (s - t))) := by
        refine setIntegral_mono_on hI ?_ measurableSet_Ioi (fun s hs => ?_)
        · rw [← integrableOn_Ioi_shift]
          have h0 : IntegrableOn (fun u : ℝ => M.KR * exp (-(M.rinf * u))) (Ioi 0) :=
            ((integrableOn_Ici_exp_neg M.hrinf).mono_set Ioi_subset_Ici_self).const_mul M.KR
          refine h0.congr_fun (fun u _ => ?_) measurableSet_Ioi
          simp only [add_sub_cancel_left]
        · unfold KR; rw [← exp_add]
          exact exp_le_exp.mpr (by linarith [M.R_sub_ge htail ht (le_of_lt hs)])
    _ = M.KR / M.rinf := by rw [integral_const_mul, integral_exp_neg_Ioi' M.hrinf]; ring

lemma rhi_pos (M : Model) : 0 < M.rhi := lt_of_lt_of_le M.hrinf M.hhi

lemma pvUnitM_ge (M : Model) (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    1 / M.rhi ≤ M.pvUnitM t := by
  unfold pvUnitM
  rw [← integral_exp_neg_Ioi' M.rhi_pos (t := t)]
  refine setIntegral_mono_on ?_ (integrableOn_exp_R htail ht) measurableSet_Ioi (fun s hs => ?_)
  · rw [← integrableOn_Ioi_shift]
    have h0 : IntegrableOn (fun u : ℝ => exp (-(M.rhi * u))) (Ioi 0) :=
      (integrableOn_Ici_exp_neg M.rhi_pos).mono_set Ioi_subset_Ici_self
    refine h0.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_left]
  · exact exp_le_exp.mpr (by linarith [M.R_sub_le_rhi (le_of_lt hs)])

lemma Hum_ge (M : Model) (htail : M.Tail) {t : ℝ} (ht : t ∈ Icc 0 M.T) (j : Bool) :
    M.y false * M.pvUnitM t ≤ M.Hum j t := by
  unfold Hum
  have hb : ∀ ω, M.y false * M.pvUnitM t ≤ M.pvIncAfter t j ω := by
    intro ω
    unfold pvIncAfter pvUnitM
    rw [← setIntegral_Ioi_shift (fun s => exp (-(M.R s - M.R t))), ← integral_const_mul]
    have hI : IntegrableOn (fun u => exp (-(M.R (t + u) - M.R t))) (Ioi 0) :=
      integrableOn_Ioi_shift.mpr (integrableOn_exp_R htail ht)
    refine setIntegral_mono_on (hI.const_mul _) ?_ measurableSet_Ioi (fun u _ => ?_)
    · refine Integrable.mul_bdd (c := M.y true) hI
        (((measurable_from_top (f := M.y)).comp
          (measurable_state_time j ω)).aestronglyMeasurable) ?_
      exact ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _
    · rw [mul_comm (M.y false)]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      cases h : state j u ω
      · exact le_rfl
      · exact M.hy12.le
  calc M.y false * M.pvUnitM t = ∫ _ω, M.y false * M.pvUnitM t ∂(M.P j) := by simp
    _ ≤ ∫ ω, M.pvIncAfter t j ω ∂(M.P j) := by
        refine integral_mono (integrable_const _) ?_ hb
        refine Integrable.of_bound (M.measurable_pvIncAfter_at t j).aestronglyMeasurable
          (M.y true * M.pvUnitM t) (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (M.pvIncAfter_nonneg t j ω)]
        exact pvIncAfter_le htail ht j ω

/-- Wealth above the limit plus human wealth is positive: `H_{j,r}(t) ≥ y₁/r̄ > |a̲|`. -/
lemma add_Hum_pos (M : Model) (htail : M.Tail) {t a : ℝ} (ht : t ∈ Icc 0 M.T) (j : Bool)
    (ha : M.abar ≤ a) : 0 < a + M.Hum j t := by
  have h1 := M.Hum_ge htail ht j
  have h2 := M.pvUnitM_ge htail ht
  have hy := M.hy1
  have hr := M.rhi_pos
  have h3 : M.y false * (1 / M.rhi) ≤ M.y false * M.pvUnitM t :=
    mul_le_mul_of_nonneg_left h2 hy.le
  have h4 : -M.abar < M.y false * (1 / M.rhi) := by
    rw [mul_one_div, lt_div_iff₀ hr]; linarith [M.hceil]
  linarith

/-! ## Exchanging the order of integration -/

/-- The integrand of the inequality behind (14). -/
noncomputable def Qup (M : Model) (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ)
    (q : ℝ × (IState × Path)) : ℝ :=
  E.indicator (fun q => exp (-(M.ρ * q.1)) * ((1 + M.γ) * c q.1 q.2 ^ (1 - M.γ) -
    M.γ * c q.1 q.2 ^ (-M.γ) * M.mr q.1 * (M.pw c q.1 q.2 + M.pvInc q.1 q.2))) q

lemma ofReal_upI (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c) {s : ℝ}
    (hs : 0 ≤ s) (p : IState × Path) :
    ENNReal.ofReal (M.upI E c s p) = ∫⁻ τ in Ici (0:ℝ),
      (Iic s).indicator (fun τ => ENNReal.ofReal (M.upW E c τ p)) τ := by
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic s ∩ Ici (0:ℝ) = Icc 0 s by ext; simp [and_comm]]
  unfold upI
  rw [intervalIntegral.integral_of_le hs, ofReal_integral_eq_lintegral_ofReal
    (intervalIntegrable_upW htail hE hc p 0 s).1 (ae_of_all _ fun τ => upW_nonneg hc τ p),
    setLIntegral_congr Ioc_ae_eq_Icc]

/-- **The inequality behind (14) along a path**, by Tonelli and the tangent line at the profile. -/
lemma path_ineq_upper (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c)
    {p : IState × Path} (hI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ)
    (hw : ∀ σ, 0 ≤ σ → M.abar ≤ M.pw c σ p) :
    ∫⁻ τ in Ici (0:ℝ), ENNReal.ofReal (M.Qup E c (τ, p)) ≤
      ∫⁻ s in Ici (0:ℝ), ENNReal.ofReal (exp (-(M.ρ * s)) * M.upD E c s p) *
        muE M.γ (c s p) := by
  have hcm : Measurable fun s => c s p := hc.meas.comp (measurable_id.prodMk measurable_const)
  have hWm : Measurable fun τ => M.upW E c τ p :=
    (measurable_upW hE hc).comp (measurable_id.prodMk measurable_const)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ≥0∞, F = fun τ s =>
      (Iic s).indicator (fun τ => ENNReal.ofReal (M.upW E c τ p)) τ *
        (ENNReal.ofReal (exp (-(M.ρ * s)) * exp (M.gE s)) * muE M.γ (c s p)) := ⟨_, rfl⟩
  have hFm : Measurable (Function.uncurry F) := by
    rw [hF]
    have h1 : Measurable fun q : ℝ × ℝ =>
        (Iic q.2).indicator (fun τ => ENNReal.ofReal (M.upW E c τ p)) q.1 := by
      have e : (fun q : ℝ × ℝ => (Iic q.2).indicator (fun τ => ENNReal.ofReal
          (M.upW E c τ p)) q.1) = fun q => if q.1 ≤ q.2 then ENNReal.ofReal (M.upW E c q.1 p)
            else 0 := by
        funext q; simp [Set.indicator, Set.mem_Iic]
      rw [e]
      exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (ENNReal.measurable_ofReal.comp (hWm.comp measurable_fst)) measurable_const
    have h2 : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (exp (-(M.ρ * q.2)) * exp (M.gE q.2)) * muE M.γ (c q.2 p) :=
      (ENNReal.measurable_ofReal.comp (((measurable_snd.const_mul M.ρ).neg.exp).mul
        (M.continuous_gE.measurable.comp measurable_snd).exp)).mul
        ((measurable_muE M.γ).comp (hcm.comp measurable_snd))
    exact h1.mul h2
  -- the right side as a double integral
  have hR : ∫⁻ s in Ici (0:ℝ), ENNReal.ofReal (exp (-(M.ρ * s)) * M.upD E c s p) *
      muE M.γ (c s p) = ∫⁻ s in Ici (0:ℝ), ∫⁻ τ in Ici (0:ℝ), F τ s := by
    refine setLIntegral_congr_fun measurableSet_Ici (fun s hs => ?_)
    rw [hF, lintegral_mul_const _ (by
      exact (Measurable.indicator (ENNReal.measurable_ofReal.comp hWm) measurableSet_Iic)),
      ← ofReal_upI htail hE hc hs p, ← mul_assoc, ← ENNReal.ofReal_mul (upI_nonneg hE hc s p)]
    unfold upD
    congr 2
    ring
  have hFm' : AEMeasurable (Function.uncurry fun s τ => F τ s)
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ)))) :=
    (hFm.comp measurable_swap).aemeasurable
  rw [hR, lintegral_lintegral_swap (f := fun s τ => F τ s) hFm']
  refine lintegral_mono fun τ => ?_
  -- for a fixed date `τ`
  by_cases hq : (τ, p) ∈ E
  · have hτ := hE.dates _ hq
    obtain ⟨hη, hK⟩ := hE.cons _ hq
    have hcτ : 0 < c τ p := lt_of_lt_of_le hE.pos hη
    have hm := mr_pos htail hτ
    have hW : M.upW E c τ p = c τ p * M.mr τ * exp (-M.gE τ) := by
      unfold upW; rw [indicator_of_mem hq]
    have hWpos : 0 < M.upW E c τ p := by rw [hW]; positivity
    obtain ⟨hPVi, hPV⟩ := budget_from htail hτ (hc.nonneg · p) hI hw
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun s => exp (-(M.ρ * τ)) * M.mr τ *
        ((1 + M.γ) * c τ p ^ (1 - M.γ) * exp (-(M.Th s - M.Th τ)) -
          M.γ * c τ p ^ (-M.γ) * (exp (-(M.R s - M.R τ)) * c s p)) := ⟨_, rfl⟩
    have hΨi : IntegrableOn Ψ (Ioi τ) := by
      rw [hΨ]
      exact (((integrableOn_exp_Th htail hτ).const_mul ((1 + M.γ) * c τ p ^ (1 - M.γ))).sub
        (hPVi.const_mul (M.γ * c τ p ^ (-M.γ)))).const_mul _
    have hΨint : ∫ s in Ioi τ, Ψ s = exp (-(M.ρ * τ)) * ((1 + M.γ) * c τ p ^ (1 - M.γ) -
        M.γ * c τ p ^ (-M.γ) * M.mr τ * ∫ s in Ioi τ, exp (-(M.R s - M.R τ)) * c s p) := by
      rw [hΨ, integral_const_mul, integral_sub
        ((integrableOn_exp_Th htail hτ).const_mul _) (hPVi.const_mul _), integral_const_mul,
        integral_const_mul, M.integral_exp_Th τ]
      field_simp
    have hQ : M.Qup E c (τ, p) ≤ ∫ s in Ioi τ, Ψ s := by
      rw [hΨint]
      unfold Qup
      rw [indicator_of_mem hq]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have h0 : 0 ≤ M.γ * c τ p ^ (-M.γ) * M.mr τ :=
        mul_nonneg (mul_nonneg M.hγ.le (Real.rpow_nonneg hcτ.le _)) hm.le
      nlinarith [mul_le_mul_of_nonneg_left hPV h0]
    calc ENNReal.ofReal (M.Qup E c (τ, p)) ≤ ENNReal.ofReal (∫ s in Ioi τ, Ψ s) :=
          ENNReal.ofReal_le_ofReal hQ
      _ ≤ ∫⁻ s in Ioi τ, ENNReal.ofReal (Ψ s) := ofReal_integral_le_lintegral hΨi
      _ ≤ ∫⁻ s in Ioi τ, F τ s := by
          refine setLIntegral_mono' measurableSet_Ioi (fun s hs => ?_)
          rw [hF]
          simp only
          rw [indicator_of_mem (mem_Iic.mpr (le_of_lt hs))]
          unfold muE
          by_cases hcs : 0 < c s p
          · rw [if_pos hcs, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hWpos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hΨ, hW]
            have := tangent_profile M (τ := τ) (s := s) hcτ hm.le hcs
            simp only at this ⊢
            linarith
          · rw [if_neg hcs, ENNReal.mul_top (by
              rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity),
              ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hWpos)]
            exact le_top
      _ ≤ ∫⁻ s in Ici (0:ℝ), F τ s :=
          lintegral_mono_set (fun s hs => le_trans hτ.1 (le_of_lt hs))
  · unfold Qup
    rw [indicator_of_notMem hq, ENNReal.ofReal_zero]
    exact zero_le

/-! ## Integrating over households -/

lemma measurable_pvInc_joint (M : Model) :
    Measurable fun q : ℝ × (IState × Path) => M.pvInc q.1 q.2 := by
  have hst : Measurable fun q : (ℝ × (IState × Path)) × ℝ => state q.1.2.1.2 q.2 q.1.2.2 :=
    measurable_bool_dep (f := fun b (q : (ℝ × (IState × Path)) × ℝ) => state b q.2 q.1.2.2)
      measurable_fst.snd.fst.snd
      (fun b => measurable_state_comp b measurable_snd measurable_fst.snd.snd)
  have hf : StronglyMeasurable (Function.uncurry fun (q : ℝ × (IState × Path)) (s : ℝ) =>
      if q.1 < s then exp (-(M.R s - M.R q.1)) * M.y (state q.2.1.2 s q.2.2) else 0) := by
    refine Measurable.stronglyMeasurable (Measurable.ite
      (measurableSet_lt measurable_fst.fst measurable_snd) ?_ measurable_const)
    exact ((M.continuous_R.measurable.comp measurable_snd).sub
      (M.continuous_R.measurable.comp measurable_fst.fst)).neg.exp.mul
      ((measurable_from_top (f := M.y)).comp hst)
  have h := (hf.integral_prod_right (ν := volume)).measurable
  convert h using 1
  funext q
  unfold pvInc
  rw [← integral_indicator measurableSet_Ioi]
  rfl

lemma measurable_Qup (hE : M.DevSet c η K E) (hc : IsPPlan c) : Measurable (M.Qup E c) := by
  unfold Qup
  refine Measurable.indicator ?_ hE.meas
  refine ((measurable_fst.const_mul M.ρ).neg.exp).mul ?_
  refine (measurable_const.mul (hc.meas.pow_const _)).sub ?_
  exact ((measurable_const.mul (hc.meas.pow_const _)).mul (M.measurable_mr.comp measurable_fst)).mul
    ((M.measurable_pw_joint hc.meas).add M.measurable_pvInc_joint)

lemma integrable_Qup (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    (hE : M.DevSet c η K E) (hc : IsPPlan c) {K2 : ℝ}
    (hEw : ∀ q ∈ E, M.abar ≤ M.pw c q.1 q.2 ∧ M.pw c q.1 q.2 ≤ K2) :
    Integrable (M.Qup E c) (M.pmeasI ν) := by
  obtain ⟨Cq, hCq⟩ : ∃ Cq, Cq = ((1 + M.γ) * (η ^ (1 - M.γ) + K ^ (1 - M.γ)) +
      M.γ * η ^ (-M.γ) * M.Lth * (|M.abar| + |K2| + M.y true * (M.KR / M.rinf))) *
        exp (M.ρ * M.T) := ⟨_, rfl⟩
  refine Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul Cq)
    (measurable_Qup hE hc).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  unfold Qup
  by_cases hq : q ∈ E
  · rw [indicator_of_mem hq]
    have hτ := hE.dates q hq
    obtain ⟨h1, h2⟩ := hE.cons q hq
    obtain ⟨hw1, hw2⟩ := hEw q hq
    have hcpos : 0 < c q.1 q.2 := lt_of_lt_of_le hE.pos h1
    have hpow : c q.1 q.2 ^ (1 - M.γ) ≤ η ^ (1 - M.γ) + K ^ (1 - M.γ) := by
      rcases le_total 0 (1 - M.γ) with hp | hp
      · have := Real.rpow_le_rpow hcpos.le h2 hp
        have := Real.rpow_nonneg hE.pos.le (1 - M.γ); linarith
      · have := Real.rpow_le_rpow_of_nonpos hE.pos h1 hp
        have := Real.rpow_nonneg (le_trans hE.pos.le hE.le) (1 - M.γ); linarith
    have hneg : c q.1 q.2 ^ (-M.γ) ≤ η ^ (-M.γ) :=
      Real.rpow_le_rpow_of_nonpos hE.pos h1 (by linarith [M.hγ])
    have hm := mr_le htail hτ
    have hm0 := mr_nonneg (M := M) q.1
    have hpv0 := M.pvInc_nonneg q.1 q.2
    have hpv1 := le_trans (pvInc_le htail hτ q.2) (mul_le_mul_of_nonneg_left
      (M.pvUnitM_le htail hτ) (M.y_nonneg true))
    have hW : |M.pw c q.1 q.2 + M.pvInc q.1 q.2| ≤
        |M.abar| + |K2| + M.y true * (M.KR / M.rinf) := by
      rw [abs_le]; constructor
      · have := neg_abs_le M.abar; have := abs_nonneg K2; nlinarith
      · have := le_abs_self K2; have := abs_nonneg M.abar; nlinarith
    have hexp : 1 ≤ exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
      rw [← exp_add]; exact one_le_exp (by nlinarith [M.hρ, hτ.2])
    have hP0 : 0 ≤ c q.1 q.2 ^ (1 - M.γ) := Real.rpow_nonneg hcpos.le _
    have hN0 : 0 ≤ c q.1 q.2 ^ (-M.γ) := Real.rpow_nonneg hcpos.le _
    have hbr : |(1 + M.γ) * c q.1 q.2 ^ (1 - M.γ) - M.γ * c q.1 q.2 ^ (-M.γ) * M.mr q.1 *
        (M.pw c q.1 q.2 + M.pvInc q.1 q.2)| ≤ Cq * exp (-(M.ρ * M.T)) := by
      have hCq' : Cq * exp (-(M.ρ * M.T)) = (1 + M.γ) * (η ^ (1 - M.γ) + K ^ (1 - M.γ)) +
          M.γ * η ^ (-M.γ) * M.Lth * (|M.abar| + |K2| + M.y true * (M.KR / M.rinf)) := by
        rw [hCq, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      rw [hCq']
      refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg (by linarith [M.hγ]) hP0)]
        exact mul_le_mul_of_nonneg_left hpow (by linarith [M.hγ])
      · rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg M.hγ.le hN0) hm0)]
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hneg M.hγ.le) hm hm0
          (mul_nonneg M.hγ.le (Real.rpow_nonneg hE.pos.le _))) hW (abs_nonneg _)
          (mul_nonneg (mul_nonneg M.hγ.le (Real.rpow_nonneg hE.pos.le _)) M.Lth_pos.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hCq0 : 0 ≤ Cq * exp (-(M.ρ * M.T)) := le_trans (abs_nonneg _) hbr
    have hc1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hτ.1])
    calc exp (-(M.ρ * q.1)) * |(1 + M.γ) * c q.1 q.2 ^ (1 - M.γ) - M.γ * c q.1 q.2 ^ (-M.γ) *
          M.mr q.1 * (M.pw c q.1 q.2 + M.pvInc q.1 q.2)|
        ≤ 1 * (Cq * exp (-(M.ρ * M.T))) := mul_le_mul hc1 hbr (abs_nonneg _) zero_le_one
      _ ≤ Cq * exp (-(M.ρ * q.1)) := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [M.hρ, hτ.2])) ?_
          have := exp_pos (-(M.ρ * M.T))
          exact (mul_nonneg_iff_of_pos_right this).mp hCq0
  · rw [indicator_of_notMem hq, norm_zero]
    refine mul_nonneg ?_ (exp_pos _).le
    rw [hCq]
    refine mul_nonneg (add_nonneg ?_ ?_) (exp_pos _).le
    · exact mul_nonneg (by linarith [M.hγ]) (add_nonneg (Real.rpow_nonneg hE.pos.le _)
        (Real.rpow_nonneg (le_trans hE.pos.le hE.le) _))
    · refine mul_nonneg (mul_nonneg (mul_nonneg M.hγ.le (Real.rpow_nonneg hE.pos.le _))
        M.Lth_pos.le) ?_
      have := M.y_nonneg true
      have : 0 ≤ M.KR / M.rinf := div_nonneg (exp_pos _).le M.hrinf.le
      positivity

/-- **The integrated inequality behind (14).** -/
theorem upper_ineq (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hE : M.DevSet c η K E) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) {K2 : ℝ}
    (hEw : ∀ q ∈ E, M.abar ≤ M.pw c q.1 q.2 ∧ M.pw c q.1 q.2 ≤ K2) :
    ∫ q, M.Qup E c q ∂(M.pmeasI ν) ≤ M.LE ν E c := by
  have hQm := measurable_Qup hE hc
  have hQi := integrable_Qup htail (ν := ν) hE hc hEw
  have hRm : Measurable fun q : ℝ × (IState × Path) =>
      ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.upD E c q.1 q.2) * muE M.γ (c q.1 q.2) :=
    (ENNReal.measurable_ofReal.comp ((measurable_fst.const_mul M.ρ).neg.exp.mul
      (measurable_upD hE hc))).mul ((measurable_muE M.γ).comp hc.meas)
  have hlin : ∫⁻ q, ENNReal.ofReal (M.Qup E c q) ∂(M.pmeasI ν) ≤
      ∫⁻ q, ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.upD E c q.1 q.2) * muE M.γ (c q.1 q.2)
        ∂(M.pmeasI ν) := by
    rw [pmeasI, lintegral_prod_symm _ hQm.ennreal_ofReal.aemeasurable,
      lintegral_prod_symm _ hRm.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hf] with p hp
    exact path_ineq_upper htail hE hc (fun σ hσ => (hp σ hσ).1) (fun σ hσ => (hp σ hσ).2)
  have hfin := foc_upDev_lim htail hsupp hE hc hf hJb hopt
  have hLE0 : 0 ≤ M.LE ν E c := integral_nonneg fun q =>
    indicator_nonneg (fun q _ => mul_nonneg (exp_pos _).le (Real.rpow_nonneg (hc.nonneg _ _) _)) q
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hQi]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlin.trans hfin)
  rw [ENNReal.toReal_ofReal hLE0] at h1
  linarith [ENNReal.toReal_nonneg (a := ∫⁻ q, ENNReal.ofReal (-M.Qup E c q) ∂(M.pmeasI ν))]

/-- **The Markov property at every date, integrated over dates.** -/
theorem integral_markov (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {G : ℝ × (IState × Path) → ℝ} (hGm : Measurable G) {C : ℝ} (hGb : ∀ q, |G q| ≤ C)
    (hG0 : ∀ q, q.1 ∉ Icc 0 M.T → G q = 0)
    (hGad : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
      G (τ, (x, ω)) = G (τ, (x, ω'))) :
    ∫ q, G q * M.pvInc q.1 q.2 ∂(M.pmeasI ν) =
      ∫ q, G q * M.Hum (state q.2.1.2 q.1 q.2.2) q.1 ∂(M.pmeasI ν) := by
  obtain ⟨B, hB⟩ : ∃ B, B = C * (M.y true * (M.KR / M.rinf)) * exp (M.ρ * M.T) := ⟨_, rfl⟩
  have hbound : ∀ f : ℝ × (IState × Path) → ℝ, (∀ q, q.1 ∈ Icc 0 M.T → 0 ≤ f q ∧
      f q ≤ M.y true * (M.KR / M.rinf)) → ∀ q, ‖G q * f q‖ ≤ B * exp (-(M.ρ * q.1)) := by
    intro f hf q
    by_cases hq : q.1 ∈ Icc 0 M.T
    · obtain ⟨h0, h1⟩ := hf q hq
      have hC : 0 ≤ C := le_trans (abs_nonneg _) (hGb q)
      have hexp : 1 ≤ exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith [M.hρ, hq.2])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, hB]
      have hY : 0 ≤ M.y true * (M.KR / M.rinf) := le_trans h0 h1
      calc |G q| * f q ≤ C * (M.y true * (M.KR / M.rinf)) := mul_le_mul (hGb q) h1 h0 hC
        _ ≤ C * (M.y true * (M.KR / M.rinf)) * (exp (M.ρ * M.T) * exp (-(M.ρ * q.1))) :=
            le_mul_of_one_le_right (mul_nonneg hC hY) hexp
        _ = _ := by ring
    · rw [hG0 q hq, zero_mul, norm_zero]
      have : 0 ≤ C := le_trans (abs_nonneg _) (hGb q)
      rw [hB]
      have := M.y_nonneg true
      have : 0 ≤ M.KR / M.rinf := div_nonneg (exp_pos _).le M.hrinf.le
      positivity
  have hHm := M.measurable_Hum_pop
  have hi1 : Integrable (fun q : ℝ × (IState × Path) => G q * M.pvInc q.1 q.2) (M.pmeasI ν) :=
    Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul B)
      (hGm.mul M.measurable_pvInc_joint).aestronglyMeasurable
      (ae_of_all _ (hbound _ fun q hq => ⟨M.pvInc_nonneg _ _, le_trans (pvInc_le htail hq _)
        (mul_le_mul_of_nonneg_left (M.pvUnitM_le htail hq) (M.y_nonneg true))⟩))
  have hi2 : Integrable (fun q : ℝ × (IState × Path) =>
      G q * M.Hum (state q.2.1.2 q.1 q.2.2) q.1) (M.pmeasI ν) :=
    Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul B)
      (hGm.mul hHm).aestronglyMeasurable
      (ae_of_all _ (hbound _ fun q hq => ⟨M.Hum_nonneg _ _, le_trans (Hum_le htail hq _)
        (mul_le_mul_of_nonneg_left (M.pvUnitM_le htail hq) (M.y_nonneg true))⟩))
  rw [pmeasI, integral_prod _ hi1, integral_prod _ hi2]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  by_cases hτ : τ ∈ Icc 0 M.T
  · exact markov_pvInc htail hτ (hGm.comp (measurable_const.prodMk measurable_id))
      (fun p => hGb (τ, p)) (fun x ω ω' hn hn' hs => hGad τ hτ.1 x ω ω' hn hn' hs)
  · simp only [hG0 (τ, _) hτ, zero_mul, integral_zero]

/-- On a deviation set where `c > m_r (a + H)`, the set is null. -/
theorem upper_null (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hE : M.DevSet c η K E) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) {K2 : ℝ}
    (hEw : ∀ q ∈ E, M.abar ≤ M.pw c q.1 q.2 ∧ M.pw c q.1 q.2 ≤ K2)
    (hEbad : ∀ q ∈ E, M.mr q.1 * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1) <
      c q.1 q.2) :
    M.pmeasI ν E = 0 := by
  have h1 := upper_ineq htail hsupp hE hc hf hJb hopt hEw
  -- the weight of the Markov step
  obtain ⟨G, hG⟩ : ∃ G : ℝ × (IState × Path) → ℝ, G = E.indicator fun q =>
      exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ) * M.mr q.1 := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact (((measurable_fst.const_mul M.ρ).neg.exp.mul (hc.meas.pow_const _)).mul
      (M.measurable_mr.comp measurable_fst)).indicator hE.meas
  have hGb : ∀ q, |G q| ≤ η ^ (-M.γ) * M.Lth := by
    intro q
    rw [hG]
    by_cases hq : q ∈ E
    · rw [indicator_of_mem hq]
      have hτ := hE.dates q hq
      have hcpos : 0 < c q.1 q.2 := lt_of_lt_of_le hE.pos (hE.cons q hq).1
      have hneg : c q.1 q.2 ^ (-M.γ) ≤ η ^ (-M.γ) :=
        Real.rpow_le_rpow_of_nonpos hE.pos (hE.cons q hq).1 (by linarith [M.hγ])
      have hm := mr_le htail hτ
      have hm0 := mr_nonneg (M := M) q.1
      have hc1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hτ.1])
      rw [abs_of_nonneg (by positivity)]
      calc exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ) * M.mr q.1
          ≤ 1 * η ^ (-M.γ) * M.Lth :=
            mul_le_mul (mul_le_mul hc1 hneg (Real.rpow_nonneg hcpos.le _) zero_le_one) hm hm0
              (mul_nonneg zero_le_one (Real.rpow_nonneg hE.pos.le _))
        _ = η ^ (-M.γ) * M.Lth := by ring
    · rw [indicator_of_notMem hq, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hE.pos.le _) M.Lth_pos.le
  have hG0 : ∀ q, q.1 ∉ Icc 0 M.T → G q = 0 := by
    intro q hq
    rw [hG, indicator_of_notMem]
    exact fun h => hq (hE.dates q h)
  have hGad : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
      G (τ, (x, ω)) = G (τ, (x, ω')) := by
    intro τ hτ x ω ω' hn hn' hs
    rw [hG]
    by_cases hq : (τ, (x, ω)) ∈ E
    · have hq' := (hE.adapted τ hτ x ω ω' hn hn' hs).mp hq
      rw [indicator_of_mem hq, indicator_of_mem hq']
      simp only
      rw [hc.adapted τ hτ x ω ω' hn hn' hs]
    · have hq' : (τ, (x, ω')) ∉ E := fun h => hq ((hE.adapted τ hτ x ω ω' hn hn' hs).mpr h)
      rw [indicator_of_notMem hq, indicator_of_notMem hq']
  have hmk := integral_markov htail (ν := ν) hGm hGb hG0 hGad
  -- the final integrand, positive on `E`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × (IState × Path) → ℝ, Φ = E.indicator fun q =>
      exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ) *
        (c q.1 q.2 - M.mr q.1 * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1)) :=
    ⟨_, rfl⟩
  have hLEi := integrable_LE hE hc (ν := ν)
  have hQi := integrable_Qup htail (ν := ν) hE hc hEw
  have hi1 : Integrable (fun q : ℝ × (IState × Path) => G q * M.pvInc q.1 q.2) (M.pmeasI ν) := by
    refine Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul
      (η ^ (-M.γ) * M.Lth * (M.y true * (M.KR / M.rinf)) * exp (M.ρ * M.T)))
      (hGm.mul M.measurable_pvInc_joint).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    by_cases hq : q.1 ∈ Icc 0 M.T
    · have hpv := le_trans (pvInc_le htail hq q.2) (mul_le_mul_of_nonneg_left
        (M.pvUnitM_le htail hq) (M.y_nonneg true))
      have hexp : 1 ≤ exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith [M.hρ, hq.2])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.pvInc_nonneg _ _)]
      have hC0 : 0 ≤ η ^ (-M.γ) * M.Lth := le_trans (abs_nonneg _) (hGb q)
      have hY : 0 ≤ M.y true * (M.KR / M.rinf) := le_trans (M.pvInc_nonneg _ _) hpv
      calc |G q| * M.pvInc q.1 q.2 ≤ η ^ (-M.γ) * M.Lth * (M.y true * (M.KR / M.rinf)) :=
            mul_le_mul (hGb q) hpv (M.pvInc_nonneg _ _) hC0
        _ ≤ η ^ (-M.γ) * M.Lth * (M.y true * (M.KR / M.rinf)) *
            (exp (M.ρ * M.T) * exp (-(M.ρ * q.1))) := le_mul_of_one_le_right (by positivity) hexp
        _ = _ := by ring
    · rw [hG0 q hq, zero_mul, norm_zero]
      have := Real.rpow_nonneg hE.pos.le (-M.γ)
      have := M.Lth_pos
      have := M.y_nonneg true
      have : 0 ≤ M.KR / M.rinf := div_nonneg (exp_pos _).le M.hrinf.le
      positivity
  have hHm := M.measurable_Hum_pop
  have hi2 : Integrable (fun q : ℝ × (IState × Path) =>
      G q * M.Hum (state q.2.1.2 q.1 q.2.2) q.1) (M.pmeasI ν) := by
    refine Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul
      (η ^ (-M.γ) * M.Lth * (M.y true * (M.KR / M.rinf)) * exp (M.ρ * M.T)))
      (hGm.mul hHm).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    by_cases hq : q.1 ∈ Icc 0 M.T
    · have hH := le_trans (Hum_le htail hq (state q.2.1.2 q.1 q.2.2))
        (mul_le_mul_of_nonneg_left (M.pvUnitM_le htail hq) (M.y_nonneg true))
      have hexp : 1 ≤ exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith [M.hρ, hq.2])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.Hum_nonneg _ _)]
      have hC0 : 0 ≤ η ^ (-M.γ) * M.Lth := le_trans (abs_nonneg _) (hGb q)
      have hY : 0 ≤ M.y true * (M.KR / M.rinf) := le_trans (M.Hum_nonneg _ _) hH
      calc |G q| * M.Hum (state q.2.1.2 q.1 q.2.2) q.1 ≤
            η ^ (-M.γ) * M.Lth * (M.y true * (M.KR / M.rinf)) :=
            mul_le_mul (hGb q) hH (M.Hum_nonneg _ _) hC0
        _ ≤ η ^ (-M.γ) * M.Lth * (M.y true * (M.KR / M.rinf)) *
            (exp (M.ρ * M.T) * exp (-(M.ρ * q.1))) := le_mul_of_one_le_right (by positivity) hexp
        _ = _ := by ring
    · rw [hG0 q hq, zero_mul, norm_zero]
      have := Real.rpow_nonneg hE.pos.le (-M.γ)
      have := M.Lth_pos
      have := M.y_nonneg true
      have : 0 ≤ M.KR / M.rinf := div_nonneg (exp_pos _).le M.hrinf.le
      positivity
  have hid : ∀ q, M.Qup E c q - E.indicator (fun q => exp (-(M.ρ * q.1)) *
      c q.1 q.2 ^ (1 - M.γ)) q = M.γ * Φ q + M.γ * (G q * M.Hum (state q.2.1.2 q.1 q.2.2) q.1 -
        G q * M.pvInc q.1 q.2) := by
    intro q
    unfold Qup
    rw [hΦ, hG]
    by_cases hq : q ∈ E
    · simp only [indicator_of_mem hq]
      have hcpos : 0 < c q.1 q.2 := lt_of_lt_of_le hE.pos (hE.cons q hq).1
      rw [← rpow_neg_mul_self hcpos]
      ring
    · simp only [indicator_of_notMem hq]; ring
  have hΦi : Integrable Φ (M.pmeasI ν) := by
    have := ((hQi.sub hLEi).sub ((hi2.sub hi1).const_mul M.γ)).div_const M.γ
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply]
    rw [div_eq_iff M.hγ.ne']
    linarith [hid q]
  have hint : M.γ * ∫ q, Φ q ∂(M.pmeasI ν) ≤ 0 := by
    have e : ∫ q, (M.Qup E c q - E.indicator (fun q => exp (-(M.ρ * q.1)) *
        c q.1 q.2 ^ (1 - M.γ)) q) ∂(M.pmeasI ν) = M.γ * ∫ q, Φ q ∂(M.pmeasI ν) := by
      simp_rw [hid]
      have hA1 : Integrable (fun q => M.γ * Φ q) (M.pmeasI ν) := hΦi.const_mul _
      have hA2 : Integrable (fun q => M.γ * (G q * M.Hum (state q.2.1.2 q.1 q.2.2) q.1 -
          G q * M.pvInc q.1 q.2)) (M.pmeasI ν) := (hi2.sub hi1).const_mul _
      rw [integral_add hA1 hA2, integral_const_mul, integral_const_mul, integral_sub hi2 hi1, hmk,
        sub_self, mul_zero, add_zero]
    rw [← e, integral_sub hQi hLEi]
    unfold LE at h1
    linarith
  have hΦ0 : 0 ≤ Φ := fun q => by
    rw [hΦ]
    refine indicator_nonneg (fun q hq => ?_) q
    have hcpos : 0 < c q.1 q.2 := lt_of_lt_of_le hE.pos (hE.cons q hq).1
    exact mul_nonneg (mul_nonneg (exp_pos _).le (Real.rpow_nonneg hcpos.le _))
      (by linarith [hEbad q hq])
  have hle0 : ∫ q, Φ q ∂(M.pmeasI ν) ≤ 0 := by
    by_contra h; push Not at h; nlinarith [M.hγ]
  have hzero : ∫ q, Φ q ∂(M.pmeasI ν) = 0 := le_antisymm hle0 (integral_nonneg hΦ0)
  rw [integral_eq_zero_iff_of_nonneg hΦ0 hΦi] at hzero
  -- `Φ > 0` on `E`
  have hsub : E ⊆ {q | Φ q ≠ 0} := by
    intro q hq
    rw [mem_ofPred_eq, hΦ, indicator_of_mem hq]
    have hcpos : 0 < c q.1 q.2 := lt_of_lt_of_le hE.pos (hE.cons q hq).1
    exact (mul_pos (mul_pos (exp_pos _) (Real.rpow_pos_of_pos hcpos _))
      (by linarith [hEbad q hq])).ne'
  exact measure_mono_null hsub (by
    rw [Filter.EventuallyEq, ae_iff] at hzero
    simpa using hzero)

/-- **Lemma 20, the upper bound (14).** Let `c` be the optimal plan of the problem on `[0, ∞)`
(which is the optimal plan of `J_r` on `[0, T]`, `MFGExistence/LinkT.lean`). For almost every date
`t ∈ [0, T]` and almost every household,
`c(t) ≤ m_r(t) (a(t) + H_{j(t),r}(t))`. -/
theorem lemma20_upper (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      c q.1 q.2 ≤ M.mr q.1 * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1) := by
  have hpw := M.measurable_pw_joint hc.meas
  have hHm := M.measurable_Hum_pop
  have hstate : ∀ τ, 0 ≤ τ → ∀ (x : IState) (ω ω' : Path), SameHist τ ω ω' →
      state x.2 τ ω = state x.2 τ ω' := fun τ hτ x ω ω' hs =>
    state_eq_of_sameHist hs ⟨hτ, le_rfl⟩ x.2
  -- the bad set and the null set where wealth is below the limit
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set (ℝ × (IState × Path)), Bad = {q | q.1 ∈ Icc 0 M.T ∧
      M.mr q.1 * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1) < c q.1 q.2} :=
    ⟨_, rfl⟩
  have hN : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2 := by
    have hm : MeasurableSet {q : ℝ × (IState × Path) | 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2} := by
      have e : {q : ℝ × (IState × Path) | 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2} =
          {q | q.1 < 0} ∪ {q | M.abar ≤ M.pw c q.1 q.2} := by
        ext q
        simp only [mem_ofPred_eq, mem_union]
        constructor
        · intro h
          by_cases h0 : 0 ≤ q.1
          · exact Or.inr (h h0)
          · exact Or.inl (not_le.mp h0)
        · rintro (h | h) h0
          · exact absurd h0 (not_le.mpr h)
          · exact h
      rw [e]
      exact (measurableSet_lt measurable_fst measurable_const).union
        (measurableSet_le measurable_const hpw)
    rw [pmeasI, Measure.ae_prod_iff_ae_ae hm]
    refine ae_of_all _ fun σ => ?_
    filter_upwards [hf] with p hp hσ using (hp σ hσ).2
  -- the deviation sets
  obtain ⟨En, hEn⟩ : ∃ En : ℕ → Set (ℝ × (IState × Path)), En = fun n : ℕ => Bad ∩
      {q | 1 / ((n : ℝ) + 1) ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ (n : ℝ) + 1 ∧
        M.abar ≤ M.pw c q.1 q.2 ∧ M.pw c q.1 q.2 ≤ (n : ℝ) + 1} := ⟨_, rfl⟩
  have hBadm : MeasurableSet Bad := by
    rw [hBad]
    exact (measurable_fst measurableSet_Icc).inter (measurableSet_lt
      ((M.measurable_mr.comp measurable_fst).mul (hpw.add hHm)) hc.meas)
  have hnull : ∀ n, M.pmeasI ν (En n) = 0 := by
    intro n
    have hn1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have hmeas : MeasurableSet (En n) := by
      rw [hEn]
      exact hBadm.inter ((measurableSet_le measurable_const hc.meas).inter
        ((measurableSet_le hc.meas measurable_const).inter
        ((measurableSet_le measurable_const hpw).inter (measurableSet_le hpw measurable_const))))
    have hadapt : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
        ((τ, (x, ω)) ∈ En n ↔ (τ, (x, ω')) ∈ En n) := by
      intro τ hτ x ω ω' hn hn' hs
      rw [hEn, hBad]
      simp only [mem_inter_iff, mem_ofPred_eq]
      rw [hc.adapted τ hτ x ω ω' hn hn' hs, M.pw_adapted hc hτ x hn hn' hs,
        hstate τ hτ x ω ω' hs]
    have hdates : ∀ q ∈ En n, q.1 ∈ Icc 0 M.T := fun q hq => by
      rw [hEn, hBad] at hq; exact hq.1.1
    have hcons : ∀ q ∈ En n, 1 / ((n : ℝ) + 1) ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ (n : ℝ) + 1 :=
      fun q hq => by rw [hEn] at hq; exact ⟨hq.2.1, hq.2.2.1⟩
    have hle : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ hn1]
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hDev : M.DevSet c (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (En n) :=
      ⟨hmeas, hadapt, hdates, hcons, by positivity, hle⟩
    exact upper_null htail hsupp hDev hc hf hJb hopt (K2 := (n : ℝ) + 1)
      (fun q hq => by rw [hEn] at hq; exact ⟨hq.2.2.2.1, hq.2.2.2.2⟩)
      (fun q hq => by rw [hEn, hBad] at hq; exact hq.1.2)
  have hcover : Bad ⊆ {q | ¬ (0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2)} ∪ ⋃ n, En n := by
    intro q hq
    rw [hBad] at hq
    by_cases hw : 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2
    · right
      have hw' := hw hq.1.1
      have hpos := mul_pos (mr_pos htail hq.1) (M.add_Hum_pos htail hq.1
        (state q.2.1.2 q.1 q.2.2) hw')
      have hcpos : 0 < c q.1 q.2 := lt_trans hpos hq.2
      obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt hcpos
      obtain ⟨n2, hn2⟩ := exists_nat_ge (c q.1 q.2)
      obtain ⟨n3, hn3⟩ := exists_nat_ge (M.pw c q.1 q.2)
      refine mem_iUnion.mpr ⟨n1 + n2 + n3, ?_⟩
      rw [hEn]
      refine ⟨by rw [hBad]; exact hq, ?_, ?_, hw', ?_⟩
      · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn1.le
        push_cast; linarith [(Nat.cast_nonneg n2 : (0:ℝ) ≤ n2), (Nat.cast_nonneg n3 : (0:ℝ) ≤ n3)]
      · push_cast; linarith [(Nat.cast_nonneg n1 : (0:ℝ) ≤ n1), (Nat.cast_nonneg n3 : (0:ℝ) ≤ n3)]
      · push_cast; linarith [(Nat.cast_nonneg n1 : (0:ℝ) ≤ n1), (Nat.cast_nonneg n2 : (0:ℝ) ≤ n2)]
    · left; exact hw
  have hBnull : M.pmeasI ν Bad = 0 := by
    refine measure_mono_null hcover (measure_union_null ?_ (measure_iUnion_null hnull))
    rw [ae_iff] at hN
    exact hN
  rw [ae_iff]
  refine measure_mono_null (fun q hq => ?_) hBnull
  simp only [mem_ofPred_eq, not_imp, not_le] at hq
  rw [hBad]
  exact hq

end Model

end MFG.Household
