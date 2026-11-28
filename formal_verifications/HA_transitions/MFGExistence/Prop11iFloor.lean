import MFGExistence.Prop11iShift
import MFGExistence.Lemma20LowerGt
import MFGExistence.Stability

/-!
# Proposition 11 (i): a positive floor on consumption near the starting date

The proof of Proposition 11 (i): "take the household's optimal plan from `(a, j, t)`. Its wealth
moves at bounded speed, so it stays above `a̲ + (a - a̲)/2` on `[t, t + τ]` for a fixed small `τ`,
and its consumption stays above a positive constant there. When `γ ≥ 1` the lower bound (15)
gives `c* ≥ m_r (a - a̲)/2`. When `γ < 1` the first inequality of Lemma 7 gives
`c* ≥ m_r b (b/(Ā + H̄))^p` with `b = (a - a̲)/2`."

* `floor_pop`: for the optimal plan of a population on `[0, ∞)`, consumption is at least a
  positive constant wherever wealth is at least `a̲ + η` on `[0, T]` (from `lemma20_lower` when
  `γ ≥ 1` and from `lemma7` when `γ < 1`, with `m_r` bounded below on `[0, T]`, wealth bounded
  above by Lemma 19 (i) and human wealth bounded above);
* `wealth_near_start`: wealth over a short time, when consumption is bounded;
* `opt_state_floor`: the optimal plan from `(a, j, t)` with `a > a̲`, its wealth above
  `a̲ + (a - a̲)/2` and its consumption above a positive constant on `[0, τ₀]`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

/-! ## A floor where wealth is above the limit -/

section Floor

variable {M : Model}

/-- An almost sure statement about households holds at almost every date as well. -/
lemma ae_prod_of_ae_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite ν] {P : β → Prop} (h : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ z ∂(μ.prod ν), P z.2 := by
  rw [ae_iff] at h ⊢
  have e : {z : α × β | ¬P z.2} = univ ×ˢ {y | ¬P y} := by ext z; simp
  rw [e, Measure.prod_prod, h, mul_zero]

/-- **A floor on optimal consumption where wealth is above the limit.** For the optimal plan of
the problem on `[0, ∞)`, consumption is at least a positive constant at almost every date of
`[0, T]` at which wealth is at least `a̲ + η`. -/
theorem floor_pop (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) {η : ℝ} (hη : 0 < η) :
    ∃ cl : ℝ, 0 < cl ∧ ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      M.abar + η ≤ M.pw c q.1 q.2 → cl ≤ c q.1 q.2 := by
  have hmm : ∀ τ ∈ Icc 0 M.T, M.mmin ≤ M.mr τ := fun τ hτ => M.mr_ge htail hτ
  rcases le_or_gt 1 M.γ with hγ | hγ
  · refine ⟨M.mmin * η, mul_pos M.mmin_pos hη, ?_⟩
    filter_upwards [lemma20_lower htail hsupp hγ hc hf hJb hopt] with q hq hτ hw
    have h1 := hq hτ
    have hm := hmm q.1 hτ
    have : M.mmin * η ≤ M.mr q.1 * (M.pw c q.1 q.2 - M.abar) :=
      mul_le_mul hm (by linarith) hη.le (le_trans M.mmin_pos.le hm)
    linarith
  · -- `γ < 1`: the first inequality of Lemma 7
    set p := (1 - M.γ) / M.γ with hp
    have hp0 : 0 ≤ p := div_nonneg (by linarith) M.hγ.le
    set W := exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) with hW
    set Z := W + M.y true * (M.KR / M.rinf) with hZ
    have hW0 : 0 ≤ W := mul_nonneg (exp_pos _).le
      (add_nonneg (le_max_right _ _) (mul_nonneg (M.y_nonneg true) M.hT.le))
    have hKR : 0 < M.KR := exp_pos _
    have hZ0 : 0 < Z := by
      have := mul_pos (M.y_pos true) (div_pos hKR M.hrinf)
      linarith
    refine ⟨M.mmin * η * (η / Z) ^ p, mul_pos (mul_pos M.mmin_pos hη)
      (rpow_pos_of_pos (div_pos hη hZ0) _), ?_⟩
    have hwb : ∀ᵐ q ∂(M.pmeasI ν), ∀ σ ∈ Icc 0 M.T, M.pw c σ q.2 ≤ W := by
      refine st_ae_pmeasI_of_ae (P := fun p => ∀ σ ∈ Icc 0 M.T, M.pw c σ p ≤ W) ?_
      filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hp hA σ hσ
      exact (M.lemma19_i_path (le_max_right A0 0) (le_trans hA.2 (le_max_left A0 0))
        (c := sec c p.1) (ω := p.2) (j := p.1.2) (fun s => hc.nonneg s _)
        (hp M.T M.hT.le).1).1 σ hσ
    have hfl : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ q.1 → M.abar ≤ M.pw c q.1 q.2 := by
      have := st_ae_pmeasI_of_ae (M := M) (ν := ν)
        (P := fun p => ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ ∧
          M.abar ≤ M.pw c σ p) hf
      filter_upwards [this] with q hq h0
      exact (hq q.1 h0).2
    filter_upwards [lemma7 htail hsupp hγ hc hf hJb hopt, hwb, hfl] with q hq hqw hqf hτ hw
    have h1 := (hq hτ).1
    have hm := hmm q.1 hτ
    have hpw := hqw q.1 hτ
    have hab := hqf hτ.1
    have hHum : M.Hum (state q.2.1.2 q.1 q.2.2) q.1 ≤ M.y true * (M.KR / M.rinf) :=
      le_trans (Hum_le htail hτ _) (mul_le_mul_of_nonneg_left (M.pvUnitM_le htail hτ)
        (M.y_nonneg true))
    have hzpos : 0 < M.zH c q := by
      unfold zH; exact M.add_Hum_pos htail hτ _ hab
    have hzle : M.zH c q ≤ Z := by unfold zH; linarith
    have hratio : η / Z ≤ (M.pw c q.1 q.2 - M.abar) / M.zH c q :=
      le_trans (div_le_div_of_nonneg_left hη.le hzpos hzle)
        (div_le_div_of_nonneg_right (by linarith) hzpos.le)
    have hrp : (η / Z) ^ p ≤ ((M.pw c q.1 q.2 - M.abar) / M.zH c q) ^ p :=
      rpow_le_rpow (div_nonneg hη.le hZ0.le) hratio hp0
    have hprod : M.mmin * η ≤ M.mr q.1 * (M.pw c q.1 q.2 - M.abar) :=
      mul_le_mul hm (by linarith) hη.le (le_trans M.mmin_pos.le hm)
    have := mul_le_mul hprod hrp (rpow_nonneg (div_nonneg hη.le hZ0.le) _)
      (mul_nonneg (le_trans M.mmin_pos.le hm) (by linarith))
    linarith

end Floor

/-! ## Wealth near the starting date -/

variable (M : Model)

/-- **Wealth over a short time.** If consumption is at most `K` on `[0, σ]`, wealth at `σ`
above the limit is at least `e^{-r̂σ}(a - a̲) - |a̲|(e^{r̂σ} - 1) - e^{2r̂σ} K σ`. -/
lemma wealth_near_start {t a σ K : ℝ} (hσ : 0 ≤ σ) (ha : M.abar ≤ a) {j : Bool}
    {c : ℝ → Path → ℝ} {ω : Path} (hc0 : ∀ τ, 0 ≤ c τ ω)
    (hI : IntervalIntegrable (fun τ => c τ ω) volume 0 σ)
    (hK : ∀ᵐ τ ∂(volume.restrict (Icc 0 σ)), c τ ω ≤ K) :
    exp (-(M.rhat * σ)) * (a - M.abar) - (-M.abar) * (exp (M.rhat * σ) - 1) -
      exp (M.rhat * σ) * (exp (M.rhat * σ) * K * σ) ≤ wealth M.y (M.Dt t) a j c σ ω - M.abar := by
  have hDb : ∀ τ ∈ Icc 0 σ, |M.Dt t τ| ≤ M.rhat * σ := by
    intro τ hτ
    have h := M.R_lip (t + τ) t
    rw [show t + τ - t = τ by ring, abs_of_nonneg hτ.1] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hτ.2 M.rhat_nonneg)
  have hE := continuous_exp.comp (M.continuous_Dt t).neg
  have hIy : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * M.y (state j τ ω)) volume 0 σ :=
    M.intervalIntegrable_ey_t t j ω 0 σ
  have hIc : IntervalIntegrable (fun τ => exp (-M.Dt t τ) * c τ ω) volume 0 σ :=
    hI.continuousOn_mul hE.continuousOn
  have hsplit : ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω) =
      (∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * c τ ω := by
    rw [← intervalIntegral.integral_sub hIy hIc]
    congr 1; funext τ; ring
  have hy0 : 0 ≤ ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * M.y (state j τ ω) :=
    intervalIntegral.integral_nonneg hσ fun τ _ => mul_nonneg (exp_pos _).le (M.y_nonneg _)
  have hc0' : 0 ≤ ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * c τ ω :=
    intervalIntegral.integral_nonneg hσ fun τ _ => mul_nonneg (exp_pos _).le (hc0 τ)
  have hcK : ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * c τ ω ≤ exp (M.rhat * σ) * K * σ := by
    have hmono := intervalIntegral.integral_mono_ae_restrict hσ hIc
      (intervalIntegrable_const (c := exp (M.rhat * σ) * K)) (by
        filter_upwards [hK, ae_restrict_mem measurableSet_Icc] with τ hτ hτI
        have h1 : exp (-M.Dt t τ) ≤ exp (M.rhat * σ) :=
          exp_le_exp.mpr (by linarith [neg_abs_le (M.Dt t τ), hDb τ hτI])
        exact mul_le_mul h1 hτ (hc0 τ) (exp_pos _).le)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm σ] at hmono
  have hD1 := hDb σ ⟨hσ, le_rfl⟩
  have hEl : exp (-(M.rhat * σ)) ≤ exp (M.Dt t σ) :=
    exp_le_exp.mpr (by linarith [neg_abs_le (M.Dt t σ)])
  have hEu : exp (M.Dt t σ) ≤ exp (M.rhat * σ) :=
    exp_le_exp.mpr (by linarith [le_abs_self (M.Dt t σ)])
  unfold wealth
  rw [hsplit]
  set E := exp (M.Dt t σ)
  set Iy := ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * M.y (state j τ ω)
  set Ic := ∫ τ in (0:ℝ)..σ, exp (-M.Dt t τ) * c τ ω
  have hab0 : 0 ≤ -M.abar := by linarith [M.habar]
  have t1 : exp (-(M.rhat * σ)) * (a - M.abar) ≤ E * (a - M.abar) :=
    mul_le_mul_of_nonneg_right hEl (by linarith)
  have t2 : M.abar * (exp (M.rhat * σ) - 1) ≤ M.abar * (E - 1) :=
    mul_le_mul_of_nonpos_left (by linarith) M.habar
  have t3 : E * Ic ≤ exp (M.rhat * σ) * (exp (M.rhat * σ) * K * σ) :=
    mul_le_mul hEu hcK hc0' (exp_pos _).le
  have t4 : 0 ≤ E * Iy := mul_nonneg (exp_pos _).le hy0
  have expand : E * (a + (Iy - Ic)) - M.abar =
      E * (a - M.abar) + M.abar * (E - 1) + E * Iy - E * Ic := by ring
  rw [expand]
  linarith

/-! ## The optimal plan from a state: floor and wealth near the start -/

/-- **The optimal plan from a state, near the starting date.** For `t < T` and `a > a̲`, the
optimal plan from `(a, j, t)` (the section of the optimal plan of the shifted problem, as in
`exists_opt_state`) keeps wealth above `a̲ + (a - a̲)/2` and consumption above a positive
constant `c̲` on `[0, τ₀]`, for some `τ₀ ∈ (0, T - t]`; its consumption is at most a constant `K`
on `[0, T - t]` (the upper bound (14)). -/
theorem opt_state_floor {t a : ℝ} (ht : t < M.T) (ha : M.abar < a) (j : Bool) :
    ∃ c : ℝ → IState × Path → ℝ, IsPPlan c ∧ (M.shiftM t ht).PFeasI (Measure.dirac (a, j)) c ∧
      (M.shiftM t ht).JI (Measure.dirac (a, j)) c ≠ ⊥ ∧
      (M.shiftM t ht).JI (Measure.dirac (a, j)) c = (M.shiftM t ht).VI (Measure.dirac (a, j)) ∧
      M.Feasible t a j (sec c (a, j)) ∧ M.obj t a j (sec c (a, j)) = M.v j a t ∧
      ∃ τ₀ cl K : ℝ, 0 < τ₀ ∧ τ₀ ≤ M.T - t ∧ 0 < cl ∧ 0 < K ∧
        (∀ᵐ p ∂(M.meas j (M.T - t)), p.1 ∈ Icc 0 τ₀ → cl ≤ sec c (a, j) p.1 p.2) ∧
        (∀ᵐ p ∂(M.meas j (M.T - t)), sec c (a, j) p.1 p.2 ≤ K) ∧
        (∀ᵐ ω ∂(M.P j), ∀ σ ∈ Icc 0 τ₀,
          M.abar + (a - M.abar) / 2 ≤ wealth M.y (M.Dt t) a j (sec c (a, j)) σ ω) := by
  set S := M.shiftM t ht with hS
  set x : IState := (a, j) with hx
  have htail : S.Tail := shiftM_tail ht
  have hsupp : S.Supp (Measure.dirac x) a := by
    unfold Supp; rw [ae_dirac_eq]; exact ⟨ha.le, le_rfl⟩
  obtain ⟨c, hcP, hcFI, hcB, hcV, hcF, hcO⟩ := exists_opt_state ht ha.le j
  refine ⟨c, hcP, hcFI, hcB, hcV, hcF, hcO, ?_⟩
  set b := a - M.abar with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set K := S.Cbar a with hK
  have hKpos : 0 < K := by
    rw [hK]; unfold Cbar
    refine mul_pos S.Lth_pos (add_pos_of_nonneg_of_pos (mul_nonneg (exp_pos _).le
      (add_nonneg (le_max_right _ _) (mul_nonneg (S.y_nonneg true) S.hT.le))) ?_)
    exact mul_pos (S.y_pos true) (div_pos (exp_pos _) S.hrinf)
  -- a time `τ₀` over which the bound of `wealth_near_start` stays above `b / 2`
  set φ : ℝ → ℝ := fun σ => exp (-(M.rhat * σ)) * b - (-M.abar) * (exp (M.rhat * σ) - 1) -
    exp (M.rhat * σ) * (exp (M.rhat * σ) * K * σ) with hφ
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  have hφ0 : φ 0 = b := by rw [hφ]; simp
  have hev : ∀ᶠ σ in 𝓝 (0:ℝ), b / 2 < φ σ :=
    continuousAt_const.eventually_lt hφc.continuousAt (by rw [hφ0]; linarith)
  obtain ⟨δ, hδ, hδφ⟩ := Metric.eventually_nhds_iff.mp hev
  have hTt : 0 < M.T - t := sub_pos.mpr ht
  set τ₀ := min (δ / 2) (M.T - t) with hτ₀
  have hτ₀pos : 0 < τ₀ := lt_min (half_pos hδ) hTt
  have hτ₀T : τ₀ ≤ M.T - t := min_le_right _ _
  have hφτ : ∀ σ ∈ Icc 0 τ₀, b / 2 < φ σ := by
    intro σ hσ
    refine hδφ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
    exact lt_of_le_of_lt (le_trans hσ.2 (min_le_left _ _)) (half_lt_self hδ)
  -- the population statements, transferred to the household `x`
  have hpI : S.pmeasI (Measure.dirac x) =
      ((volume.restrict (Ici (0:ℝ))).prod (M.P j)).map (embX x) :=
    prod_dirac (M := S) _ x
  have hcons := st_cons_bound htail hsupp hcP hcFI hcB hcV
  rw [hpI, (measurableEmbedding_embX x).ae_map_iff] at hcons
  have hcons' := ae_ae_swap hcons
  obtain ⟨cl, hcl, hfloor⟩ := floor_pop htail hsupp hcP hcFI hcB hcV (half_pos hb0)
  rw [hpI, (measurableEmbedding_embX x).ae_map_iff] at hfloor
  -- wealth near the start
  have hwealth : ∀ᵐ ω ∂(M.P j), ∀ σ ∈ Icc 0 τ₀,
      M.abar + b / 2 ≤ wealth M.y (M.Dt t) a j (sec c x) σ ω := by
    filter_upwards [hcF, hcons'] with ω ⟨hI, _⟩ hω σ hσ
    have hσT : σ ≤ M.T - t := le_trans hσ.2 hτ₀T
    have hKσ : ∀ᵐ τ ∂(volume.restrict (Icc 0 σ)), sec c x τ ω ≤ K := by
      have hsub : Icc (0:ℝ) σ ⊆ Ici 0 := fun τ hτ => hτ.1
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hω,
        ae_restrict_mem measurableSet_Icc] with τ hτ hτI
      exact hτ ⟨hτI.1, le_trans hτI.2 hσT⟩
    have hIσ : IntervalIntegrable (fun τ => sec c x τ ω) volume 0 σ := by
      refine hI.mono_set ?_
      rw [uIcc_of_le hσ.1, uIcc_of_le hTt.le]
      exact Icc_subset_Icc le_rfl hσT
    have h := M.wealth_near_start (t := t) (j := j) hσ.1 ha.le
      (fun τ => hcP.nonneg τ _) hIσ hKσ
    have h2 := hφτ σ hσ
    rw [hφ] at h2
    simp only at h2
    rw [← hb] at h
    linarith
  have hmeas_eq : M.meas j (M.T - t) =
      ((volume.restrict (Ici (0:ℝ))).prod (M.P j)).restrict (Icc 0 (M.T - t) ×ˢ univ) := by
    rw [meas, ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr Icc_subset_Ici_self]
  have hupper : ∀ᵐ p ∂(M.meas j (M.T - t)), sec c x p.1 p.2 ≤ K := by
    have h1 : ∀ᵐ p ∂(M.meas j (M.T - t)), p.1 ∈ Icc 0 (M.T - t) → sec c x p.1 p.2 ≤ K := by
      rw [hmeas_eq]; exact ae_restrict_of_ae hcons
    filter_upwards [h1, M.ae_meas_mem j (M.T - t)] with p hp hpI
    exact hp hpI
  refine ⟨τ₀, cl, K, hτ₀pos, hτ₀T, hcl, hKpos, ?_, hupper, hwealth⟩
  -- the floor, on the dates and paths of the household problem
  have hmeasQ : MeasurableSet {p : ℝ × Path | p.1 ∈ Icc 0 τ₀ → cl ≤ sec c x p.1 p.2} := by
    have h1 : MeasurableSet {p : ℝ × Path | p.1 ∈ Icc 0 τ₀} := measurable_fst measurableSet_Icc
    have h2 : MeasurableSet {p : ℝ × Path | cl ≤ sec c x p.1 p.2} :=
      measurableSet_le measurable_const (hcP.isPlan_sec x).meas
    have e : {p : ℝ × Path | p.1 ∈ Icc 0 τ₀ → cl ≤ sec c x p.1 p.2} =
        {p | p.1 ∈ Icc 0 τ₀}ᶜ ∪ {p | cl ≤ sec c x p.1 p.2} := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]; exact h1.compl.union h2
  have hall : ∀ᵐ p ∂((volume.restrict (Ici (0:ℝ))).prod (M.P j)),
      p.1 ∈ Icc 0 τ₀ → cl ≤ sec c x p.1 p.2 := by
    filter_upwards [hfloor, ae_prod_of_ae_snd (μ := volume.restrict (Ici (0:ℝ))) hwealth]
      with p hp hw hpτ
    have hpT : p.1 ∈ Icc 0 (M.T - t) := ⟨hpτ.1, le_trans hpτ.2 hτ₀T⟩
    refine hp hpT ?_
    change M.abar + b / 2 ≤ wealth M.y (S.Dt 0) x.1 x.2 (sec c x) p.1 p.2
    rw [shiftM_wealth ht hpT]
    exact hw p.1 hpτ
  rw [hmeas_eq]
  exact ae_restrict_of_ae hall

end Model

end MFG.Household
