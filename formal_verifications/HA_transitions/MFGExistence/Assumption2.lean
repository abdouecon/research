import MFGExistence.Prop11iMain

/-!
# Assumption 2 (regularity), as stated in Section 5.3 of the paper (v13, with v14's addition)

For every continuous rate path that equals `r∞` after `T` and each income state `j`, with
`μ_j = ∂ₐ v_j` and `ξ = ρ - r + ∂ₐ c`:

* (a) `∂ₐv_j`, `∂ₐ²v_j`, `∂ₐ³v_j`, `∂ₜv_j`, `∂ₜ∂ₐv_j` and `∂ₜ∂ₐ²v_j` exist and are continuous on
  `(0, ∞) × [0, T)`, and `∂ₐv_j` extends continuously to `[0, ∞) × [0, T)` (this last clause is
  the one proposed for v14, item 5c of `PAPER_V14_NOTES.md`);
* (b) `∂ₐ²v_j < 0` there, and the consumption function `c_j(·, t)` is concave;
* (c) for every direction `h`, `μ_j`, `∂ₐμ_j` and `∂ₜμ_j` are differentiable in `ε` at `ε = 0`
  along the rate paths `r + ε h`, and the derivative `ζ_j` of `μ_j` is continuously
  differentiable on `(0, ∞) × [0, T)`, with partial derivatives equal to the derivatives in `ε`
  of `∂ₐμ_j` and `∂ₜμ_j`;
* (d) for every such `h` and every household at `(a, j)` at date `t`, with `τ_δ` the first date at
  which its wealth falls to `δ ∈ (0, a)`,
  `E_t[e^{-∫_t^{τ_δ} ξ} |ζ(τ_δ)| 1{τ_δ < T}] → 0` as `δ → 0`, along its optimal path.

`Assumption2` states exactly this. Rate paths are models with the economic primitives of `P` and
any band (`Primitives.SameEcon`): the paper's assumption concerns every continuous rate path, and
every bounded path lies in some band. Two readings are weaker than the paper's words, so that
the Lean hypothesis is implied by the paper's: at `t = 0` the derivatives in `t` are only asked to
extend continuously from `t > 0` (the paper's one-sided derivatives at `t = 0` are such
extensions), and the directions `h` in (c) and (d) are continuous on `[0, T]` and vanish after `T`
(`Direction`), so that `r + ε h` is again a continuous rate path, for which `∂ₜμ` exists by (a).

The file also defines the objects of Lemma 15 along the household's path from `(a, j)` at date
`t` under a plan `c`: wealth `Xp`, the rate `ξ` along the path `xip`, the discount factor
`Dsc = e^{-∫ξ}`, the first elapsed time at which wealth is at most `δ` (`hit`), the kernel
`Gker`, `G_t(t + σ) = E[e^{-∫₀^σ ξ} N(t + σ) 1{t + σ < τ}]`, and Dynkin's formula (`DynkinLt`),
which `Dynkin15.lean` proves.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Primitives

/-- The states above the limit before the terminal date, `(a̲, ∞) × (0, T)`. -/
def Dom (P : Primitives) : Set (ℝ × ℝ) := Ioi P.abar ×ˢ Ioo 0 P.T

lemma isOpen_Dom (P : Primitives) : IsOpen P.Dom := isOpen_Ioi.prod isOpen_Ioo

lemma rlo_le_rhi (P : Primitives) : P.rlo ≤ P.rhi := P.hlo.trans P.hhi

/-- The states of Assumption 2: wealth above the limit and dates in `[0, T)`. -/
def DomC (P : Primitives) : Set (ℝ × ℝ) := Ioi P.abar ×ˢ Ico 0 P.T

lemma Dom_subset_DomC (P : Primitives) : P.Dom ⊆ P.DomC :=
  prod_mono subset_rfl Ioo_subset_Ico_self

/-- Two sets of primitives describe the same economy: they differ at most in the band of rates
`[r_lo, r_hi]`, which only constrains the rate paths a model may carry. -/
def SameEcon (Q P : Primitives) : Prop :=
  Q.y = P.y ∧ Q.lam = P.lam ∧ Q.ρ = P.ρ ∧ Q.γ = P.γ ∧ Q.abar = P.abar ∧ Q.rinf = P.rinf ∧ Q.T = P.T

lemma SameEcon.refl (P : Primitives) : P.SameEcon P :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma SameEcon.symm {P Q : Primitives} (h : Q.SameEcon P) : P.SameEcon Q :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.symm⟩

lemma SameEcon.trans {P Q S : Primitives} (h1 : S.SameEcon Q) (h2 : Q.SameEcon P) :
    S.SameEcon P :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2⟩

/-- The width by which `widenP` enlarges the band, `w = z̲ / (2 |a̲| + 2)`, small enough that the
widened band stays below the debt service ceiling. -/
noncomputable def wband (P : Primitives) : ℝ := P.zlo / (2 * (-P.abar) + 2)

lemma wband_pos (P : Primitives) : 0 < P.wband := by
  unfold wband
  have := P.habar
  exact div_pos P.zlo_pos (by linarith)

/-- The primitives with the band widened by `w` on each side. -/
noncomputable def widenP (P : Primitives) : Primitives where
  y := P.y
  lam := P.lam
  ρ := P.ρ
  γ := P.γ
  abar := P.abar
  rinf := P.rinf
  T := P.T
  rlo := P.rlo - P.wband
  rhi := P.rhi + P.wband
  hy1 := P.hy1
  hy12 := P.hy12
  hlam := P.hlam
  hγ := P.hγ
  hρ := P.hρ
  habar := P.habar
  hrinf := P.hrinf
  hrinfρ := P.hrinfρ
  hT := P.hT
  hlo := by have := P.wband_pos; have := P.hlo; linarith
  hhi := by have := P.wband_pos; have := P.hhi; linarith
  hceil := by
    have hz := P.zlo_pos
    have ha := P.habar
    have hc := P.hceil
    have hw : P.wband * (2 * (-P.abar) + 2) = P.zlo := by
      unfold wband; exact div_mul_cancel₀ _ (by linarith)
    have hzl : P.zlo = P.y false + P.rhi * P.abar := rfl
    nlinarith [P.wband_pos]

lemma widenP_sameEcon (P : Primitives) : P.widenP.SameEcon P :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Primitives

namespace Model

variable (M : Model)

/-! ## Derivatives of the value function along the coordinates -/

/-- `∂ₜ v_j(a, t)`. -/
noncomputable def vtime (j : Bool) (a t : ℝ) : ℝ := deriv (fun s => (M.v j a s).toReal) t

/-- `∂ₐ² v_j(a, t) = ∂ₐ μ_j(a, t)`, with `μ = ∂ₐ v` the marginal value of wealth. -/
noncomputable def vderiv2 (j : Bool) (a t : ℝ) : ℝ := deriv (fun x => M.vderiv j x t) a

/-- `∂ₜ μ_j(a, t) = ∂ₜ ∂ₐ v_j(a, t)`. -/
noncomputable def vmixed (j : Bool) (a t : ℝ) : ℝ := deriv (fun s => M.vderiv j a s) t

/-- `∂ₐ³ v_j(a, t) = ∂ₐ² μ_j(a, t)`. -/
noncomputable def vderiv3 (j : Bool) (a t : ℝ) : ℝ := deriv (fun x => M.vderiv2 j x t) a

/-- `∂ₐ ∂ₜ μ_j(a, t)`. -/
noncomputable def vmixed2 (j : Bool) (a t : ℝ) : ℝ := deriv (fun x => M.vmixed j x t) a

/-- `∂ₐ c_j(a, t)`, the marginal propensity to consume out of wealth. -/
noncomputable def cderiv (j : Bool) (a t : ℝ) : ℝ := deriv (fun x => M.cfun j x t) a

/-- The saving rule `s_j(a, t) = y_j + r(t) a - c_j(a, t)`. -/
noncomputable def saving (j : Bool) (a t : ℝ) : ℝ := M.y j + M.r t * a - M.cfun j a t

/-- `ξ_j(a, t) = ρ - r(t) + ∂ₐ c_j(a, t)`. -/
noncomputable def xi (j : Bool) (a t : ℝ) : ℝ := M.ρ - M.r t + M.cderiv j a t

/-- `N = ∂ₐ(a μ) = μ + a ∂ₐ μ`, which is `u'(c) + a u''(c) ∂ₐ c`. -/
noncomputable def Nfun (j : Bool) (a t : ℝ) : ℝ := M.vderiv j a t + a * M.vderiv2 j a t

/-- `∂ₐ N = 2 ∂ₐ μ + a ∂ₐ² μ`. -/
noncomputable def Nda (j : Bool) (a t : ℝ) : ℝ := 2 * M.vderiv2 j a t + a * M.vderiv3 j a t

/-- `∂ₜ N = ∂ₜ μ + a ∂ₜ ∂ₐ μ`. -/
noncomputable def Ndt (j : Bool) (a t : ℝ) : ℝ := M.vmixed j a t + a * M.vmixed2 j a t

/-- The generator of the household's state with killing at the rate `ξ`, applied to `f` with
partial derivatives `fa` in wealth and `ft` in time:
`∂ₜ f + s_j ∂ₐ f + λ_j (f_{-j} - f_j) - ξ_j f`. -/
noncomputable def gen (f fa ft : Bool → ℝ → ℝ → ℝ) (j : Bool) (a t : ℝ) : ℝ :=
  ft j a t + M.saving j a t * fa j a t + M.lam j * (f (!j) a t - f j a t) -
    M.xi j a t * f j a t

/-! ## Rate paths and their perturbations -/

/-- A rate path continuous on `[0, T]` and equal to `r∞` after `T`, the rate paths of
Assumption 2, Definition 12 and Section 5.3. -/
def ContPath : Prop := M.Tail ∧ ContinuousOn M.r (Icc 0 M.T)

/-- The rate path lies strictly inside the band, so that small perturbations stay in it. -/
def Inner : Prop := ∃ η > 0, ∀ s, M.rlo + η ≤ M.r s ∧ M.r s ≤ M.rhi - η

/-- A direction in which to perturb a rate path: measurable, bounded, continuous on `[0, T]` and
zero after `T`, so that the perturbed paths are again continuous rate paths. -/
structure Direction (T : ℝ) (h : ℝ → ℝ) : Prop where
  meas : Measurable h
  bdd : ∃ K, ∀ s, |h s| ≤ K
  cont : ContinuousOn h (Icc 0 T)
  tail : ∀ s, T < s → h s = 0

/-- The rate path `r + ε h`, clipped to the band; for a rate path strictly inside the band and
small `ε`, nothing is clipped. -/
noncomputable def perturb (h : ℝ → ℝ) (hh : Measurable h) (ε : ℝ) : Model where
  toPrimitives := M.toPrimitives
  r := fun s => max M.rlo (min M.rhi (M.r s + ε * h s))
  hr_meas := measurable_const.max (measurable_const.min (M.hr_meas.add (measurable_const.mul hh)))
  hr_lo := fun _ => le_max_left _ _
  hr_hi := fun _ => max_le M.rlo_le_rhi (min_le_left _ _)

/-- The model with the same rate path and the band widened by `w` (`Primitives.widenP`). The rate
path lies strictly inside the widened band (`widen_inner`), and the value function does not
depend on the band (`v_congr_econ`). -/
noncomputable def widen : Model where
  toPrimitives := M.toPrimitives.widenP
  r := M.r
  hr_meas := M.hr_meas
  hr_lo := fun s => by
    have := M.hr_lo s; have := M.wband_pos
    change M.rlo - M.wband ≤ M.r s; linarith
  hr_hi := fun s => by
    have := M.hr_hi s; have := M.wband_pos
    change M.r s ≤ M.rhi + M.wband; linarith

/-- **The rate path `r + ε h`**, as a model with the widened band (clipped to it, which for
`|ε| sup |h| ≤ w` clips nothing). -/
noncomputable def pert (h : ℝ → ℝ) (hh : Measurable h) (ε : ℝ) : Model := M.widen.perturb h hh ε

/-! ## Models with the same economy -/

/-- **The value function does not depend on the band**: two models with the same economy and the
same rate path have the same value function. -/
lemma v_congr_econ {M1 M2 : Model} (h : M1.toPrimitives.SameEcon M2.toPrimitives)
    (hr : M1.r = M2.r) : M1.v = M2.v := by
  obtain ⟨⟨y1, lam1, ρ1, γ1, abar1, rinf1, T1, rlo1, rhi1, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    r1, _, _, _⟩ := M1
  obtain ⟨⟨y2, lam2, ρ2, γ2, abar2, rinf2, T2, rlo2, rhi2, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    r2, _, _, _⟩ := M2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only at hr
  subst hr
  rfl

lemma vderiv_congr_econ {M1 M2 : Model} (h : M1.toPrimitives.SameEcon M2.toPrimitives)
    (hr : M1.r = M2.r) : M1.vderiv = M2.vderiv := by
  funext j a t; unfold vderiv; rw [v_congr_econ h hr]

lemma cfun_congr_econ {M1 M2 : Model} (h : M1.toPrimitives.SameEcon M2.toPrimitives)
    (hr : M1.r = M2.r) : M1.cfun = M2.cfun := by
  funext j a t; unfold cfun; rw [vderiv_congr_econ h hr, h.2.2.2.1]

lemma widen_sameEcon : M.widen.toPrimitives.SameEcon M.toPrimitives :=
  M.toPrimitives.widenP_sameEcon

lemma widen_r : M.widen.r = M.r := rfl

lemma v_widen : M.widen.v = M.v := v_congr_econ M.widen_sameEcon rfl

lemma vderiv_widen : M.widen.vderiv = M.vderiv := vderiv_congr_econ M.widen_sameEcon rfl

lemma cfun_widen : M.widen.cfun = M.cfun := cfun_congr_econ M.widen_sameEcon rfl

/-- The rate path lies strictly inside the widened band. -/
lemma widen_inner : M.widen.Inner :=
  ⟨M.wband, M.wband_pos, fun s => ⟨by
    have := M.hr_lo s; change M.rlo - M.wband + M.wband ≤ M.r s; linarith, by
    have := M.hr_hi s; change M.r s ≤ M.rhi + M.wband - M.wband; linarith⟩⟩

lemma widen_contPath (hM : M.ContPath) : M.widen.ContPath := hM

/-! ## The regularity the proof of Lemma 15 works with

`Regular`, `MixedDeriv`, `ThirdDeriv` and `RateDeriv` collect the facts the pointwise steps of
the proof of Lemma 15 use (`Lemma15PDE.lean`, `HJBClassical.lean`). They are not hypotheses of
the results of the paper: `Assumption2Facts.lean` derives all of them from `Assumption2`, with
Schwarz's theorem for the mixed derivatives. -/

/-- The regularity of the value function the PDE steps use, for the primitives `P`: for every
continuous rate path, `v_j(·, t)` is twice differentiable above the limit at every date of
`[0, T)` (`twice`), `v_j` is continuously differentiable on `(a̲, ∞) × (0, T)` and `∂ₐ² v_j` is
continuous there (`smooth`), `c_j(·, t)` is concave (`concave`), and consumption at each state is
differentiable in the rate path (`rate`, for rate paths strictly inside the band). -/
structure Regular (P : Primitives) : Prop where
  twice : ∀ M : Model, M.toPrimitives = P → M.ContPath → ∀ j, ∀ a t, P.abar < a →
    t ∈ Ico 0 P.T → HasDerivAt (fun x => M.vderiv j x t) (M.vderiv2 j a t) a
  smooth : ∀ M : Model, M.toPrimitives = P → M.ContPath → ∀ j,
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal) P.Dom ∧
      ContinuousOn (fun p : ℝ × ℝ => M.vderiv2 j p.1 p.2) P.Dom
  concave : ∀ M : Model, M.toPrimitives = P → M.ContPath → ∀ j, ∀ t ∈ Ico 0 P.T,
    ConcaveOn ℝ (Ioi P.abar) (fun a => M.cfun j a t)
  rate : ∀ M : Model, M.toPrimitives = P → M.ContPath → M.Inner →
    ∀ h, Direction P.T h → ∀ (hh : Measurable h) j a t, P.abar < a → t ∈ Ico 0 P.T →
      DifferentiableAt ℝ (fun ε => (M.perturb h hh ε).cfun j a t) 0

/-- **The mixed derivative.** For every continuous rate path, at every state above the limit
before `T`, `∂ₐ v_j` is differentiable in `t`, `∂ₜ v_j` is differentiable in `a`, and
`∂ₜ ∂ₐ v = ∂ₐ ∂ₜ v`. Part (a) of Assumption 2 and Schwarz's theorem give it. -/
def MixedDeriv (P : Primitives) : Prop :=
  ∀ M : Model, M.toPrimitives = P → M.ContPath → ∀ j, ∀ p ∈ P.Dom,
    HasDerivAt (fun s => M.vderiv j p.1 s) (M.vmixed j p.1 p.2) p.2 ∧
      HasDerivAt (fun x => M.vtime j x p.2) (M.vmixed j p.1 p.2) p.1

/-- **The derivative in the rate path, jointly with the derivatives in `a` and `t`.** In the
direction `h`, `μ = ∂ₐ v` is differentiable in the rate path at the states of `S` (with
derivative `ζ`), so are `∂ₐ μ` and `∂ₜ μ` above the limit before `T` (with derivatives `ζa` and
`ζt`), and these are the partial derivatives of `ζ`. Part (c) of Assumption 2. -/
def RateDeriv (h : ℝ → ℝ) (hh : Measurable h) (ζ ζa ζt : Bool → ℝ → ℝ → ℝ) : Prop :=
  ∀ j, (∀ a s, M.abar < a → s ∈ Ico 0 M.T →
      HasDerivAt (fun ε => (M.perturb h hh ε).vderiv j a s) (ζ j a s) 0) ∧
    ∀ p ∈ M.Dom,
      HasDerivAt (fun ε => (M.perturb h hh ε).vderiv2 j p.1 p.2) (ζa j p.1 p.2) 0 ∧
      HasDerivAt (fun ε => (M.perturb h hh ε).vmixed j p.1 p.2) (ζt j p.1 p.2) 0 ∧
      HasDerivAt (fun x => ζ j x p.2) (ζa j p.1 p.2) p.1 ∧
      HasDerivAt (fun s => ζ j p.1 s) (ζt j p.1 p.2) p.2

/-- **The third derivative in wealth.** For every continuous rate path, at every state above the
limit before `T`, `∂ₐ³ v` exists, `∂ₜ μ` is differentiable in `a`, `∂ₐ μ` is differentiable in
`t`, and `∂ₐ ∂ₜ μ = ∂ₜ ∂ₐ μ`. Part (a) of Assumption 2 and Schwarz's theorem give it. -/
def ThirdDeriv (P : Primitives) : Prop :=
  ∀ M : Model, M.toPrimitives = P → M.ContPath → ∀ j, ∀ p ∈ P.Dom,
    HasDerivAt (fun x => M.vderiv2 j x p.2) (M.vderiv3 j p.1 p.2) p.1 ∧
      HasDerivAt (fun x => M.vmixed j x p.2) (M.vmixed2 j p.1 p.2) p.1 ∧
      HasDerivAt (fun s => M.vderiv2 j p.1 s) (M.vmixed2 j p.1 p.2) p.2

/-! ## The household's path -/

variable (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)

/-- Wealth at elapsed time `σ` of the household that starts from `(a, j)` at date `t` and follows
the plan `c`. -/
noncomputable def Xp (σ : ℝ) (ω : Path) : ℝ := wealth M.y (M.Dt t) a j c σ ω

/-- The value of `f` at the household's state at elapsed time `σ`. -/
noncomputable def along (f : Bool → ℝ → ℝ → ℝ) (σ : ℝ) (ω : Path) : ℝ :=
  f (state j σ ω) (M.Xp t a j c σ ω) (t + σ)

/-- The rate `ξ = ρ - r + ∂ₐ c` along the path, with `∂ₐ c` counted above the limit before `T`. -/
noncomputable def xip (σ : ℝ) (ω : Path) : ℝ :=
  M.ρ - M.r (t + σ) +
    M.Dom.indicator (fun q => M.cderiv (state j σ ω) q.1 q.2) (M.Xp t a j c σ ω, t + σ)

/-- The discount factor `e^{-∫₀^σ ξ}` along the path. -/
noncomputable def Dsc (σ : ℝ) (ω : Path) : ℝ := exp (-∫ u in (0 : ℝ)..σ, M.xip t a j c u ω)

/-- The first elapsed time in `[0, σ₁]` at which wealth is at most `δ`, and `σ₁` if there is
none. -/
noncomputable def hit (δ σ1 : ℝ) (ω : Path) : ℝ :=
  sInf ({σ ∈ Icc 0 σ1 | M.Xp t a j c σ ω ≤ δ} ∪ {σ1})

/-- Wealth is at most `δ` at some elapsed time of `[0, σ₁]`. -/
def Reach (δ σ1 : ℝ) (ω : Path) : Prop := ∃ σ ∈ Icc 0 σ1, M.Xp t a j c σ ω ≤ δ

/-- The household is above the limit throughout `[0, σ]`, that is `t + σ < τ`, with `τ` the first
date at the limit. -/
def Alive (σ : ℝ) (ω : Path) : Prop := ∀ u ∈ Icc 0 σ, M.abar < M.Xp t a j c u ω

/-- **The kernel of Lemma 15** at elapsed time `σ`, that is at the date `s = t + σ`:
`G_t(s) = E_t[e^{-∫_t^s ξ} N(s) 1{s < τ}]`. -/
noncomputable def Gker (σ : ℝ) : ℝ :=
  ∫ ω, {ω | M.Alive t a j c σ ω}.indicator
    (fun ω => M.Dsc t a j c σ ω * M.along t a j c M.Nfun σ ω) ω ∂(M.P j)

/-- **Dynkin's formula** for `f`, with partial derivatives `fa` and `ft`, along the path of the
household that starts from `(a, j)` at date `t` and follows `c`, stopped when wealth first reaches
`δ ∈ (0, a)` or at an elapsed time `σ₁ < T - t`: the discounted value of `f` at the stopping time
is `f_j(a, t)` plus the expected integral of the discounted generator, and all terms are
integrable. `Dynkin15.lean` proves it along the optimal path (`dynkinAt_of_feedback`). -/
def DynkinAt (f fa ft : Bool → ℝ → ℝ → ℝ) : Prop :=
  ∀ δ, 0 < δ → δ < a → ∀ σ1 ∈ Ico 0 (M.T - t),
    (∀ᵐ ω ∂(M.P j), IntervalIntegrable
      (fun σ => M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω) volume 0
        (M.hit t a j c δ σ1 ω)) ∧
    Integrable (fun ω => ∫ σ in (0 : ℝ)..(M.hit t a j c δ σ1 ω),
      M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω) (M.P j) ∧
    Integrable (fun ω => M.Dsc t a j c (M.hit t a j c δ σ1 ω) ω *
      M.along t a j c f (M.hit t a j c δ σ1 ω) ω) (M.P j) ∧
    ∫ ω, M.Dsc t a j c (M.hit t a j c δ σ1 ω) ω *
        M.along t a j c f (M.hit t a j c δ σ1 ω) ω ∂(M.P j) =
      f j a t + ∫ ω, (∫ σ in (0 : ℝ)..(M.hit t a j c δ σ1 ω),
        M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω) ∂(M.P j)

/-- Wealth falls to `δ` before `T`: it is at most `δ` at some elapsed time of `[0, T - t)`. -/
def ReachLt (δ : ℝ) (ω : Path) : Prop := ∃ σ ∈ Ico 0 (M.T - t), M.Xp t a j c σ ω ≤ δ

/-- **The quantity of part (d) of Assumption 2** for `f`:
`E_t[e^{-∫_t^{τ_δ} ξ} |f(τ_δ)| 1{τ_δ < T}]`, with `τ_δ` the first date at which wealth falls to
`δ` (`hit δ (T - t)` in elapsed time). -/
noncomputable def limTerm (f : Bool → ℝ → ℝ → ℝ) (δ : ℝ) : ℝ :=
  ∫ ω, {ω | M.ReachLt t a j c δ ω}.indicator
    (fun ω => M.Dsc t a j c (M.hit t a j c δ (M.T - t) ω) ω *
      |M.along t a j c f (M.hit t a j c δ (M.T - t) ω) ω|) ω ∂(M.P j)

/-! ## Assumption 2 -/

/-- **Assumption 2 (regularity)**, exactly as stated in Section 5.3 of the paper (v13), for the
economy `P`. For every continuous rate path that equals `r∞` after `T` (every model `M` with the
economic primitives of `P`, in any band, with `M.ContPath`) and each income state `j`:

* (a) `∂ₐv_j`, `∂ₐ²v_j`, `∂ₐ³v_j` (`deriv_a`, `cont_a`; `∂ₐv_j = vderiv` exists by
  Proposition 11 (i)), and `∂ₜv_j`, `∂ₜ∂ₐv_j`, `∂ₜ∂ₐ²v_j` (`deriv_t`) exist and are continuous on
  `(a̲, ∞) × [0, T)`, and `∂ₐv_j` extends continuously to `[a̲, ∞) × [0, T)` (`ext_a`); the
  derivatives in `t` are asked to exist for `t > 0` and to extend continuously to `t = 0`;
* (b) `∂ₐ²v_j < 0` there (`neg_a2`), and `c_j(·, t)` is concave (`concave`);
* (c) for every direction `h`, `μ_j = ∂ₐv_j`, `∂ₐμ_j` and `∂ₜμ_j` are differentiable in `ε` at
  `ε = 0` along `r + ε h` (`pert`), with derivatives `ζ_j`, `ζa_j` and `ζt_j`, and `ζ_j` is
  continuously differentiable on `(a̲, ∞) × [0, T)` with partial derivatives `ζa_j` and `ζt_j`;
* (d) for every household at `(a, j)` at date `t` and every optimal plan `c` from there,
  `E_t[e^{-∫_t^{τ_δ} ξ} |ζ(τ_δ)| 1{τ_δ < T}] → 0` as `δ → 0` (`limTerm`).

Section 5.3 has `a̲ = 0`, where `(a̲, ∞) = (0, ∞)`. -/
structure Assumption2 (P : Primitives) : Prop where
  deriv_a : ∀ M : Model, M.toPrimitives.SameEcon P → M.ContPath → ∀ j, ∀ p ∈ M.DomC,
    HasDerivAt (fun x => M.vderiv j x p.2) (M.vderiv2 j p.1 p.2) p.1 ∧
      HasDerivAt (fun x => M.vderiv2 j x p.2) (M.vderiv3 j p.1 p.2) p.1
  cont_a : ∀ M : Model, M.toPrimitives.SameEcon P → M.ContPath → ∀ j,
    ContinuousOn (fun p : ℝ × ℝ => M.vderiv j p.1 p.2) M.DomC ∧
      ContinuousOn (fun p : ℝ × ℝ => M.vderiv2 j p.1 p.2) M.DomC ∧
      ContinuousOn (fun p : ℝ × ℝ => M.vderiv3 j p.1 p.2) M.DomC
  ext_a : ∀ M : Model, M.toPrimitives.SameEcon P → M.ContPath → ∀ j,
    ∃ m : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (Ici M.abar ×ˢ Ico 0 M.T) ∧
      ∀ p ∈ M.DomC, m p.1 p.2 = M.vderiv j p.1 p.2
  deriv_t : ∀ M : Model, M.toPrimitives.SameEcon P → M.ContPath → ∀ j,
    ∃ vt vat va2t : ℝ → ℝ → ℝ,
      (∀ p ∈ M.Dom, HasDerivAt (fun s => (M.v j p.1 s).toReal) (vt p.1 p.2) p.2 ∧
        HasDerivAt (fun s => M.vderiv j p.1 s) (vat p.1 p.2) p.2 ∧
        HasDerivAt (fun s => M.vderiv2 j p.1 s) (va2t p.1 p.2) p.2) ∧
      ContinuousOn (fun p : ℝ × ℝ => vt p.1 p.2) M.DomC ∧
      ContinuousOn (fun p : ℝ × ℝ => vat p.1 p.2) M.DomC ∧
      ContinuousOn (fun p : ℝ × ℝ => va2t p.1 p.2) M.DomC
  neg_a2 : ∀ M : Model, M.toPrimitives.SameEcon P → M.ContPath → ∀ j, ∀ p ∈ M.DomC,
    M.vderiv2 j p.1 p.2 < 0
  concave : ∀ M : Model, M.toPrimitives.SameEcon P → M.ContPath → ∀ j, ∀ t ∈ Ico 0 M.T,
    ConcaveOn ℝ (Ioi M.abar) (fun a => M.cfun j a t)
  rate : ∀ M : Model, M.toPrimitives.SameEcon P → M.ContPath → ∀ h (hd : Direction M.T h),
    ∃ ζ ζa ζt : Bool → ℝ → ℝ → ℝ, ∀ j,
      (∀ p ∈ M.DomC,
        HasDerivAt (fun ε => (M.pert h hd.meas ε).vderiv j p.1 p.2) (ζ j p.1 p.2) 0 ∧
        HasDerivAt (fun ε => (M.pert h hd.meas ε).vderiv2 j p.1 p.2) (ζa j p.1 p.2) 0) ∧
      (∀ p ∈ M.Dom,
        HasDerivAt (fun ε => (M.pert h hd.meas ε).vmixed j p.1 p.2) (ζt j p.1 p.2) 0) ∧
      (∀ p ∈ M.DomC, HasDerivAt (fun x => ζ j x p.2) (ζa j p.1 p.2) p.1) ∧
      (∀ p ∈ M.Dom, HasDerivAt (fun s => ζ j p.1 s) (ζt j p.1 p.2) p.2) ∧
      ContinuousOn (fun p : ℝ × ℝ => ζ j p.1 p.2) M.DomC ∧
      ContinuousOn (fun p : ℝ × ℝ => ζa j p.1 p.2) M.DomC ∧
      ContinuousOn (fun p : ℝ × ℝ => ζt j p.1 p.2) M.DomC ∧
      ∀ t ∈ Ico 0 M.T, ∀ a, M.abar < a → ∀ c, IsPlan c → M.Feasible t a j c →
        M.obj t a j c = M.v j a t → Tendsto (M.limTerm t a j c ζ) (𝓝[>] 0) (𝓝 0)

end Model

end MFG.Household
