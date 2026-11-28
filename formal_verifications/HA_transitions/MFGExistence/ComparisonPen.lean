import MFGExistence.ComparisonBound

/-!
# The doubling penalties of the proof of Theorem 23 and their derivatives
-/

namespace MFG.Comparison

open Real

variable (S : Setup)

/-- The penalty seen by the subsolution at `p = (x,t)`, with the supersolution's point `q = (z,s)`
fixed: `((z-x-ε)/ε)² + ((t-s)/δ)² + β e^{Γ(T-t)} ψ(x)`. -/
noncomputable def Setup.pen1 (ε δ β : ℝ) (q p : ℝ × ℝ) : ℝ :=
  ((q.1 - p.1 - ε) / ε) ^ 2 + ((p.2 - q.2) / δ) ^ 2 + β * exp (S.Γ * (S.T - p.2)) * S.ψ p.1

/-- The penalty seen by the supersolution at `q = (z,s)`, with `p = (x,t)` fixed. -/
noncomputable def pen2 (ε δ : ℝ) (p q : ℝ × ℝ) : ℝ :=
  -((q.1 - p.1 - ε) / ε) ^ 2 - ((p.2 - q.2) / δ) ^ 2

lemma Setup.pen1_contDiff (ε δ β : ℝ) (q : ℝ × ℝ) : ContDiff ℝ 1 (S.pen1 ε δ β q) := by
  unfold Setup.pen1 Setup.ψ; fun_prop

lemma pen2_contDiff (ε δ : ℝ) (p : ℝ × ℝ) : ContDiff ℝ 1 (pen2 ε δ p) := by
  unfold pen2; fun_prop

lemma Setup.dx_pen1 {ε δ β : ℝ} (hε : ε ≠ 0) (q p : ℝ × ℝ) :
    dx (S.pen1 ε δ β q) p = -2 * (q.1 - p.1 - ε) / ε ^ 2 + β * exp (S.Γ * (S.T - p.2)) := by
  apply dx_eq (((S.pen1_contDiff ε δ β q).differentiable one_ne_zero) p)
  unfold Setup.pen1 Setup.ψ
  have h1 : HasDerivAt (fun x : ℝ => ((q.1 - x - ε) / ε) ^ 2)
      (2 * ((q.1 - p.1 - ε) / ε) * (-1 / ε)) p.1 := by
    have := (((hasDerivAt_id p.1).const_sub q.1).sub_const ε).div_const ε |>.pow 2
    convert this using 1
    · funext x; simp [id]
    · simp [id] <;> ring
  have h3 : HasDerivAt (fun x : ℝ => β * exp (S.Γ * (S.T - p.2)) * (1 + S.ν + x))
      (β * exp (S.Γ * (S.T - p.2)) * 1) p.1 :=
    ((hasDerivAt_id p.1).const_add (1 + S.ν)).const_mul _
  convert (h1.add_const (((p.2 - q.2) / δ) ^ 2)).add h3 using 1
  field_simp <;> ring

lemma Setup.dt_pen1 {ε δ β : ℝ} (hδ : δ ≠ 0) (q p : ℝ × ℝ) :
    dt (S.pen1 ε δ β q) p =
      2 * (p.2 - q.2) / δ ^ 2 - β * S.Γ * exp (S.Γ * (S.T - p.2)) * S.ψ p.1 := by
  apply dt_eq (((S.pen1_contDiff ε δ β q).differentiable one_ne_zero) p)
  unfold Setup.pen1
  have h2 : HasDerivAt (fun t : ℝ => ((t - q.2) / δ) ^ 2) (2 * ((p.2 - q.2) / δ) * (1 / δ)) p.2 := by
    have := (((hasDerivAt_id p.2).sub_const q.2).div_const δ).pow 2
    convert this using 1
    · funext x; simp [id]
    · simp [id] <;> ring
  have h3 : HasDerivAt (fun t : ℝ => β * exp (S.Γ * (S.T - t)) * S.ψ p.1)
      (β * (exp (S.Γ * (S.T - p.2)) * (S.Γ * (-1))) * S.ψ p.1) p.2 := by
    have := (((hasDerivAt_id p.2).const_sub S.T).const_mul S.Γ).exp
    have := (this.const_mul β).mul_const (S.ψ p.1)
    convert this using 1
    · funext x; simp [id]
    · simp [id] <;> ring
  convert (h2.const_add (((q.1 - p.1 - ε) / ε) ^ 2)).add h3 using 1
  field_simp <;> ring

lemma dx_pen2 {ε δ : ℝ} (hε : ε ≠ 0) (p q : ℝ × ℝ) :
    dx (pen2 ε δ p) q = -2 * (q.1 - p.1 - ε) / ε ^ 2 := by
  apply dx_eq (((pen2_contDiff ε δ p).differentiable one_ne_zero) q)
  unfold pen2
  have h1 : HasDerivAt (fun z : ℝ => ((z - p.1 - ε) / ε) ^ 2)
      (2 * ((q.1 - p.1 - ε) / ε) * (1 / ε)) q.1 := by
    have := ((((hasDerivAt_id q.1).sub_const p.1).sub_const ε).div_const ε).pow 2
    convert this using 1
    · funext x; simp [id]
    · simp [id] <;> ring
  convert h1.neg.sub_const (((p.2 - q.2) / δ) ^ 2) using 1
  field_simp <;> ring

lemma dt_pen2 {ε δ : ℝ} (hδ : δ ≠ 0) (p q : ℝ × ℝ) :
    dt (pen2 ε δ p) q = 2 * (p.2 - q.2) / δ ^ 2 := by
  apply dt_eq (((pen2_contDiff ε δ p).differentiable one_ne_zero) q)
  unfold pen2
  have h2 : HasDerivAt (fun s : ℝ => ((p.2 - s) / δ) ^ 2) (2 * ((p.2 - q.2) / δ) * (-1 / δ)) q.2 := by
    have := (((hasDerivAt_id q.2).const_sub p.2).div_const δ).pow 2
    convert this using 1
    · funext x; simp [id]
    · simp [id] <;> ring
  convert (h2.const_mul (-1)).const_add (-((q.1 - p.1 - ε) / ε) ^ 2) using 1
  · funext s; ring
  · field_simp <;> ring

end MFG.Comparison
