module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Algebra.Basic

public section

namespace HodgeAtoms

/-- A change of input basis preserves bijectivity of a Jacobian with base and
center components, after extending scalars to the Laurent coefficients. -/
theorem decompositionJacobian_basisChange
    {K A I X J Z : Type} [CommRing K] [CommRing A] [Algebra K A]
    [Fintype I] [DecidableEq I]
    (M N : Matrix I I K) (hMN : M * N = 1) (hNM : N * M = 1)
    (B B' : Matrix X I A) (C C' : J → Matrix Z I A)
    (hB : ∀ i α, B' i α = ∑ β, M β α • B i β)
    (hC : ∀ j m α, C' j m α = ∑ β, M β α • C j m β)
    (h : Function.Bijective (fun v : I → A =>
      ((fun i => ∑ α, B i α * v α), fun j m => ∑ α, C j m α * v α))) :
    Function.Bijective (fun v : I → A =>
      ((fun i => ∑ α, B' i α * v α), fun j m => ∑ α, C' j m α * v α)) := by
  let F : Matrix I I K →+* Matrix I I A := (algebraMap K A).mapMatrix
  have hF : Function.Bijective (F M).mulVec := by
    refine Function.bijective_iff_has_inverse.mpr ⟨(F N).mulVec, ?_, ?_⟩
    · intro v
      rw [Matrix.mulVec_mulVec, ← map_mul, hNM, map_one, Matrix.one_mulVec]
    · intro v
      rw [Matrix.mulVec_mulVec, ← map_mul, hMN, map_one, Matrix.one_mulVec]
  have factor {L : Type} (D D' : Matrix L I A)
      (hd : ∀ i α, D' i α = ∑ β, M β α • D i β) : D' = D * F M := by
    ext i α
    rw [hd, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have hb := factor B B' hB
  have hc : C' = fun j => C j * F M := funext fun j => factor _ _ (hC j)
  rw [hb, hc]
  change Function.Bijective (fun v : I → A =>
    ((B * F M).mulVec v, fun j => (C j * F M).mulVec v))
  simp only [← Matrix.mulVec_mulVec]
  exact h.comp hF

end HodgeAtoms
