module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

public section
open scoped TensorProduct
open Ideal.AssociatedGraded
namespace HodgeAtoms

variable {k A B T : Type} [Field k] [CommRing A] [CommRing B] [CommRing T]
  [Algebra k A] [Algebra k B] [Algebra k T]

/-- Compatible additive functions on powers induce a ring map on the graded ring. -/
theorem bigJFixed_graded_extend (I : Ideal A) (F : ℕ → A →+ T)
    (one : F 0 1 = 1) (kill : ∀ n, ∀ x ∈ I^(n+1), F n x = 0)
    (mul : ∀ i j, ∀ x ∈ I^i, ∀ y ∈ I^j, F (i+j) (x*y) = F i x * F j y) :
    ∃ φ : I.AssociatedGraded →+* T, ∀ n (x : ↥(I^n)), φ (mk I n x) = F n x := by
  -- The degree-`n` component: restrict `F n` to `I ^ n` and descend by `kill`.
  let fn : ∀ n, I.GradedPiece n →+ T := fun n =>
    QuotientAddGroup.lift
      (Submodule.comap (I ^ n).subtype (I ^ (n + 1))).toAddSubgroup
      ((F n).comp (I ^ n).subtype.toAddMonoidHom)
      (by
        intro x hx
        have hx' : (x : A) ∈ I ^ (n + 1) := Submodule.mem_comap.mp hx
        simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
          LinearMap.toAddMonoidHom_coe]
        exact kill n (x : A) hx')
  have hfn : ∀ n (x : ↥(I ^ n)), fn n (Submodule.Quotient.mk x) = F n (x : A) := by
    intro n x
    exact QuotientAddGroup.lift_mk _ _ x
  refine ⟨DirectSum.toSemiring fn ?_ ?_, ?_⟩
  · -- The unit: `gradedOne` is the class of `1`, and `one` applies.
    rw [Ideal.gradedGOne_one, ← Ideal.gradedAlgebraMap₀_one,
      Ideal.gradedAlgebraMap₀_apply, hfn]
    exact one
  · -- Multiplication on homogeneous pieces is multiplication in `A`.
    intro i j ai aj
    induction ai using Submodule.Quotient.induction_on with | _ x =>
    induction aj using Submodule.Quotient.induction_on with | _ y =>
    simp only [Ideal.gradedGMul_mul, Ideal.gradedMul_mk]
    rw [hfn, hfn, hfn]
    exact mul i j (x : A) x.property (y : A) y.property
  · intro n x
    rw [mk_apply, DirectSum.toSemiring_of, hfn]

end HodgeAtoms
