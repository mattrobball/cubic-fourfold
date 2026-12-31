module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

open TauCeti

namespace HodgeAtoms.Stack

universe u

/-- The ideal of a section in the standard nodal model, over any base ring. -/
theorem nodeAlgebra_ker_section (A : Type u) [CommRing A] (a b : A) :
    RingHom.ker (NodeAlgebra.lift (a * b) a b (by simp)).toRingHom =
      Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
        NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b} := by
  let R := NodeAlgebra A (a * b)
  let I : Ideal R := Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A R a,
    NodeAlgebra.coord (a * b) 1 - algebraMap A R b}
  let f : R →ₐ[A] A := NodeAlgebra.lift (a * b) a b (by simp)
  have hx : f (NodeAlgebra.coord (a * b) 0) = a := NodeAlgebra.lift_coord_zero _ _ _ _
  have hy : f (NodeAlgebra.coord (a * b) 1) = b := NodeAlgebra.lift_coord_one _ _ _ _
  apply le_antisymm
  · let q := Ideal.Quotient.mkₐ A I
    have he : q = (Algebra.ofId A (R ⧸ I)).comp f := by
      apply NodeAlgebra.hom_ext
      · rw [AlgHom.comp_apply, hx]
        change q _ = algebraMap A (R ⧸ I) a
        rw [← q.commutes]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert _ _))
      · rw [AlgHom.comp_apply, hy]
        change q _ = algebraMap A (R ⧸ I) b
        rw [← q.commutes]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    intro r hr
    have hz : f r = 0 := hr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q r = 0
    rw [he, AlgHom.comp_apply, hz, map_zero]
  · apply Ideal.span_le.mpr
    rintro r (rfl | hr)
    · change f (_ - _) = 0
      rw [map_sub, hx, f.commutes, Algebra.algebraMap_self_apply, sub_self]
    · obtain rfl := Set.mem_singleton_iff.mp hr
      change f (_ - _) = 0
      rw [map_sub, hy, f.commutes, Algebra.algebraMap_self_apply, sub_self]

end HodgeAtoms.Stack
