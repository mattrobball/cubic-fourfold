module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- It suffices to test local quasi-finiteness over algebraically closed fields. -/
theorem locallyQuasiFinite_of_geometric_fibers
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (v : Spec (CommRingCat.of K) ⟶ Y),
      LocallyQuasiFinite (pullback.snd f v)) :
    LocallyQuasiFinite f := by
  apply locallyQuasiFinite_iff_finite_preimage_singleton.mpr
  intro y
  let K := AlgebraicClosure (Y.residueField y)
  let v := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)) ≫
    Y.fromSpecResidueField y
  let t : Spec (CommRingCat.of K) := Classical.arbitrary _
  have : LocallyQuasiFinite (pullback.snd f v) := h K v
  have hfin := (pullback.snd f v).finite_preimage_singleton t
  refine (hfin.image (pullback.fst f v)).subset ?_
  intro x hx
  have he : f x = v t := (show f x = y from hx).trans
    (Y.fromSpecResidueField_apply y _).symm
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := v) x t he
  exact ⟨z, hz', hz⟩

end HodgeAtoms.Stack
