module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_change
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.RingTheory.Etale.FilteredColimit.Basic

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms.Stack

/-- A smooth affine coordinate change carrying the two centres to their
inverse images transports the double deformation coefficient by coefficient. -/
theorem regularSpecialization_reesTransport {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (sm : Smooth (Spec.map (CommRingCat.ofHom f)))
    (I J : Ideal R) (I' J' : Ideal S) (hi : I.map f = I') (hj : J.map f = J') :
    ∃ φ : doubleExtRees I J →+* doubleExtRees I' J',
      Smooth (Spec.map (CommRingCat.ofHom φ)) ∧
      ∀ (x : doubleExtRees I J) (p : ℤ × ℤ), (φ x).val.coeff p = f (x.val.coeff p) := by
  subst I' J'
  let _ := f.toAlgebra
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp
    (Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map (CommRingCat.ofHom f))))
  let B := doubleExtRees I J
  let C := doubleExtRees (I.map f) (J.map f)
  obtain ⟨e, he⟩ := doubleExtRees_flatBaseChange (S := S) I J
  let φ : B →+* C := e.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.isPushout_of_algEquiv_tensorProduct R S B C e.symm)
  refine ⟨φ, MorphismProperty.of_isPullback (P := @Smooth) sq sm, ?_⟩
  intro x p
  exact (he 1 x p).trans (one_mul _)

end HodgeAtoms.Stack
