module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_change
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.RingTheory.Etale.FilteredColimit.Basic

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- A smooth change of the affine ambient chart pulls back the double
deformation, preserving the two parameters in their given order. -/
theorem regularSpecialization_smoothRees {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (sm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (I J : Ideal R) :
    let I' := I.map (algebraMap R S)
    let J' := J.map (algebraMap R S)
    let B := doubleExtRees I J
    let C := doubleExtRees I' J'
    ∃ φ : B →+* C, φ (u I J) = u I' J' ∧ φ (v I J) = v I' J' ∧
      IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S C))) (Spec.map (CommRingCat.ofHom φ))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap R B))) ∧
      Smooth (Spec.map (CommRingCat.ofHom φ)) := by
  intro I' J' B C
  obtain ⟨e, he⟩ := doubleExtRees_flatBaseChange (S := S) I J
  let φ : B →+* C := e.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.isPushout_of_algEquiv_tensorProduct R S B C e.symm)
  refine ⟨φ, ?_, ?_, sq, MorphismProperty.of_isPullback (P := @Smooth) sq sm⟩
  · apply Subtype.ext
    ext p
    refine (he 1 (u I J) p).trans ?_
    by_cases hp : (-1, 0) = p <;> simp [AddMonoidAlgebra.coeff_single, hp]
  · apply Subtype.ext
    ext p
    refine (he 1 (v I J) p).trans ?_
    by_cases hp : (0, -1) = p <;> simp [AddMonoidAlgebra.coeff_single, hp]

end HodgeAtoms.Stack
