module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.adjoin_parameter.api
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.kresch_local_residue

public section
open Polynomial
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Evaluation at a prescribed new normal coordinate extends the original
point of the double deformation. -/
theorem regularSpecialization_adjoinSymbol {R F : Type} [CommRing R] [CommRing F]
    (I J : Ideal R) (x : doubleExtRees I J →+* F) (t : F) :
    let K := I.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
    let L := J.map Polynomial.C
    ∃ y : doubleExtRees K L →+* F,
      (∀ (a : doubleExtRees I J) (b : doubleExtRees K L),
        (∀ d, b.val.coeff d = C (a.val.coeff d)) → y b = x a) ∧
      ∃ b : doubleExtRees K L, b.val = AddMonoidAlgebra.single (1, 0) X ∧ y b = t := by
  intro K L
  let e := (doubleExtRees_adjoin_var_equiv I J).symm
  let y := (Polynomial.eval₂RingHom x t).comp e.symm.toRingEquiv.toRingHom
  refine ⟨y, ?_, e X, ?_, ?_⟩
  · intro a b hb
    have h : b = e (C a) := by
      apply Subtype.ext
      ext d
      rw [hb, (regularSpecialization_adjoinParameter I J).2.2 a,
        AddMonoidAlgebra.coeff_mapAlgHom]
      rfl
    rw [h]
    change Polynomial.eval₂ x t (e.symm (e (C a))) = _
    rw [AlgEquiv.symm_apply_apply, Polynomial.eval₂_C]
  · refine (congrArg (fun w : doubleExtRees K L => w.val)
      (Polynomial.eval₂_X _ _)).trans ?_
    exact mono_val _ _ _ _ _
  · change Polynomial.eval₂ x t (e.symm (e X)) = _
    rw [AlgEquiv.symm_apply_apply, Polynomial.eval₂_X]

end HodgeAtoms.Stack
