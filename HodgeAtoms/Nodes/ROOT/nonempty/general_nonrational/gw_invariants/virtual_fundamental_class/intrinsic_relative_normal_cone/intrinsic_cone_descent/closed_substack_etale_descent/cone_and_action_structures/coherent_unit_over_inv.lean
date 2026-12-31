module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- From the over-base unit comparison `coherentUnitOver`, the projection of the inverse unit
comparison equals the scalar base comparison at `1`. -/
@[blueprint "coherent_unit_over_inv"]
theorem coherentUnitOver_inv {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (action_over : action ≫ πZ ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ ≫ πZ)
    (unitIso : ∀ T : Scheme.{u},
      𝟭 (Z.toSchPseudofunctor.obj ⟨op T⟩) ≅
        scalarSectionOnTest πZ πX T 1 ⋙ (action.app ⟨op T⟩).toFunctor)
    (hUnit : coherentUnitOver X Z πZ πX action action_over unitIso)
    (T : Scheme.{u}) (w : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    (πZ.app ⟨op T⟩).toFunctor.map ((unitIso T).inv.app w) =
      scalarOverAt πZ πX action action_over T 1 w := by
  apply (cancel_epi ((πZ.app ⟨op T⟩).toFunctor.map ((unitIso T).hom.app w))).mp
  calc (πZ.app ⟨op T⟩).toFunctor.map ((unitIso T).hom.app w) ≫
          (πZ.app ⟨op T⟩).toFunctor.map ((unitIso T).inv.app w)
      = (πZ.app ⟨op T⟩).toFunctor.map ((unitIso T).hom.app w ≫ (unitIso T).inv.app w) := by
        rw [Functor.map_comp]
    _ = 𝟙 _ := by simp
    _ = (πZ.app ⟨op T⟩).toFunctor.map ((unitIso T).hom.app w) ≫
          scalarOverAt πZ πX action action_over T 1 w :=
        (hUnit T w).symm

end HodgeAtoms.Cones
