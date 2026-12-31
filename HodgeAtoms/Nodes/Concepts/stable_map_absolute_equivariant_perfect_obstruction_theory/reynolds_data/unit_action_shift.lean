module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor flatCochainLocalization

/-- The derived action of an endomorphism of the structure sheaf commutes strictly with
cohomological shifts. -/
theorem derivedUnitAction_shift {Z : StackInGroupoids.{u}}
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (M : DerivedCategory.{u + 1} (DifferentialStackModules Z)) (n : ℤ) :
    derivedUnitAction σ (M⟦n⟧) = (derivedUnitAction σ M)⟦n⟧' := by
  let QF : CochainComplex (DifferentialStackModules Z) ℤ ⥤
      DerivedCategory.{u + 1} (DifferentialStackModules Z) := DerivedCategory.Q
  have hQ : ∀ D : CochainComplex (DifferentialStackModules Z) ℤ,
      derivedUnitAction σ ((QF.obj D)⟦n⟧) =
        (derivedUnitAction σ (QF.obj D))⟦n⟧' := by
    intro D
    let c : D ⟶ D :=
      { f := fun i => (λ_ (D.X i)).inv ≫ (σ ▷ (D.X i)) ≫ (λ_ (D.X i)).hom
        comm' := fun i j _ => unit_action_naturality σ (D.d i j) }
    have hc : derivedUnitAction σ (QF.obj D) = QF.map c :=
      derivedUnitAction_Q_obj σ D c (fun _ => rfl)
    let T := shiftFunctor (CochainComplex (DifferentialStackModules Z) ℤ) n
    have hQn : derivedUnitAction σ (QF.obj (T.obj D)) = QF.map (T.map c) :=
      derivedUnitAction_Q_obj σ (T.obj D) (T.map c) (fun _ => rfl)
    let eQ : QF.obj (T.obj D) ≅ (QF.obj D)⟦n⟧ := (QF.commShiftIso n).app D
    apply (cancel_epi eQ.hom).mp
    refine (derivedUnitAction_naturality (σ := σ) eQ.hom).symm.trans ?_
    rw [hQn, hc]
    exact (QF.commShiftIso n).hom.naturality c
  let D := QF.objPreimage M
  let e : QF.obj D ≅ M := QF.objObjPreimageIso M
  let S := shiftFunctor (DerivedCategory.{u + 1} (DifferentialStackModules Z)) n
  apply (cancel_epi (S.mapIso e).hom).mp
  rw [← derivedUnitAction_naturality, hQ D]
  exact (S.map_comp _ _).symm.trans
    ((congrArg S.map (derivedUnitAction_naturality (σ := σ) e.hom)).trans (S.map_comp _ _))

end HodgeAtoms
