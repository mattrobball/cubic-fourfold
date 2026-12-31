module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

open CategoryTheory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans

public noncomputable section

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The inclusion of the `e^χ`-summand of the group algebra sheaf followed by the
`e^χ`-coefficient projection is the identity of the structure sheaf. -/
theorem groupAlgebraCoordIncl_comp_groupAlgebraCoordProj
    (Y : StackInGroupoids.{u}) (r : ℕ) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    groupAlgebraCoordIncl Y r χ ≫ groupAlgebraCoordProj Y r χ =
      𝟙 (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) := by
  classical
  have h1 := groupAlgebraCoordIncl_def Y r χ
  have h2 := groupAlgebraCoordProj_def Y r χ
  have e2 : groupAlgebraCoordIncl Y r χ ≫ groupAlgebraCoordProj Y r χ =
      Sigma.ι (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) ⟨χ⟩ ≫
      Sigma.π (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) ⟨χ⟩ :=
    congrArg₂ (· ≫ ·) h1 h2
  refine e2.trans ?_
  simp

/-- In `D(Y)`, the character-`χ` inclusion and projection of the group algebra sheaf,
conjugated along the derived tensor-unit identification of `Y`, retract the derived tensor
unit `𝟙` onto the single-object image of the group algebra sheaf: composing the two is the
identity of `𝟙`. -/
theorem derivedGroupAlgebraUnitRetraction
    (Y : StackInGroupoids.{u}) (r : ℕ) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    (etaleDerivedTensorUnitIso Y).hom ≫
      (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).map
        (groupAlgebraCoordIncl Y r χ) ≫
      (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).map
        (groupAlgebraCoordProj Y r χ) ≫
      (etaleDerivedTensorUnitIso Y).inv = 𝟙 _ := by
  simp only [← Category.assoc, ← Functor.map_comp, groupAlgebraCoordIncl_comp_groupAlgebraCoordProj]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id,
    CategoryTheory.Iso.hom_inv_id]

end HodgeAtoms
