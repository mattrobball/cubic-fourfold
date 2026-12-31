module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_acyclic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_lift
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
open Stacks.Deformation (AlgebraExtension)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

theorem affineObstruction_extension_thickening
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (J : ModuleCat.{u} R)
    {A : Sheaf (etaleTopology (schemeStack U).toSchPseudofunctor) CommRingCat.{u+1}}
    {φ : A ⟶ structureSheafCommRing (schemeStack U).toSchPseudofunctor}
    (E : AlgebraExtension.{u+1,u+1,u+1} φ ((SheafOfModules.restrictScalars
      (structureSheafComparison (schemeStack U)).hom).obj
        ((etaleAssociatedModuleFunctor R U eU).obj J))) :
    ∃ (V : Scheme.{u}) (_ : IsAffine V) (j : U ⟶ V), IsSquareZeroThickening j ∧
      ∃ e : Γ(V, ⊤) ≃+* E.extension.obj.obj (op (I(U))),
        ∀ x : Γ(V, ⊤), schemeEtaleRingEquiv U (𝟙 U) (j.appTop x) =
          (E.reduction.hom.app (op (I(U)))).hom (e x) := by
  let K := etaleTopology (schemeStack U).toSchPseudofunctor
  let _ : HasExt.{u+1} (Sheaf K AddCommGrpCat.{u+1}) :=
    Stacks.Cohomology.SiteModules.site_hasExt_addCommGrp.{u+1,u+1,u+1} (J := K)
  have h := affineObstruction_extension_acyclic U _
    (affineCoefficient_terminal_sections R U eU J).1
  exact affineObstruction_extension_terminal R U eU J E
    (affineObstruction_extension_lift.{u+1} E (I(U)) h)

end HodgeAtoms.Stack
