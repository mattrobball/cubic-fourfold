module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.smooth_target_differential_change
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Normalizing the initial presentation leaves the absolute arrow
independent of that presentation. -/
theorem chartAbsolute_change {X Z S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) (hS : IsAlgebraicStack S)
    {k : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (B C : RelativeDmCotangentPresentation k) (A : RelativeDmCotangentPresentation f)
    (h : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (e : 𝟙 X.toSchPseudofunctor ≫ k ≅ f ≫ h)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    let idX := 𝟙 X.toSchPseudofunctor
    let ι := dmDerivedPullbackIdentityIso X hX
    (dmCotangentPresentationIso hX hZ k B).hom ≫ ι.inv.app _ ≫
      (RelativeDmCotangentDescent hX hX hZ.isAlgebraicStack hS k f idX h e B A).val =
    (dmCotangentPresentationIso hX hZ k C).hom ≫ ι.inv.app _ ≫
      (RelativeDmCotangentDescent hX hX hZ.isAlgebraicStack hS k f idX h e C A).val := by
  intro idX ι
  let z := hZ.isAlgebraicStack
  let a := (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) k) ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) k).symm
  let d (T : RelativeDmCotangentPresentation k) := ι.inv.app (T.cotangentObject hX z) ≫
    (RelativeDmCotangentDescent hX hX z hS k f idX h e T A).val
  have hb := (relativeDmCotangentDescent_comp_rightId hX hX z z hS
      (A := B) (B := C) (C := A) (e := a) (e' := e)).trans
    (relativeDmCotangentDescent_comp_rightId hX hX z z hS
      (A := B) (B := B) (C := A) (e := a) (e' := e)).symm
  have hc := congrArg (fun m => ι.inv.app (B.cotangentObject hX z) ≫ m) hb
  conv_lhs at hc => rw [← Category.assoc]
  conv_rhs at hc => rw [← Category.assoc]
  change (dmCotangentIdentitySquareIso hX z k B C).hom ≫ d C =
    (dmCotangentIdentitySquareIso hX z k B B).hom ≫ d B at hc
  rw [dmCotangentIdentitySquareIso_self, Category.id_comp] at hc
  change (dmCotangentPresentationIso hX hZ k B).hom ≫ d B =
    (dmCotangentPresentationIso hX hZ k C).hom ≫ d C
  rw [← hc, ← Category.assoc, dmCotangentPresentationIso_identitySquareIso]

end HodgeAtoms.Stack
