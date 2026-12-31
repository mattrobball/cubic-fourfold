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

variable {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
  (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
  (hU : IsDeligneMumford (schemeStack chart.U)) (hP : IsDeligneMumford (schemeStack chart.P))
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))]
  (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
  (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))

set_option backward.isDefEq.respectTransparency false in
/-- Normalize the immersion arrow at the small étale cotangent complex.
The result is independent of the presentation of the closed immersion. -/
theorem chartImmersion_normalized (J : RelativeDmCotangentPresentation (schemeStackMap chart.i)) :
    normalChartImmersionCotangentMap hS chart hU hP U I ≫
      (dmCotangentPresentationIso hU hP (schemeStackMap chart.i) I).inv =
    normalChartImmersionCotangentMap hS chart hU hP U J ≫
      (dmCotangentPresentationIso hU hP (schemeStackMap chart.i) J).inv := by
  let f := chart.toSource.vcomp p
  let g := schemeStackMap chart.i
  let b := (Bicategory.leftUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
    (b := S.toSchPseudofunctor) f) ≪≫ chart.overTarget.symm
  let e := (Bicategory.leftUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
    (b := (schemeStack chart.P).toSchPseudofunctor) g) ≪≫
      (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
        (b := (schemeStack chart.P).toSchPseudofunctor) g).symm
  let r := dmCotangentIdentitySquareIso hU hP.isAlgebraicStack g I J
  have h : normalChartImmersionCotangentMap hS chart hU hP U I ≫ r.hom =
      normalChartImmersionCotangentMap hS chart hU hP U J := by
    have hb := (relativeDmCotangentDescent_comp_rightId hU hU hS hP.isAlgebraicStack hP.isAlgebraicStack
        (A := U) (B := I) (C := J) (e := b) (e' := e)).trans
      (relativeDmCotangentDescent_comp_rightId hU hU hS hP.isAlgebraicStack hP.isAlgebraicStack
        (A := U) (B := J) (C := J) (e := b) (e' := e)).symm
    change _ ≫ r.hom = _ ≫ (dmCotangentIdentitySquareIso hU hP.isAlgebraicStack g J J).hom at hb
    rw [dmCotangentIdentitySquareIso_self, Category.comp_id] at hb
    rw [normalChartImmersionCotangentMap_eq, normalChartImmersionCotangentMap_eq,
      Category.assoc]
    exact congrArg ((dmDerivedPullbackIdentityIso (schemeStack chart.U) hU).inv.app
      (U.cotangentObject hU hS) ≫ ·) hb
  rw [← h, Category.assoc]
  congr 1
  rw [← cancel_epi (dmCotangentPresentationIso hU hP g I).hom, Iso.hom_inv_id,
    ← Category.assoc, dmCotangentPresentationIso_identitySquareIso, Iso.hom_inv_id]

end HodgeAtoms.Stack
