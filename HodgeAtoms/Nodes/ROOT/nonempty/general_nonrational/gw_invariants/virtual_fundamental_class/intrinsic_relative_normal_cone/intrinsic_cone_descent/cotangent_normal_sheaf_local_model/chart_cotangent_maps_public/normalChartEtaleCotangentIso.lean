module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section

variable {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
  (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
  (hU : IsDeligneMumford (schemeStack chart.U)) (hP : IsDeligneMumford (schemeStack chart.P))
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.P)))))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))]

variable (P : RelativeDmCotangentPresentation chart.toTarget)
  (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
  (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))



end

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent comparison for the étale chart map, using the supplied
presentation of the relative cotangent complex of the stack. -/
def normalChartEtaleCotangentIso
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (chart : RelativeConeEmbeddingChart p) (hU : IsDeligneMumford (schemeStack chart.U))
    (A : RelativeDmCotangentPresentation p)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))] :
    (dmStackDerivedPullback chart.toSource hX hU).obj (A.cotangentObject hX hS) ≅
      U.cotangentObject hU hS := by
  let f := chart.toSource.vcomp p
  let m := (RelativeDmCotangentDescent hX hU hS hS p f chart.toSource
    (𝟙 S.toSchPseudofunctor) (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) f).symm A U).val
  have hm : IsIso m := relativeDmCotangent_etale_isIso hX hU hS p chart.toSource chart.etale A U
  exact asIso m





end HodgeAtoms.Stack
