module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent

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


set_option backward.isDefEq.respectTransparency false in
/-- The second cotangent transitivity map for an embedding chart, induced by
changing the base from the target stack to the smooth ambient scheme. -/
def normalChartImmersionCotangentMap :
    U.cotangentObject hU hS ⟶ I.cotangentObject hU hP.isAlgebraicStack :=
  (dmDerivedPullbackIdentityIso (schemeStack chart.U) hU).inv.app (U.cotangentObject hU hS) ≫
    (RelativeDmCotangentDescent hU hU hS hP.isAlgebraicStack (chart.toSource.vcomp p) (schemeStackMap chart.i)
      (𝟙 _) chart.toTarget ((Bicategory.leftUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) (chart.toSource.vcomp p)) ≪≫ chart.overTarget.symm) U I).val

end






end HodgeAtoms.Stack
