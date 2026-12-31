module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartEtaleCotangentIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartEtaleCotangentIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The chart map in degree minus one is one cotangent map

For a chart of a map of stacks `X ⟶ S`, an étale `U ⟶ X` and an immersion `U ⟶ P` over `S`, the
cotangent isomorphism of `U ⟶ X` followed by the cotangent map of the immersion is the cotangent map
of the single square with sides `U ⟶ X` and `P ⟶ S`.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The cell of the pasted square is the given cell, up to unitors. -/
private theorem unit_square_cell {𝓑 : Type*} [Bicategory 𝓑] {x x' s s'' : 𝓑}
    {g : x' ⟶ x} {f : x ⟶ s} {i : x' ⟶ s''} {k : s'' ⟶ s} (b : g ≫ f ≅ i ≫ k) :
    Bicategory.whiskerRightIso (Bicategory.leftUnitor g) f ≪≫ b =
      (Bicategory.associator (𝟙 x') g f ≪≫
        Bicategory.whiskerLeftIso (𝟙 x') (Bicategory.rightUnitor (g ≫ f)).symm ≪≫
        (Bicategory.associator (𝟙 x') (g ≫ f) (𝟙 s)).symm ≪≫
        Bicategory.whiskerRightIso (Bicategory.leftUnitor (g ≫ f) ≪≫ b) (𝟙 s) ≪≫
        Bicategory.associator i k (𝟙 s)) ≪≫
      Bicategory.whiskerLeftIso i (Bicategory.rightUnitor k) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Iso.symm_hom]
  bicategory

/-- The cotangent map over the identity of the target, followed by a change of base over the
identity of the source, is the cotangent map of the pasted square. -/
theorem relativeDmCotangentDescent_unit_comp {X S X' S'' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS'' : IsAlgebraicStack S'')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {i : X'.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {k : S''.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (b : g ≫ f ≅ i ≫ k)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (A : RelativeDmCotangentPresentation f)
    (B : RelativeDmCotangentPresentation (X := X') (S := S) (g ≫ f))
    (C : RelativeDmCotangentPresentation i) :
    (RelativeDmCotangentDescent hX hX' hS hS f (g ≫ f) g (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (g ≫ f)).symm A B).val ≫
      (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS) ≫
      (RelativeDmCotangentDescent hX' hX' hS hS'' (g ≫ f) i (𝟙 X'.toSchPseudofunctor) k
        (Bicategory.leftUnitor (g ≫ f) ≪≫ b) B C).val =
      (RelativeDmCotangentDescent hX hX' hS hS'' f i g k b A C).val :=
  (relativeDmCotangentDescent_comp_rightId hX hX' hS hS hS'').trans
    (relativeDmCotangentDescent_val_transport hX hX' hS hS'' (Bicategory.leftUnitor g)
      (Bicategory.rightUnitor k) (unit_square_cell b)).symm

set_option backward.isDefEq.respectTransparency false in
/-- For a chart `U ⟶ X`, `U ⟶ P`, the étale cotangent isomorphism followed by the cotangent map of
the immersion is the cotangent map of the square with sides `U ⟶ X` and `P ⟶ S`. -/
theorem normalChartEtaleCotangentIso_comp_immersion
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (chart : RelativeConeEmbeddingChart p) (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))]
    (A : RelativeDmCotangentPresentation p)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (I : RelativeDmCotangentPresentation (schemeStackMap chart.i)) :
    (normalChartEtaleCotangentIso hX hS chart hU A U).hom ≫
        normalChartImmersionCotangentMap hS chart hU hP U I =
      (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
        chart.toSource chart.toTarget chart.overTarget.symm A I).val := by
  rw [normalChartEtaleCotangentIso_hom, normalChartImmersionCotangentMap_eq]
  exact relativeDmCotangentDescent_unit_comp hX hU hS hP.isAlgebraicStack
    chart.overTarget.symm A U I

end HodgeAtoms.Stack
