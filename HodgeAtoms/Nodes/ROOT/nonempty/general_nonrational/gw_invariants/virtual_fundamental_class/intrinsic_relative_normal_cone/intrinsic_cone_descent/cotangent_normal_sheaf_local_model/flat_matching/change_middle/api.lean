module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
  (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
  (hU : IsDeligneMumford (schemeStack chart.U)) (hP : IsDeligneMumford (schemeStack chart.P))
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.P)))))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))]

variable (P : RelativeDmCotangentPresentation chart.toTarget)
  (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
  (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))



set_option backward.isDefEq.respectTransparency false in
/-- Changing the presentation of the middle cotangent object intertwines both
maps of the embedding chart via the same identity-square comparison. -/
theorem chartCotangentMaps_changePresentation
    (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p)) :
    let r := dmCotangentIdentitySquareIso hU hS (chart.toSource.vcomp p) U B
    normalChartAmbientCotangentMap hS chart hU hP P U ≫ r.hom =
        normalChartAmbientCotangentMap hS chart hU hP P B ∧
      r.hom ≫ normalChartImmersionCotangentMap hS chart hU hP B I =
        normalChartImmersionCotangentMap hS chart hU hP U I := by
  intro r
  let f := chart.toSource.vcomp p
  let L := Bicategory.leftUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
    (b := S.toSchPseudofunctor) f
  let R := Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
    (b := S.toSchPseudofunctor) f
  let e := L ≪≫ R.symm
  let a := chart.overTarget ≪≫ R.symm
  let b := L ≪≫ chart.overTarget.symm
  constructor
  · have ha := (relativeDmCotangentDescent_comp_rightId hP hU hS hS hS
        (A := P) (B := U) (C := B) (e := a) (e' := e)).trans
      (relativeDmCotangentDescent_comp_rightId hP hU hS hS hS
        (A := P) (B := B) (C := B) (e := a) (e' := e)).symm
    change normalChartAmbientCotangentMap hS chart hU hP P U ≫ r.hom =
      normalChartAmbientCotangentMap hS chart hU hP P B ≫
        (dmCotangentIdentitySquareIso hU hS f B B).hom at ha
    rw [dmCotangentIdentitySquareIso_self, Category.comp_id] at ha
    exact ha
  · have hb := (relativeDmCotangentDescent_comp_rightId hU hU hS hS hP.isAlgebraicStack
        (A := U) (B := B) (C := I) (e := e) (e' := b)).trans
      (relativeDmCotangentDescent_comp_rightId hU hU hS hS hP.isAlgebraicStack
        (A := U) (B := U) (C := I) (e := e) (e' := b)).symm
    have hc := congrArg (fun k => (dmDerivedPullbackIdentityIso (schemeStack chart.U) hU).inv.app
      (U.cotangentObject hU hS) ≫ k) hb
    dsimp only at hc
    conv_lhs at hc => rw [← Category.assoc]
    conv_rhs at hc => rw [← Category.assoc]
    change r.hom ≫ normalChartImmersionCotangentMap hS chart hU hP B I =
      (dmCotangentIdentitySquareIso hU hS f U U).hom ≫
        normalChartImmersionCotangentMap hS chart hU hP U I at hc
    rw [dmCotangentIdentitySquareIso_self, Category.id_comp] at hc
    exact hc

open CategoryTheory.Pretriangulated

/-- Transfer a distinguished triangle along an isomorphism of its middle object. -/
theorem distinguished_of_middle_iso {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{u} E] {A B C B' : DerivedCategory.{u} E}
    {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C}
    {δ : C ⟶ A⟦(1 : ℤ)⟧} (e : B ≅ B')
    (hf : f ≫ e.hom = f') (hg : e.hom ≫ g' = g)
    (ht : Triangle.mk f' g' δ ∈ distTriang _) :
    Triangle.mk f g δ ∈ distTriang _ := by
  refine isomorphic_distinguished _ ht _ (Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_)
  · simpa only [Triangle.mk_mor₁, Iso.refl_hom, Category.id_comp] using hf
  · simpa only [Triangle.mk_mor₂, Iso.refl_hom, Category.comp_id] using hg.symm
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- A triangle computed on a compatible presentation of the chart source
descends to the given presentation with exactly the same boundary. -/
theorem chartCotangentTriangle_of_refinement
    (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (q : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i)
      (𝟙 S.toSchPseudofunctor) (chart.overTarget ≪≫
        (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
          (b := S.toSchPseudofunctor) (chart.toSource.vcomp p)).symm))
    (δ : I.cotangentObject hU hP.isAlgebraicStack ⟶
      ((dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj
        (P.cotangentObject hP hS))⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (q.cotangentMap hP hU hS hS)
        (normalChartImmersionCotangentMap hS chart hU hP B I) δ ∈ distTriang _) :
    Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
      (normalChartImmersionCotangentMap hS chart hU hP U I) δ ∈ distTriang _ := by
  let f := chart.toSource.vcomp p
  let a := chart.overTarget ≪≫
    (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) f).symm
  have hq : normalChartAmbientCotangentMap hS chart hU hP P B = q.cotangentMap hP hU hS hS :=
    (relativeDmCotangent_pasting hP hU hU hS hS hS (schemeStackMap chart.i) (𝟙 _) (𝟙 _) (𝟙 _)
      a ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).symm) P B B).2.2 q
  obtain ⟨h₁, h₂⟩ := chartCotangentMaps_changePresentation hS chart hU hP P U I B
  exact distinguished_of_middle_iso (dmCotangentIdentitySquareIso hU hS f U B)
    (h₁.trans hq) h₂ ht

end HodgeAtoms.Stack
