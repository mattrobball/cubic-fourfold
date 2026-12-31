module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainAtIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCartesianLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCartesianTransportLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainAt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.identity_presentation
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import all HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal


open CategoryTheory.Sheaf
open scoped Bicategory
attribute [local irreducible] dmStackDerivedPullback
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
/-- An intrinsic cochain comparison has the same value on a Cartesian
lift and on a lift over any refinement of the ambient presentation. -/
theorem chartCochainAt_refine
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))]
    {M G : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))}
    (d : M ⟶ G)
    (smooth : (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj (P.cotangentObject hP hS) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
  ∀ χ : U.cotangentObject hU hS ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)),
  isChartConormalCochainModel hS chart hU hP P U I d smooth closed χ →
  let sqCell := chart.overTarget ≪≫ (Bicategory.rightUnitor
    (a := (schemeStack chart.U).toSchPseudofunctor) (b := S.toSchPseudofunctor)
    (chart.toSource.vcomp p)).symm
  (∃ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (J : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i)
      (𝟙 S.toSchPseudofunctor) sqCell),
    IsIso J.baseMap ∧
    IsTwoCartesian B.source.map (schemeStackMap J.sourceMap) (schemeStackMap chart.i) P.source.map ∧
    ∃ c, chartCochainAt hS chart hU hP P U I d smooth closed c B J) →
  (∀ (C : RelativeDmCotangentPresentation chart.toTarget),
    let i := dmCotangentIdentitySquareIso hP hS chart.toTarget P C
    let sm := ((dmStackDerivedPullback (schemeStackMap chart.i) hP hU).mapIso i.symm) ≪≫ smooth
    ∃ (D : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
      (J : RelativeDmCotangentPresentationMap C D (schemeStackMap chart.i)
        (𝟙 S.toSchPseudofunctor) sqCell),
      ∃ c, chartCochainAt hS chart hU hP C U I d sm closed c D J) →
  (∃ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (J : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i)
      (𝟙 S.toSchPseudofunctor) sqCell),
    IsIso J.baseMap ∧
    IsTwoCartesian B.source.map (schemeStackMap J.sourceMap) (schemeStackMap chart.i) P.source.map ∧
    chartCochainAt hS chart hU hP P U I d smooth closed χ B J) ∧
  ∀ (C : RelativeDmCotangentPresentation chart.toTarget),
    Nonempty (RelativeDmCotangentPresentationMap P C
      (𝟙 (schemeStack chart.P).toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := (schemeStack chart.P).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) chart.toTarget) ≪≫
       (Bicategory.rightUnitor (a := (schemeStack chart.P).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) chart.toTarget).symm)) →
    let i := dmCotangentIdentitySquareIso hP hS chart.toTarget P C
    let sm := ((dmStackDerivedPullback (schemeStackMap chart.i) hP hU).mapIso i.symm) ≪≫ smooth
    ∃ (D : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
      (J : RelativeDmCotangentPresentationMap C D (schemeStackMap chart.i)
        (𝟙 S.toSchPseudofunctor) sqCell),
      chartCochainAt hS chart hU hP C U I d sm closed χ D J := by
  intro χ hχ sqCell h0 h1
  refine h0.elim fun B h => h.elim fun J h =>
    h.2.2.elim fun c hcB => ?_
  have hi := h.1
  have hcart := h.2.1
  refine ((isChartConormalCochainModel_iff hS chart hU hP P U I d smooth closed χ).mp hχ).elim fun D h => h.elim fun _ h =>
    h.elim fun R hr => ?_
  refine (chartIdentity_presentation P).elim fun E _ => ?_
  let F := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
  have he : c = χ := by
    refine chartCochainAt_identity chart P B P D hS hP hU U I d J R E hi hcart
      smooth smooth closed c χ hcB hr.2 ?_
    change smooth.hom = F.map (dmCotangentIdentitySquareIso hP hS chart.toTarget P P).hom ≫ smooth.hom
    rw [dmCotangentIdentitySquareIso_self, F.map_id, Category.id_comp]
  have hb : chartCochainAt hS chart hU hP P U I d smooth closed χ B J := he ▸ hcB
  refine ⟨⟨B, J, hi, hcart, hb⟩, ?_⟩
  intro C hC i sm
  refine hC.elim fun A => ?_
  refine (h1 C).elim fun D' h => h.elim fun J' h =>
    h.elim fun c' h' => ?_
  have he' : χ = c' := by
    refine chartCochainAt_identity chart P B C D' hS hP hU U I d J J' A hi hcart
      smooth sm closed χ c' hb h' ?_
    change smooth.hom = F.map i.hom ≫ F.map i.inv ≫ smooth.hom
    rw [← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp]
  exact ⟨D', J', he'.symm ▸ h'⟩

end HodgeAtoms.Stack.CotangentLocal
