module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_boundary.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_first_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_iso.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_data
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


private theorem bigJFixed_boundary_shifted
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    (R : C ⥤ D) [R.CommShift ℤ] {H G M Z : C} {K : D}
    (r : H ≅ G) (f : R.obj G ⟶ K⟦(1 : ℤ)⟧) (j : K ≅ R.obj M)
    (u : M ⟶ Z) (δ : H ⟶ Z⟦(1 : ℤ)⟧) (hu : IsIso (R.map u))
    (eq : f ≫ (j.hom ≫ R.map u)⟦(1 : ℤ)⟧' ≫ (R.commShiftIso 1).inv.app Z =
      R.map r.inv ≫ R.map δ) :
    IsIso (R.map (u⟦(1 : ℤ)⟧')) ∧
    f ≫ (j.hom⟦(1 : ℤ)⟧' ≫ (R.commShiftIso 1).inv.app M) ≫ R.map (u⟦(1 : ℤ)⟧') = R.map (r.inv ≫ δ) := by
  let i := R.commShiftIso (1 : ℤ)
  have h := i.inv.naturality u
  dsimp only [Functor.comp_map] at h
  refine ⟨?_, ?_⟩
  · have he : R.map (u⟦(1 : ℤ)⟧') = i.hom.app M ≫ (R.map u)⟦(1 : ℤ)⟧' ≫ i.inv.app Z := by
      rw [h, Iso.hom_inv_id_app_assoc]
    rw [he]
    infer_instance
  · simp only [Category.assoc, ← R.commShiftIso_inv_naturality u (1 : ℤ), R.map_comp]
    rw [Functor.map_comp, Category.assoc] at eq
    exact eq

private theorem bigJFixed_site_from_image
    {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify H AddCommGrpCat.{1}] [H.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {A B : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}} {W : Sheaf H CommRingCat.{1}}
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf W))]
    (t : A ⟶ B) (d : RingedToposMorphism B S) (ε : RingedToposMorphism W S)
    {L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf B))}
    (c : L ⟶ DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} t))
    {N : DerivedCategory (SheafOfModules.{1} (ringCatSheaf W))}
    (f : (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} d) ⟶ N⟦(1 : ℤ)⟧) :
    let a := (ringedInverseImage d.geometric).map t
    let b := d.structureMap
    let R := unboundedTotalDirectImage ε
    let D := ringedToposTotalLeftPullback _ _ d
    let row := cotangentTowerRow.{1} a b
    let M := D.obj L
    letI : R.CommShift ℤ := unboundedTotalDirectImageCommShift ε
    ∀ (z : row.X₃ ⟶ cotangentCochainComplexOfSheafMap.{1} b)
      (ζ : D.obj (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} t)) ⟶
        DerivedCategory.Q.obj row.X₁)

      (hj : N = R.obj M),
      IsCotangentTowerComparison a b z →
      IsCotangentTowerPullbackDerivedMap t d ζ →
      IsIso (R.map (D.map c)) →

      let l : DerivedCategory.Q.obj row.X₃ ⟶ ringedToposCotangentComplex.{1} d :=
        DerivedCategory.Q.map z
      ((R.map l ≫ f ≫ (eqToHom hj)⟦(1 : ℤ)⟧') ≫
        (R.map (D.map c) ≫ R.map ζ)⟦(1 : ℤ)⟧') =
        R.map (DerivedCategory.triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃ ≫
          (R.commShiftIso 1).hom.app _ →
      BigJFixedSiteBoundary t d ε c f := by

  intro a b R D row M z ζ hj hz hζ hc l eq
  let : R.CommShift ℤ := unboundedTotalDirectImageCommShift ε
  have hi := towerThirdSheaf_isIso a b z hz
  let r := asIso (DerivedCategory.Q.map z)
  refine ⟨z,ζ,r,hz,hζ,rfl,?_⟩
  have hζ' := bigJFixed_tower_first_iso _ _ ζ hζ
  have hu : IsIso (R.map (D.map c ≫ ζ)) := by rw [R.map_comp]; infer_instance
  let δ := (DerivedCategory.triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃
  have step := bigJFixed_boundary_shifted R r f (eqToIso hj) (D.map c ≫ ζ) δ hu
  suffices hp : IsIso (R.map ((D.map c ≫ ζ)⟦(1 : ℤ)⟧')) ∧
      f ≫ ((eqToHom hj)⟦(1 : ℤ)⟧' ≫ (R.commShiftIso 1).inv.app M) ≫
        R.map ((D.map c ≫ ζ)⟦(1 : ℤ)⟧') = R.map (r.inv ≫ δ) from ⟨hp.1,hj,hp.2⟩
  apply step

  apply (cancel_epi (R.map r.hom)).mp
  rw [← Category.assoc _ (R.map r.inv), ← R.map_comp, r.hom_inv_id, R.map_id, Category.id_comp]
  rw [R.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc _ f]
  exact (congrArg (· ≫ (R.commShiftIso 1).inv.app _) eq).trans (by
    change (R.map δ ≫ (R.commShiftIso 1).hom.app (DerivedCategory.Q.obj row.X₁)) ≫ _ = _
    rw [Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id (R.map δ))

attribute [local irreducible] BigJFixedSiteBoundary unboundedTotalDirectImage ringedToposTotalLeftPullback

private theorem bigJFixed_site_correction
    {X B S : StackInGroupoids.{0}} {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {G : RelativeDmCotangentPresentation g} {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J) :
    let P := U.chartComparison
    let t := smoothAtlasCechMap h hB hS J.base G.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB G
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX


    let D := ringedToposTotalLeftPullback _ _ (Ringed d)

    let c : DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS J.base G.base
        P.baseMap P.baseComm) ⟶
        DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} (Ringed t).structureMap) :=
      DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS J.base G.base
        P.baseMap P.baseComm)
    IsIso ((unboundedTotalDirectImage ε).map (D.map c)) := by
  exact smoothPullbackToCotangentPullback_isIso hX hB hS G J U.chartComparison U.atlasLift

set_option backward.isDefEq.respectTransparency true
/-- On one presentation the canonical transitivity arrow is the direct image of
the boundary, with the smooth correction invertible after direct image. -/
theorem bigJFixed_site_boundary
    {X B S : StackInGroupoids.{0}} {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {G : RelativeDmCotangentPresentation g} {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J) :
    let P := U.chartComparison
    let t := smoothAtlasCechMap h hB hS J.base G.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB G
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX

    BigJFixedSiteBoundary (Ringed t).structureMap (Ringed d) ε
      (DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS J.base G.base
        P.baseMap P.baseComm)) U.transitivity := by
  dsimp only

  obtain ⟨z,ζ,hz,hζ,eq⟩ := U.canonical.2
  have finish := bigJFixed_site_from_image (N := U.pullback)
    (Ringed (smoothAtlasCechMap h hB hS J.base G.base U.chartComparison.baseMap U.chartComparison.baseComm)).structureMap (Ringed (presentationCechMap hX hB G))
    (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX)
    (DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS J.base G.base
      U.chartComparison.baseMap U.chartComparison.baseComm)) U.transitivity
  have first := finish z ζ
  have second := first U.pullback_eq hz hζ
  have hc := bigJFixed_site_correction U
  dsimp only at hc
  have third := second hc
  unfold descendToPresentationCotangent descendFromCechPullback smoothPullbackToCotangentPullback
    cechDerivedPullbackToDm cechTowerConnecting at eq
  dsimp only [Functor.comp_map] at eq
  dsimp only [presentationCechMap, representedSmoothCech, Functor.mapTriangle,
    Pretriangulated.Triangle.mk, RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, smoothRelativeCotangentPullbackToDm,
    cechDerivedPullbackToDm, Functor.comp_obj] at third eq ⊢
  with_reducible exact third eq

end HodgeAtoms.Stack
