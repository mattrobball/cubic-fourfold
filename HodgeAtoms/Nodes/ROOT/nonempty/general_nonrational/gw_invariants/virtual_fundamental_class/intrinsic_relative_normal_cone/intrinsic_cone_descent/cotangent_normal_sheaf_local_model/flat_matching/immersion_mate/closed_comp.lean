module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_application
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.change_middle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_squares.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate.api
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

attribute [local instance] _root_.Child1

/-- Generic adjunction computation: if `e.hom` is the hom-equivalence
transpose of `bc`, then pulling back `R.map w ≫ e.inv` along the left
adjoint and composing with `bc` is the counit at the source of `w`
followed by `w`. -/
theorem chartImmersion_adjunction_counit {C D : Type w} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C} {Y W : D} {w : W ⟶ Y}
    {e : X ≅ R.obj Y} {bc : L.obj X ⟶ Y} (he : e.hom = adj.homEquiv X Y bc) :
    L.map (R.map w ≫ e.inv) ≫ bc = adj.counit.app W ≫ w := by
  have hbc : bc = (adj.homEquiv X Y).symm e.hom := by
    rw [he]
    exact (Equiv.symm_apply_apply _ _).symm
  rw [hbc, Adjunction.homEquiv_symm_apply, CategoryTheory.Functor.map_comp,
    ← Category.assoc, Category.assoc (L.map (R.map w)) (L.map e.inv) (L.map e.hom),
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact adj.counit.naturality w

set_option backward.isDefEq.respectTransparency false in
theorem chartClosedCounit_comp
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (B : RelativeDmCotangentPresentation (X := X) (S := S) f)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
      let idT : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
      let idT' : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
      let hIdT := stackIdentity_isRepresentable X
      let hIdT' := stackIdentity_isRepresentable S
      let g := inducedEtaleRingedToposMorphism f hS hX
      let cell : f ≫ idT' ≅ idT ≫ f :=
        Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f ≪≫
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
      let d := presentationCechMap hX hS.isAlgebraicStack B
      let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
      let ε := relativeCotangentAugmentation hX.isAlgebraicStack idT hIdT B.source hX
      let ε' := relativeCotangentAugmentation hS.isAlgebraicStack idT' hIdT' B.base hS
      let diagram := representedSmoothCech X hX.isAlgebraicStack B.source
      letI := cechSiteHasDerivedCategory diagram
      ∀ (qAux : _ ⟶ _)
          (points : relativeCechSquareHasPoints hS.isAlgebraicStack hX.isAlgebraicStack
            idT' idT hIdT' hIdT f f cell B.base B.source B.chartMap B.chartComm d qAux)
          (δ : Sheaf.RingedToposMorphism.Iso (ε'.comp φ) (g.comp ε)),
        relativeCechSquareAugmentationOnRepresentables hS hX
          hS.isAlgebraicStack hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell
          B.base B.source B.chartMap B.chartComm points δ →
        let L := Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor)
          (SimplicialSpaceEtaleSite.structureSheaf diagram) ε
        let adj := (Sheaf.derivedPullbackDirectImageAdjunction.{u+1} _ _ ε).derivedAdj
        let bc := ringedToposCotangentBaseChange.{u+1} g φ ε' ε (ringedToposIsoSymm δ)
        ∀ (W : DerivedCategory (SheafOfModules.{u+1}
             (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf diagram))))
          (w : W ⟶ ringedToposCotangentComplex.{u+1} φ),
          L.map ((unboundedTotalDirectImage ε).map w ≫ (dmCotangentPresentationIso hX hS f B).inv) ≫
            bc = adj.counit.app W ≫ w := by
  intro idT idT' hIdT hIdT' g cell d φ ε ε' diagram qAux points δ hδ L adj bc W w
  let := cechSiteHasDerivedCategory diagram
  have h := chartClosedCounit hX hS f B qAux points δ hδ
  rw [ringedToposCotangentAugmentationMate_def] at h
  exact chartImmersion_adjunction_counit adj (w := w)
    (e := dmCotangentPresentationIso hX hS f B) (bc := bc) h

end HodgeAtoms.Stack
