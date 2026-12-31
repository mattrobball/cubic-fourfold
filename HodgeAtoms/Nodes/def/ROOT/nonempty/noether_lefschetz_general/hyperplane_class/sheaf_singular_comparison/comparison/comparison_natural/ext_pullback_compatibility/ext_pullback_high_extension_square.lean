module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
public import HodgeConjecture.Mathlib.Algebra.Homology.Notation
public import TauCeti.Algebra.Homology.Adjunction
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_high_extension_unit_transport
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_high_extension_mate_transport
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

/-- The global-sections restriction through the pullback sheaf map is compatible
with the extension-by-zero comparison isomorphisms. -/
@[blueprint "ext_pullback_high_extension_square"]
theorem ext_pullback_high_extension_square {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] (k : ℤ) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let SZ := (singularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat
    let SY := (singularCochainSheafComplex ℤ Y').extend ComplexShape.embeddingUpNat
    let P2 : globalSingularCochainSheafComplex ℤ Z' ⟶
        globalSingularCochainSheafComplex ℤ Y' :=
      globalSingularSheafRestriction ℤ g
    let ΓunitMap : TopCat.Sheaf.globalSectionsComplexInt Z' SZ ⟶
        TopCat.Sheaf.globalSectionsComplexInt Y'
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) :=
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').mapHomologicalComplex
        ℤᵘᵖ).map
        (((Adjunction.mapHomologicalComplex (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
            g)
          (ComplexShape.up ℤ))).unit.app SZ)
    let ΓpbMap : TopCat.Sheaf.globalSectionsComplexInt Y'
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) ⟶
        TopCat.Sheaf.globalSectionsComplexInt Y' SY :=
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y').mapHomologicalComplex
        ℤᵘᵖ).map (singularCochainSheafPullbackMap ℤ g)
    let ρC := ΓunitMap ≫ ΓpbMap
    let FWZ := TopCat.Sheaf.forget AddCommGrpCat.{0} Z'
    let EWZ := (evaluation (Opens Z')ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    let GWZ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z'
    let : FWZ.Additive := (fun (U : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) Z'
    let : EWZ.Additive := by dsimp [EWZ]; infer_instance
    let : GWZ.Additive := (fun (U : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) Z'
    let eCompZ : FWZ ⋙ EWZ ≅ GWZ := Iso.refl _
    let FWY := TopCat.Sheaf.forget AddCommGrpCat.{0} Y'
    let EWY := (evaluation (Opens Y')ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    let GWY := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y'
    let : FWY.Additive := (fun (U : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) Y'
    let : EWY.Additive := by dsimp [EWY]; infer_instance
    let : GWY.Additive := (fun (U : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) Y'
    let eCompY : FWY ⋙ EWY ≅ GWY := Iso.refl _
    let βZ : TopCat.Sheaf.globalSectionsComplexInt Z' SZ ≅
        (globalSingularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat :=
      HomologicalComplex.mapExtendCanonicalIso GWZ (singularCochainSheafComplex ℤ Z')
          ComplexShape.embeddingUpNat ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
          ((Functor.mapHomologicalComplexCompIso eCompZ (ComplexShape.up ℕ)).app
            (singularCochainSheafComplex ℤ Z')).symm
    let βY : TopCat.Sheaf.globalSectionsComplexInt Y' SY ≅
        (globalSingularCochainSheafComplex ℤ Y').extend ComplexShape.embeddingUpNat :=
      HomologicalComplex.mapExtendCanonicalIso GWY (singularCochainSheafComplex ℤ Y')
          ComplexShape.embeddingUpNat ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
          ((Functor.mapHomologicalComplexCompIso eCompY (ComplexShape.up ℕ)).app
            (singularCochainSheafComplex ℤ Y')).symm
    ∀ (c : (TopCat.Sheaf.globalSectionsComplexInt Z' SZ).homology k),
      (HomologicalComplex.homologyMapIso βY k).hom (HomologicalComplex.homologyMap ρC k c) =
      HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) k
        ((HomologicalComplex.homologyMapIso βZ k).hom c) := by
  intro F SZ SY P2 ΓunitMap ΓpbMap ρC FWZ EWZ GWZ _ _ _ eCompZ
    FWY EWY GWY _ _ _ eCompY βZ βY c
  have hmap : ρC ≫ βY.hom = βZ.hom ≫
      HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat := by
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat g
    let C_Z := singularCochainSheafComplex ℤ Z'
    let C_Y := singularCochainSheafComplex ℤ Y'
    let F_N := F.mapHomologicalComplex (ComplexShape.up ℕ)
    let G_N := (TopCat.Sheaf.pushforward AddCommGrpCat g).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let adjN := (Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℕ)
    let ΓZ_N := GWZ.mapHomologicalComplex (ComplexShape.up ℕ)
    let ΓY_N := GWY.mapHomologicalComplex (ComplexShape.up ℕ)
    let r_N := singularRestrictionSheafComplex ℤ g
    let q_N := F_N.map r_N ≫ adjN.counit.app C_Y
    have hnat : adjN.unit.app C_Z ≫ G_N.map (F_N.map r_N) =
        r_N ≫ adjN.unit.app (G_N.obj C_Y) := by
      simpa only [Functor.comp_map] using adjN.unit_naturality r_N
    have hAdj : adjN.unit.app C_Z ≫ G_N.map q_N = r_N := by
      calc
        adjN.unit.app C_Z ≫ G_N.map q_N =
            (adjN.unit.app C_Z ≫ G_N.map (F_N.map r_N)) ≫
              G_N.map (adjN.counit.app C_Y) := by
          simp [q_N, Category.assoc]
        _ = (r_N ≫ adjN.unit.app (G_N.obj C_Y)) ≫
            G_N.map (adjN.counit.app C_Y) := by
          rw [hnat]
        _ = r_N := by
          rw [Category.assoc, adjN.right_triangle_components, Category.comp_id]
    have hΓ : ΓZ_N.map (adjN.unit.app C_Z) ≫ ΓY_N.map q_N = P2 := by
      change ΓZ_N.map (adjN.unit.app C_Z) ≫
        ΓZ_N.map (G_N.map q_N) = ΓZ_N.map r_N
      rw [← Functor.map_comp, hAdj]
    let βF :=
      ((GWY.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (HomologicalComplex.mapExtendCanonicalIso F C_Z ComplexShape.embeddingUpNat)) ≪≫
        HomologicalComplex.mapExtendCanonicalIso GWY (F_N.obj C_Z)
          ComplexShape.embeddingUpNat
    have hunit : ΓunitMap ≫ βF.hom = βZ.hom ≫
        HomologicalComplex.extendMap (ΓZ_N.map (adjN.unit.app C_Z))
          ComplexShape.embeddingUpNat := by
      exact ext_pullback_high_extension_unit_transport g C_Z
    have hmate : ΓpbMap ≫ βY.hom = βF.hom ≫
        HomologicalComplex.extendMap (ΓY_N.map q_N) ComplexShape.embeddingUpNat := by
      exact ext_pullback_high_extension_mate_transport ℤ g
    let extU := HomologicalComplex.extendMap (ΓZ_N.map (adjN.unit.app C_Z))
      ComplexShape.embeddingUpNat
    let extQ := HomologicalComplex.extendMap (ΓY_N.map q_N) ComplexShape.embeddingUpNat
    have hmap₁ : ρC ≫ βY.hom = (ΓunitMap ≫ βF.hom) ≫ extQ := by
      dsimp [ρC]
      rw [Category.assoc, hmate]
      exact (Category.assoc ΓunitMap βF.hom extQ).symm
    have hmap₂ : (ΓunitMap ≫ βF.hom) ≫ extQ = (βZ.hom ≫ extU) ≫ extQ :=
      congrArg (fun f => f ≫ extQ) hunit
    have hmap₃ : (βZ.hom ≫ extU) ≫ extQ = βZ.hom ≫ (extU ≫ extQ) := by
      exact (Category.assoc βZ.hom extU extQ).symm
    have hmap₄ : βZ.hom ≫ (extU ≫ extQ) =
        βZ.hom ≫ HomologicalComplex.extendMap
          ((ΓZ_N.map (adjN.unit.app C_Z)) ≫ (ΓY_N.map q_N))
          ComplexShape.embeddingUpNat :=
      congrArg (fun f => βZ.hom ≫ f)
        ((HomologicalComplex.extendMap_comp
          (ΓZ_N.map (adjN.unit.app C_Z)) (ΓY_N.map q_N)
          ComplexShape.embeddingUpNat).symm)
    have hmap₆ : βZ.hom ≫ HomologicalComplex.extendMap
        ((ΓZ_N.map (adjN.unit.app C_Z)) ≫ (ΓY_N.map q_N))
        ComplexShape.embeddingUpNat = βZ.hom ≫ HomologicalComplex.extendMap P2
        ComplexShape.embeddingUpNat :=
      congrArg (fun f => βZ.hom ≫ HomologicalComplex.extendMap f
        ComplexShape.embeddingUpNat) hΓ
    exact hmap₁.trans (hmap₂.trans (hmap₃.trans (hmap₄.trans hmap₆)))
  have hcomp : HomologicalComplex.homologyMap ρC k ≫
        HomologicalComplex.homologyMap βY.hom k =
      HomologicalComplex.homologyMap βZ.hom k ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) k := by
    rw [← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, hmap]
  rw [HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.homologyMapIso_hom]
  exact ConcreteCategory.congr_hom hcomp c

end HodgeAtoms.SheafSingular
