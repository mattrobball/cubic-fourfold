module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
public import TauCeti.Algebra.Homology.Adjunction
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular

universe u

namespace HodgeAtoms.SheafSingular

@[blueprint "ext_pullback_high_extension_mate_transport"]
theorem ext_pullback_high_extension_mate_transport (R : Type u) [CommRing R] {Y' Z' : TopCat.{u}}
    (g : Y' ⟶ Z') [(TopCat.Sheaf.pullback AddCommGrpCat.{u} g).Additive] :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{u} g
    let SZ := (singularCochainSheafComplex R Z').extend ComplexShape.embeddingUpNat
    let SY := (singularCochainSheafComplex R Y').extend ComplexShape.embeddingUpNat
    let C_Z := singularCochainSheafComplex R Z'
    let C_Y := singularCochainSheafComplex R Y'
    let F_N := F.mapHomologicalComplex (ComplexShape.up ℕ)
    let adjN := (Adjunction.mapHomologicalComplex (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
      ) (ComplexShape.up ℕ))
    let GWY := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y'
    let ΓY_N := GWY.mapHomologicalComplex (ComplexShape.up ℕ)
    let FWY := TopCat.Sheaf.forget AddCommGrpCat.{u} Y'
    let EWY := (evaluation (Opens Y')ᵒᵖ AddCommGrpCat.{u}).obj (.op ⊤)
    let : FWY.Additive := (fun U => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{u} U).Additive)) Y'
    let : EWY.Additive := by dsimp [EWY]; infer_instance
    let : GWY.Additive := (fun U => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) Y'
    let eCompY : FWY ⋙ EWY ≅ GWY := Iso.refl _
    let βF : TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) ≅
        ((ΓY_N.obj (F_N.obj C_Z)).extend ComplexShape.embeddingUpNat) :=
      ((GWY.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (HomologicalComplex.mapExtendCanonicalIso F C_Z ComplexShape.embeddingUpNat)) ≪≫
        HomologicalComplex.mapExtendCanonicalIso GWY (F_N.obj C_Z)
          ComplexShape.embeddingUpNat
    let βY : TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex SY ≅
        (globalSingularCochainSheafComplex R Y').extend ComplexShape.embeddingUpNat :=
      HomologicalComplex.mapExtendCanonicalIso GWY C_Y ComplexShape.embeddingUpNat ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u}).mapIso
          ((Functor.mapHomologicalComplexCompIso eCompY (ComplexShape.up ℕ)).app C_Y).symm
    let q_N : F_N.obj C_Z ⟶ C_Y :=
      F_N.map (singularRestrictionSheafComplex R g) ≫
        adjN.counit.app C_Y
    let ΓpbMap : TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) ⟶
        TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex SY :=
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y').mapHomologicalComplex
        (ComplexShape.up ℤ)).map (singularCochainSheafPullbackMap R g)
    ΓpbMap ≫ βY.hom = βF.hom ≫
      HomologicalComplex.extendMap (ΓY_N.map q_N) ComplexShape.embeddingUpNat := by
  intro F SZ SY C_Z C_Y F_N adjN GWY ΓY_N FWY EWY _ _ _ eCompY βF βY q_N ΓpbMap
  have hβY : βY.hom = (HomologicalComplex.mapExtendCanonicalIso GWY C_Y ComplexShape.embeddingUpNat).hom := by
    have hinv : ((Functor.mapHomologicalComplexCompIso eCompY (ComplexShape.up ℕ)).app C_Y).inv = 𝟙 _ := by
      apply HomologicalComplex.hom_ext
      intro n
      rfl
    change (HomologicalComplex.mapExtendCanonicalIso GWY C_Y ComplexShape.embeddingUpNat).hom ≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u}).map
          ((Functor.mapHomologicalComplexCompIso eCompY (ComplexShape.up ℕ)).app C_Y).inv = _
    erw [hinv, CategoryTheory.Functor.map_id, Category.comp_id]
  have hpb : singularCochainSheafPullbackMap R g =
      (HomologicalComplex.mapExtendCanonicalIso F C_Z ComplexShape.embeddingUpNat).hom ≫
        HomologicalComplex.extendMap q_N ComplexShape.embeddingUpNat := by
    dsimp only [singularCochainSheafPullbackMap]
    congr 1
    congr 1
    apply HomologicalComplex.hom_ext
    intro p
    change F.map ((singularRestrictionSheafComplex R g).f p) ≫
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).counit.app (C_Y.X p) =
      (F_N.map (singularRestrictionSheafComplex R g)).f p ≫ (adjN.counit.app C_Y).f p
    rw [Adjunction.mapHomologicalComplex_counit_app_f]
    rfl
  rw [hβY]
  dsimp only [ΓpbMap, βF, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
  rw [hpb, CategoryTheory.Functor.map_comp]
  erw [Category.assoc,
    HomologicalComplex.mapExtendCanonicalIso_naturality GWY (F_N.obj C_Z)
      ComplexShape.embeddingUpNat q_N, ← Category.assoc]

end HodgeAtoms.SheafSingular
