module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
public import TauCeti.Algebra.Homology.Adjunction
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular

namespace HodgeAtoms.SheafSingular

universe u

@[blueprint "ext_pullback_high_extension_unit_transport"]
theorem ext_pullback_high_extension_unit_transport {Y' Z' : TopCat.{u}}
    (g : Y' ⟶ Z') [(TopCat.Sheaf.pullback AddCommGrpCat.{u} g).Additive]
    (C : HomologicalComplex (TopCat.Sheaf AddCommGrpCat.{u} Z') (ComplexShape.up ℕ)) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{u} g
    let SZ := C.extend ComplexShape.embeddingUpNat
    let F_N := F.mapHomologicalComplex (ComplexShape.up ℕ)
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
    let adjN := (Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℕ)
    let GWZ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z'
    let GWY := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y'
    let ΓZ_N := GWZ.mapHomologicalComplex (ComplexShape.up ℕ)
    let ΓY_N := GWY.mapHomologicalComplex (ComplexShape.up ℕ)
    let FWZ := TopCat.Sheaf.forget AddCommGrpCat.{u} Z'
    let EWZ := (evaluation (Opens Z')ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    let : FWZ.Additive := (fun U => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{u} U).Additive) ) Z'
    let : EWZ.Additive := by dsimp [EWZ]; infer_instance
    let : GWZ.Additive := (fun U => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive) ) Z'
    let eCompZ : FWZ ⋙ EWZ ≅ GWZ := Iso.refl _
    let FWY := TopCat.Sheaf.forget AddCommGrpCat.{u} Y'
    let EWY := (evaluation (Opens Y')ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    let : FWY.Additive := (fun U => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{u} U).Additive) ) Y'
    let : EWY.Additive := by dsimp [EWY]; infer_instance
    let : GWY.Additive := (fun U => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive) ) Y'
    let eCompY : FWY ⋙ EWY ≅ GWY := Iso.refl _
    let βZ : TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex SZ ≅
        (((FWZ ⋙ EWZ).mapHomologicalComplex (ComplexShape.up ℕ)).obj C).extend
          ComplexShape.embeddingUpNat :=
      HomologicalComplex.mapExtendCanonicalIso GWZ C ComplexShape.embeddingUpNat ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
          ((Functor.mapHomologicalComplexCompIso eCompZ (ComplexShape.up ℕ)).app C).symm
    let βF : TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) ≅
        ((ΓY_N.obj (F_N.obj C)).extend ComplexShape.embeddingUpNat) :=
      ((GWY.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (HomologicalComplex.mapExtendCanonicalIso F C ComplexShape.embeddingUpNat)) ≪≫
        HomologicalComplex.mapExtendCanonicalIso GWY (F_N.obj C)
          ComplexShape.embeddingUpNat
    let ΓunitMap : TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex SZ ⟶
        TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) :=
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').mapHomologicalComplex
        (ComplexShape.up ℤ)).map
        (((Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℤ)).unit.app SZ)
    ΓunitMap ≫ βF.hom = βZ.hom ≫
      HomologicalComplex.extendMap (ΓZ_N.map (adjN.unit.app C))
        ComplexShape.embeddingUpNat := by
  intro F SZ F_N adj adjN GWZ GWY ΓZ_N ΓY_N FWZ EWZ _ _ _ eCompZ FWY EWY _ _ _ eCompY βZ βF ΓunitMap
  have hβZ : βZ.hom = (HomologicalComplex.mapExtendCanonicalIso GWZ C ComplexShape.embeddingUpNat).hom := by
    have hinv : ((Functor.mapHomologicalComplexCompIso eCompZ (ComplexShape.up ℕ)).app C).inv = 𝟙 _ := by
      apply HomologicalComplex.hom_ext
      intro n
      rfl
    change (HomologicalComplex.mapExtendCanonicalIso GWZ C ComplexShape.embeddingUpNat).hom ≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u}).map
          ((Functor.mapHomologicalComplexCompIso eCompZ (ComplexShape.up ℕ)).app C).inv = _
    erw [hinv, CategoryTheory.Functor.map_id, Category.comp_id]
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : 0 ≤ j
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hm : ComplexShape.embeddingUpNat.f m = (m : ℤ) := rfl
    change ΓunitMap.f (m : ℤ) ≫ βF.hom.f (m : ℤ) =
      βZ.hom.f (m : ℤ) ≫ (HomologicalComplex.extendMap (ΓZ_N.map (adjN.unit.app C))
        ComplexShape.embeddingUpNat).f (m : ℤ)
    rw [hβZ]
    have hβFf : βF.hom.f (m : ℤ) =
        GWY.map ((HomologicalComplex.mapExtendCanonicalIso F C ComplexShape.embeddingUpNat).hom.f (m : ℤ)) ≫
          (HomologicalComplex.mapExtendCanonicalIso GWY (F_N.obj C) ComplexShape.embeddingUpNat).hom.f (m : ℤ) := rfl
    have hΓf : ΓunitMap.f (m : ℤ) = GWZ.map (adj.unit.app (SZ.X (m : ℤ))) := by
      change GWZ.map ((((Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℤ)).unit.app SZ).f (m :
          ℤ)) = _
      rw [Adjunction.mapHomologicalComplex_unit_app_f]
    have hΓNf : (ΓZ_N.map (adjN.unit.app C)).f m = GWZ.map (adj.unit.app (C.X m)) := by
      change GWZ.map ((adjN.unit.app C).f m) = _
      rw [Adjunction.mapHomologicalComplex_unit_app_f]
    rw [hβFf, hΓf,
      HomologicalComplex.mapExtendCanonicalIso_hom_f F C ComplexShape.embeddingUpNat hm,
      HomologicalComplex.mapExtendCanonicalIso_hom_f GWY (F_N.obj C) ComplexShape.embeddingUpNat hm,
      HomologicalComplex.mapExtendCanonicalIso_hom_f GWZ C ComplexShape.embeddingUpNat hm,
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat hm, hΓNf]
    have hnat := adj.unit.naturality (C.extendXIso ComplexShape.embeddingUpNat hm).hom
    dsimp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map] at hnat
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    change GWZ.map (adj.unit.app (SZ.X (m : ℤ))) ≫
        GWZ.map ((TopCat.Sheaf.pushforward AddCommGrpCat g).map
          (F.map (C.extendXIso ComplexShape.embeddingUpNat hm).hom)) ≫
        GWY.map ((F_N.obj C).extendXIso ComplexShape.embeddingUpNat hm).inv ≫
        GWY.map ((F_N.obj C).extendXIso ComplexShape.embeddingUpNat hm).hom ≫
        ((ΓY_N.obj (F_N.obj C)).extendXIso ComplexShape.embeddingUpNat hm).inv =
      GWZ.map (C.extendXIso ComplexShape.embeddingUpNat hm).hom ≫
        ((ΓZ_N.obj C).extendXIso ComplexShape.embeddingUpNat hm).inv ≫
        ((ΓZ_N.obj C).extendXIso ComplexShape.embeddingUpNat hm).hom ≫
        GWZ.map (adj.unit.app (C.X m)) ≫
        ((ΓY_N.obj (F_N.obj C)).extendXIso ComplexShape.embeddingUpNat hm).inv
    have hinvY : GWY.map ((F_N.obj C).extendXIso ComplexShape.embeddingUpNat hm).inv ≫
        GWY.map ((F_N.obj C).extendXIso ComplexShape.embeddingUpNat hm).hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    erw [reassoc_of% hinvY, Iso.inv_hom_id_assoc, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, ← hnat, CategoryTheory.Functor.map_comp, Category.assoc]
  · exact (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat j
      (fun m h => hj (h ▸ Int.natCast_nonneg m))).eq_of_tgt _ _

end HodgeAtoms.SheafSingular
