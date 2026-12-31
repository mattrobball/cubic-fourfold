module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual

public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Under the canonical degree identifications, the dual differential is signed
precomposition by the original differential. -/
theorem sheafCochainDual_d
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (i j : ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    D.d (-j) (-i) ≫ (dIso i).hom =
      ((-j + 1).negOnePow : ℤ) • ((dIso j).hom ≫ dual.map (K.d i j).op) := by
  intro A D dual dIso
  let U : CochainComplex A ℤ := ((MonoidalClosed.internalHom.flip.obj
    (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((CochainComplex.opEquivalence A).functor.obj (op K))
  have h := CochainComplex.scaleDifferential_d U (fun k => (k + 1).negOnePow) (-j) (-i)
  have key (a b : ℤ) (ha : a = i) (hb : b = j) :
      dual.map (K.d a b).op ≫ (dual.mapIso (eqToIso (congrArg K.X ha)).op).inv =
        (dual.mapIso (eqToIso (congrArg K.X hb)).op).inv ≫ dual.map (K.d i j).op := by
    subst a b
    simp
  have hx (n : ℤ) : (dIso n).hom =
      (CochainComplex.scaleDifferentialXIso U (fun k => (k + 1).negOnePow) (-n)).hom ≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg n))).op).inv := by
    show ((CochainComplex.scaleDifferentialXIso U (fun k => (k + 1).negOnePow) (-n)) ≪≫
      (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg n))).op).symm).hom = _
    rw [Iso.trans_hom, Iso.symm_hom]
  have hu : U.d (-j) (-i) = dual.map (K.d (- -i) (- -j)).op := by
    simp [U, dual, A, CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence]
  rw [hu] at h
  show (U.scaleDifferential (fun k => (k + 1).negOnePow)).d (-j) (-i) ≫ (dIso i).hom = _
  rw [hx, ← Category.assoc, h, Preadditive.zsmul_comp, hx,
    Category.assoc, key _ _ (Int.neg_neg i) (Int.neg_neg j)]
  congr 1

/-- The degree identifications of the cochain dual are natural in cochain maps. -/
theorem sheafCochainDual_map_degree
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u}) :
    ∀ {K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ}
      (f : K₂ ⟶ K₁) (i : ℤ),
      let dual := (MonoidalClosed.internalHom.flip).obj
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))
      let dIsoOf (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ) (i : ℤ) :
          ((sheafCochainDual T).obj (Opposite.op K)).X (-i) ≅ dual.obj (Opposite.op (K.X i)) :=
        CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
          (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
      ((sheafCochainDual T).map (Opposite.op f)).f (-i) ≫ (dIsoOf K₂ i).hom =
        (dIsoOf K₁ i).hom ≫ (MonoidalClosed.pre (f.f i)).app
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) := by
    intro K₁ K₂ f i
    dsimp only
    have hpre : (MonoidalClosed.pre (f.f i)).app
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf T))) =
        ((MonoidalClosed.internalHom.flip).obj
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).map (Opposite.op (f.f i)) := rfl
    have hmap : ((sheafCochainDual T).map (Opposite.op f)).f (-i) =
        (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)).hom ≫
          ((MonoidalClosed.internalHom.flip).obj
            (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).map (Opposite.op (f.f (- -i))) ≫
          (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)).inv := by
      simp only [sheafCochainDual, Functor.comp_map,
        CochainComplex.scaleDifferentialFunctor_map, CochainComplex.scaleDifferentialMap_f,
        Functor.mapHomologicalComplex_map_f, CochainComplex.opEquivalence,
        ChainComplex.cochainComplexEquivalence]
      rfl
    rw [hmap, hpre]
    have key (a : ℤ) (ha : a = i) :
        ((MonoidalClosed.internalHom.flip).obj
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).map (Opposite.op (f.f a)) ≫
            (((MonoidalClosed.internalHom.flip).obj
              (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).mapIso
                (eqToIso (congrArg K₂.X ha)).op).inv =
          (((MonoidalClosed.internalHom.flip).obj
            (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).mapIso
              (eqToIso (congrArg K₁.X ha)).op).inv ≫
            ((MonoidalClosed.internalHom.flip).obj
              (𝟙_ (SheafOfModules.{u} (ringCatSheaf T)))).map (Opposite.op (f.f i)) := by
      subst a
      simp
    erw [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.trans_hom]
    simp only [Iso.symm_hom]
    erw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
      CategoryTheory.Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    erw [← CategoryTheory.Category.assoc, key (- -i) (Int.neg_neg i)]
    try erw [CategoryTheory.Category.assoc]

end HodgeAtoms
