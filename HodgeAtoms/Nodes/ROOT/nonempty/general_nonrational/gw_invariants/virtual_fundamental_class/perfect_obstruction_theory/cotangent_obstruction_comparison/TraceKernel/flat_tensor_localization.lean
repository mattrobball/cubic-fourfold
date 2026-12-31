module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftLocalization
import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor
import Mathlib.CategoryTheory.Localization.Predicate

public section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512 in
/-- On a ringed site, tensoring on the left in the derived category with a flat-term K-flat
complex is naturally isomorphic to tensoring on the left at the complex level and then
localizing; on flat-term K-flat complexes the isomorphism is the localization tensorator. -/
theorem flatTensorLeftLocalizationIso.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i)) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    ∃ e : DerivedCategory.Q ⋙ MonoidalCategory.tensorLeft (DerivedCategory.Q.obj K) ≅
        ((MonoidalCategory.curriedTensor A).map₂CochainComplex.obj K) ⋙ DerivedCategory.Q,
      ∀ (M : CochainComplex A ℤ) (hM : M.IsKFlat ∧ ∀ i, _root_.Flat R (M.X i)),
        e.app M = ringedSiteDerivedFlatTensorIso R K M hK hM := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  have : K.IsKFlat := hK.1
  let Q : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  let T : CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
    (MonoidalCategory.curriedTensor A).map₂CochainComplex.obj K
  let P := NativeZariskiLiftAssembly.FlatKFlatOf R
  let L : P.FullSubcategory ⥤ DerivedCategory A := P.ι ⋙ Q
  let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι
  have hloc : L.IsLocalization W := NativeZariskiLiftAssembly.flatSubcategoryQ_isLocalization R
  let N : L ⋙ MonoidalCategory.tensorLeft (Q.obj K) ≅ L ⋙ K.kFlatTensor :=
    NatIso.ofComponents
      (fun X =>
        ringedSiteDerivedFlatTensorIso R K X.obj hK X.property ≪≫
          ((CochainComplex.kFlatTensorModelIso K).app X.obj).symm)
      (by
        intro X Y g
        let rX := ringedSiteDerivedFlatTensorIso R K X.obj hK X.property
        let rY := ringedSiteDerivedFlatTensorIso R K Y.obj hK Y.property
        let mX := (CochainComplex.kFlatTensorModelIso K).app X.obj
        let mY := (CochainComplex.kFlatTensorModelIso K).app Y.obj
        change (MonoidalCategory.tensorLeft (Q.obj K)).map (Q.map g.hom) ≫
            (rY.hom ≫ mY.inv) =
          (rX.hom ≫ mX.inv) ≫ K.kFlatTensor.map (Q.map g.hom)
        have hF : (MonoidalCategory.tensorLeft (Q.obj K)).map (Q.map g.hom) =
            Q.map (𝟙 K) ⊗ₘ Q.map g.hom := by
          rw [Q.map_id, MonoidalCategory.id_tensorHom]
          rfl
        have hr := ringedSiteDerivedFlatTensorIso_naturality (R := R) (K := K) (M := X.obj)
          (K' := K) (M' := Y.obj) (f := 𝟙 K) (g := g.hom) hK X.property hK Y.property
        have hr' : (Q.map (𝟙 K) ⊗ₘ Q.map g.hom) ≫ rY.hom =
            rX.hom ≫ Q.map (HomologicalComplex.tensorHom (𝟙 K) g.hom) := by
          simpa only [rX, rY] using hr
        have hTmap : T.map g.hom =
            HomologicalComplex.tensorHom (𝟙 K) g.hom := rfl
        have hm0 := ((CochainComplex.kFlatTensorModelIso K).inv.naturality (g.hom))
        have hm0' : Q.map (T.map g.hom) ≫
              (CochainComplex.kFlatTensorModelIso K).inv.app Y.obj =
            (CochainComplex.kFlatTensorModelIso K).inv.app X.obj ≫
              K.kFlatTensor.map (Q.map g.hom) := by
          simpa only [Functor.comp_map] using hm0
        have hm' : Q.map (HomologicalComplex.tensorHom (𝟙 K) g.hom) ≫ mY.inv =
            mX.inv ≫ K.kFlatTensor.map (Q.map g.hom) := by
          rw [hTmap] at hm0'
          simpa only [mX, mY, Iso.app_inv] using hm0'
        rw [hF]
        calc
          (Q.map (𝟙 K) ⊗ₘ Q.map g.hom) ≫ (rY.hom ≫ mY.inv)
              = ((Q.map (𝟙 K) ⊗ₘ Q.map g.hom) ≫ rY.hom) ≫ mY.inv := by
                simp only [Category.assoc]
          _ = (rX.hom ≫ Q.map (HomologicalComplex.tensorHom (𝟙 K) g.hom)) ≫
                mY.inv := by rw [hr']
          _ = rX.hom ≫
                (Q.map (HomologicalComplex.tensorHom (𝟙 K) g.hom) ≫ mY.inv) := by
                simp only [Category.assoc]
          _ = rX.hom ≫ (mX.inv ≫ K.kFlatTensor.map (Q.map g.hom)) := by rw [hm']
          _ = (rX.hom ≫ mX.inv) ≫ K.kFlatTensor.map (Q.map g.hom) := by
                simp only [Category.assoc])
  let eD : MonoidalCategory.tensorLeft (Q.obj K) ≅ K.kFlatTensor :=
    (Localization.fullyFaithfulWhiskeringLeft L W (DerivedCategory A)).preimageIso N
  let e : Q ⋙ MonoidalCategory.tensorLeft (Q.obj K) ≅ T ⋙ Q :=
    Functor.isoWhiskerLeft Q eD ≪≫ CochainComplex.kFlatTensorModelIso K
  refine ⟨e, ?_⟩
  intro M hM
  let X : P.FullSubcategory := ⟨M, hM⟩
  apply Iso.ext
  change e.hom.app M = (ringedSiteDerivedFlatTensorIso R K M hK hM).hom
  have hE : e.hom.app M = eD.hom.app (Q.obj M) ≫
      (CochainComplex.kFlatTensorModelIso K).hom.app M := by
    simp only [e, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app]
  rw [hE]
  have hcomp : eD.hom.app (Q.obj M) = N.hom.app X := by
    have h := congr_app
      ((Localization.fullyFaithfulWhiskeringLeft L W (DerivedCategory A)).map_preimage N.hom) X
    simpa [eD, L, P, X, Functor.FullyFaithful.preimageIso_hom] using h
  rw [hcomp]
  have hNapp : N.hom.app X = (ringedSiteDerivedFlatTensorIso R K M hK hM).hom ≫
      ((CochainComplex.kFlatTensorModelIso K).app M).inv := by
    simp only [N, X, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom]
  rw [hNapp, Category.assoc]
  have hm : ((CochainComplex.kFlatTensorModelIso K).app M).inv ≫
      (CochainComplex.kFlatTensorModelIso K).hom.app M = 𝟙 _ := by
    simp
  rw [hm]
  simp

end HodgeAtoms.Stack
