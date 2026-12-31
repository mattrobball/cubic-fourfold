module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.CategoryTheory.Sites.Continuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.presheafCotangentWhiskerIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExtendScalarsAdjunction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LowerShriekForgetRestrictScalars
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

/-- Step of `smooth_etale_cotangent_augmentation_locality_restriction_source`:
the cotangent cochain complex of a sheaf ring map transports along a
continuous and cocontinuous site functor, under isomorphisms of the source
and target ring sheaves making the square of ring maps commute. -/
@[blueprint "cotangent_cochain_complex_site_transport_iso"]
theorem cotangentCochainComplexOfSheafMap_siteTransportIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj A ⟶ A')
    (β : (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj B ⟶ B')
    [IsIso α] [IsIso β]
    (comm : (F.sheafPushforwardContinuous CommRingCat.{w} K J).map φ ≫ β = α ≫ φ') :
    Nonempty (((SheafOfModules.pushforward (F := F)
          ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map (inv β))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap.{w} φ) ≅
      cotangentCochainComplexOfSheafMap.{w} φ') := by
  let βs : (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) ⟶
      ringCatSheaf B' :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map β
  let βt : ringCatSheaf B' ⟶
      (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map (inv β)
  have hβs_raw : (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map β ≫
      (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map (inv β) =
      𝟙 ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).obj
        ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj B)) := by
    rw [← Functor.map_comp, IsIso.hom_inv_id]
    simp
  have hβt_raw : (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map (inv β) ≫
      (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map β =
      𝟙 ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).obj B') := by
    rw [← Functor.map_comp, IsIso.inv_hom_id]
    simp
  have hβs : βs ≫ βt = 𝟙 _ := hβs_raw
  have hβt : βt ≫ βs = 𝟙 _ := hβt_raw
  let e : ringCatSheaf B' ≅
      (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) :=
    { hom := βt
      inv := βs
      hom_inv_id := hβt
      inv_hom_id := hβs }
  let a : (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) ⟶
      (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) := 𝟙 _
  let R₀ := SheafOfModules.pushforward (F := F) a
  let P := SheafOfModules.pushforward (F := F) βt
  have hfactor : R₀ ⋙ SheafOfModules.restrictScalars βt = P := by
    simpa [R₀, P, a, e] using
      (Stacks.SheafOfModules.pushforward_comp_restrictScalars (F := F) a βt e
        (by simp [a, e]))
  let βs₀ : (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) ⟶
      ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf B') := βs
  haveI : (SheafOfModules.pushforward (F := 𝟭 D) βs₀).IsRightAdjoint := by
    change (SheafOfModules.restrictScalars βs).IsRightAdjoint
    infer_instance
  have adj₁ : SheafOfModules.pullback (F := 𝟭 D)
      (show (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) ⟶
        ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf B') from βs) ⊣
      SheafOfModules.restrictScalars βs := by
    exact SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 D) (J := K) (K := K)
      (show (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) ⟶
        ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf B') from βs)
  have adj₂ : SheafOfModules.restrictScalars βt ⊣
      SheafOfModules.restrictScalars βs := by
    exact (Stacks.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso e).symm.toAdjunction
  have E1 : SheafOfModules.restrictScalars βt ≅
      SheafOfModules.pullback (F := 𝟭 D) βs₀ :=
    Adjunction.leftAdjointUniq adj₂ adj₁
  have E0 : P ≅ R₀ ⋙ SheafOfModules.restrictScalars βt := eqToIso hfactor.symm
  have Esite : P ≅ R₀ ⋙ SheafOfModules.pullback (F := 𝟭 D) βs₀ :=
    E0 ≪≫ Functor.isoWhiskerLeft R₀ E1
  let SB := PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)
  let SFB := PresheafOfModules.sheafification
    (𝟙 ((F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B)).obj)
  let SB' := PresheafOfModules.sheafification (𝟙 (ringCatSheaf B').obj)
  have EsiteSheaf : SB ⋙ R₀ ≅
      PresheafOfModules.pushforward
        (TauCeti.SheafOfModules.pushforwardRingIso (J := K) (K := J) F
          (ringCatSheaf B)).inv ⋙ SFB := by
    dsimp [SB, SFB, R₀, a]
    exact TauCeti.SheafOfModules.pushforwardSheafificationNatIso (J := K) (K := J) F
      (ringCatSheaf B)
  haveI : (PresheafOfModules.pushforward (F := 𝟭 D) βs₀.hom).IsRightAdjoint := by
    change (PresheafOfModules.restrictScalars βs.hom).IsRightAdjoint
    infer_instance
  have Epull : SFB ⋙ SheafOfModules.pullback (F := 𝟭 D) βs₀ ≅
      PresheafOfModules.pullback (F := 𝟭 D) βs₀.hom ⋙ SB' := by
    dsimp [SFB, SB']
    exact SheafOfModules.sheafificationCompPullback (F := 𝟭 D) (J := K) (K := K) βs₀
  have Ecomp : SB ⋙ R₀ ⋙ SheafOfModules.pullback (F := 𝟭 D) βs₀ ≅
      (PresheafOfModules.pushforward
        (TauCeti.SheafOfModules.pushforwardRingIso (J := K) (K := J) F
          (ringCatSheaf B)).inv ⋙
        PresheafOfModules.pullback (F := 𝟭 D) βs₀.hom) ⋙ SB' := by
    calc
      SB ⋙ R₀ ⋙ SheafOfModules.pullback (F := 𝟭 D) βs₀ ≅
          (SB ⋙ R₀) ⋙ SheafOfModules.pullback (F := 𝟭 D) βs₀ :=
        (Functor.associator _ _ _).symm
      _ ≅ (PresheafOfModules.pushforward
            (TauCeti.SheafOfModules.pushforwardRingIso (J := K) (K := J) F
              (ringCatSheaf B)).inv ⋙ SFB) ⋙
            SheafOfModules.pullback (F := 𝟭 D) βs₀ :=
        Functor.isoWhiskerRight EsiteSheaf _
      _ ≅ (PresheafOfModules.pushforward
            (TauCeti.SheafOfModules.pushforwardRingIso (J := K) (K := J) F
              (ringCatSheaf B)).inv ⋙
            PresheafOfModules.pullback (F := 𝟭 D) βs₀.hom) ⋙ SB' := by
        rw [Functor.assoc]
        exact Functor.isoWhiskerLeft _ Epull
  have hρ : (TauCeti.SheafOfModules.pushforwardRingIso (J := K) (K := J) F
      (ringCatSheaf B)).inv = 𝟙 (F.op ⋙ (ringCatSheaf B).obj) := by
    rfl
  let Q : PresheafOfModulesOfCommRing.{w} B.obj ⥤
      PresheafOfModulesOfCommRing.{w} B'.obj :=
    PresheafOfModulesOfCommRing.pushforward₀ F B.obj ⋙
      PresheafOfModulesOfCommRing.pullback (F := 𝟭 D)
        (R := B'.obj) (S := F.op ⋙ B.obj) β.hom
  have Epre : (PresheafOfModules.pushforward
        (TauCeti.SheafOfModules.pushforwardRingIso (J := K) (K := J) F
          (ringCatSheaf B)).inv ⋙
        PresheafOfModules.pullback (F := 𝟭 D) βs₀.hom) ≅ Q := by
    rw [hρ]
    exact Functor.isoWhiskerRight
      (Stacks.PresheafOfModules.pushforwardIdIsoPushforward₀ F (B.obj ⋙ forget₂
        CommRingCat RingCat.{w})) _
  have Efun : SB ⋙ P ≅ Q ⋙ SB' := by
    calc
      SB ⋙ P ≅ SB ⋙ R₀ ⋙ SheafOfModules.pullback (F := 𝟭 D) βs₀ :=
        Functor.isoWhiskerLeft SB Esite
      _ ≅ (PresheafOfModules.pushforward
            (TauCeti.SheafOfModules.pushforwardRingIso (J := K) (K := J) F
              (ringCatSheaf B)).inv ⋙
            PresheafOfModules.pullback (F := 𝟭 D) βs₀.hom) ⋙ SB' := Ecomp
      _ ≅ Q ⋙ SB' := Functor.isoWhiskerRight Epre _
  let αp : F.op ⋙ A.obj ⟶ A'.obj := α.hom
  let βp : F.op ⋙ B.obj ⟶ B'.obj := β.hom
  have hcomm_pre : Functor.whiskerLeft F.op φ.hom ≫ βp = αp ≫ φ'.hom := by
    dsimp [αp, βp]
    exact congrArg (fun f => f.hom) comm
  let eα : (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj A ≅ A' := asIso α
  let eβ : (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj B ≅ B' := asIso β
  have hαiso : IsIso α.hom := by
    refine ⟨eα.inv.hom, ?_, ?_⟩
    · exact congrArg (fun f => f.hom) eα.hom_inv_id
    · exact congrArg (fun f => f.hom) eα.inv_hom_id
  have hβiso : IsIso β.hom := by
    refine ⟨eβ.inv.hom, ?_, ?_⟩
    · exact congrArg (fun f => f.hom) eβ.hom_inv_id
    · exact congrArg (fun f => f.hom) eβ.inv_hom_id
  haveI : IsIso α.hom := hαiso
  haveI : IsIso β.hom := hβiso
  haveI : IsIso αp := by
    dsimp [αp]
    exact hαiso
  haveI : IsIso βp := by
    dsimp [βp]
    exact hβiso
  let W := Classical.choice
    (presheafCotangentSimplicialModule_whiskerIso F φ.hom φ'.hom αp βp
      hcomm_pre)
  let S := cotangentSimplicialModuleOfSheafMap.{w} φ
  let S' := cotangentSimplicialModuleOfSheafMap.{w} φ'
  let Pφ := presheafCotangentSimplicialModule φ.hom
  have Es : S ⋙ P ≅ S' := by
    dsimp [S, S', Pφ] at *
    calc
      (Pφ ⋙ SB) ⋙ P ≅ Pφ ⋙ (SB ⋙ P) := Functor.associator _ _ _
      _ ≅ Pφ ⋙ (Q ⋙ SB') := Functor.isoWhiskerLeft Pφ Efun
      _ ≅ (Pφ ⋙ Q) ⋙ SB' := (Functor.associator _ _ _).symm
      _ ≅ (presheafCotangentSimplicialModule φ'.hom) ⋙ SB' :=
        Functor.isoWhiskerRight W SB'
      _ ≅ S' := Iso.refl _
  let Ealt : (AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ P) ≅
      (AlgebraicTopology.alternatingFaceMapComplex _).obj S' :=
    (AlgebraicTopology.alternatingFaceMapComplex _).mapIso Es
  have halt : (P.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj S) =
      (AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ P) := by
    exact congrArg (fun G => G.obj S) (AlgebraicTopology.map_alternatingFaceMapComplex P)
  have Ealt' : (P.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj S) ≅
      (AlgebraicTopology.alternatingFaceMapComplex _).obj S' :=
    eqToIso halt ≪≫ Ealt
  refine ⟨?_⟩
  exact (HomologicalComplex.mapExtendCanonicalIso P
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj S) ComplexShape.embeddingDownNat) ≪≫
    ((ComplexShape.embeddingDownNat.extendFunctor _).mapIso Ealt')

end HodgeAtoms.Stack
