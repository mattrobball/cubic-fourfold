module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct

universe w

namespace CategoryTheory.Sheaf

/-- Let `D` be a small category with Grothendieck topology `K` satisfying the three sheafification
hypotheses below. Let `R'` and `S` be sheaves of commutative rings, let `α' : R' ⟶ S`, and let
`α` map the underlying ring sheaf of `R'` to the identity pushforward of the underlying ring sheaf
of `S`. Assume the sheaf-composite image of `α'` equals `α` followed by the identity-pushforward
comparison. For sheaves of `R'`-modules `M` and `N`, if the image under sheafification over the
underlying ring sheaf of `S` of the adjunction-mate oplax tensor comparison for presheaf pullback
along `α'` is an isomorphism, then the same sheafified comparison for presheaf pullback along `α`
is an isomorphism. These mates are induced by the lax monoidal structure on pushforward
`TauCeti.PresheafOfModules.pushforwardLaxMonoidal`. -/
@[blueprint "sheaf_composite_transfer_presheaf_comparison"]
theorem sheafCompositeTransferPresheafComparison
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R' S : Sheaf K CommRingCat.{w})
    (α : ringCatSheaf R' ⟶
      ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
    (M N : SheafOfModules.{w} (ringCatSheaf R'))
    (α' : R' ⟶ S)
    (hα : (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map α' =
      α ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).hom.app (ringCatSheaf S))
    (hF2 :
      let aS := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
      let adj := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction
        (F := 𝟭 D) (R := S.obj) (S := R'.obj) α'.hom
      letI := adj.leftAdjointOplaxMonoidal
      IsIso (aS.map
        (Functor.OplaxMonoidal.δ
          (PresheafOfModulesOfCommRing.pullback (F := 𝟭 D)
            (R := S.obj) (S := R'.obj) α'.hom) M.val N.val))) :
    let aS := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
    let f := α.hom
    let g := Functor.whiskerRight α'.hom (forget₂ CommRingCat RingCat.{w})
    let η := Functor.sheafPushforwardContinuousId RingCat.{w} K
    let β : ringCatSheaf R' ⟶ ringCatSheaf S :=
      (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map α'
    let hα_factor : α = β ≫ η.inv.app (ringCatSheaf S) := by
      apply (cancel_mono (η.hom.app (ringCatSheaf S))).mp
      simpa [Category.assoc] using hα.symm
    let hpresheaf : α.hom = Functor.whiskerRight α'.hom
        (forget₂ CommRingCat RingCat.{w}) := by
      rw [hα_factor]
      ext U
      rfl
    let hfg : f = g := hpresheaf
    letI : MonoidalCategory (PresheafOfModules.{w}
        ((sheafToPresheaf K RingCat.{w}).obj (ringCatSheaf S))) :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf S
    letI : MonoidalCategory (PresheafOfModules.{w}
        ((sheafToPresheaf K RingCat.{w}).obj (ringCatSheaf R'))) :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf R'
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) f)
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f).LaxMonoidal := by
      rw [hfg]
      exact TauCeti.PresheafOfModules.pushforwardLaxMonoidal (F := 𝟭 D) α'.hom
    let adjα := PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 D) f
    letI := adjα.leftAdjointOplaxMonoidal
    IsIso (aS.map
      (Functor.OplaxMonoidal.δ
        (PresheafOfModules.pullback.{w} (F := 𝟭 D) f) M.val N.val)) := by
  dsimp only
  have hgen :
      ∀ (f : (ringCatSheaf R').obj ⟶ (Functor.id D).op ⋙ (ringCatSheaf S).obj)
        (hfg : f = Functor.whiskerRight α'.hom (forget₂ CommRingCat RingCat.{w})),
        let aS := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
        letI : MonoidalCategory (PresheafOfModules.{w}
            ((sheafToPresheaf K RingCat.{w}).obj (ringCatSheaf S))) :=
          TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf S
        letI : MonoidalCategory (PresheafOfModules.{w}
            ((sheafToPresheaf K RingCat.{w}).obj (ringCatSheaf R'))) :=
          TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf R'
        letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f).IsRightAdjoint :=
          Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
            (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) f)
        letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f).LaxMonoidal := by
          rw [hfg]
          exact TauCeti.PresheafOfModules.pushforwardLaxMonoidal (F := 𝟭 D) α'.hom
        let adjα := PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 D) f
        letI := adjα.leftAdjointOplaxMonoidal
        IsIso (aS.map
          (Functor.OplaxMonoidal.δ
            (PresheafOfModules.pullback.{w} (F := 𝟭 D) f) M.val N.val)) := by
    rintro _ rfl
    exact hF2
  exact hgen α.hom (by
    have hα_factor :
        α = (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map α' ≫
          (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S) := by
      apply (cancel_mono ((Functor.sheafPushforwardContinuousId RingCat.{w} K).hom.app
        (ringCatSheaf S))).mp
      simpa [Category.assoc] using hα.symm
    rw [hα_factor]
    ext U
    rfl)

end CategoryTheory.Sheaf
