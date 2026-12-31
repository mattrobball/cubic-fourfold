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
open scoped TensorProduct MonoidalCategory

universe w

namespace CategoryTheory.Sheaf

/-- From composite iso to sheaf pullback iso. -/
@[blueprint "sheaf_pullback_from_composite"]
theorem sheafPullbackFromComposite
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R' S : Sheaf K CommRingCat.{w})
    (α : ringCatSheaf R' ⟶
      ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
    [(SheafOfModules.pushforward.{w} α).IsRightAdjoint]
    (M N : SheafOfModules.{w} (ringCatSheaf R'))
    (hF1 :
      let F₁ : PresheafOfModules (ringCatSheaf R').obj ⥤ SheafOfModules (ringCatSheaf S) :=
        PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj) ⋙
          SheafOfModules.pullback α
      letI : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).OplaxMonoidal := inferInstance
      letI : (SheafOfModules.pullback α).OplaxMonoidal := inferInstance
      IsIso (Functor.OplaxMonoidal.δ F₁ M.val N.val)) :
    IsIso (((SheafOfModules.pullbackPushforwardAdjunction.{w} α).leftAdjointOplaxMonoidal).δ M N) := by
  -- The pullback oplax structure is the adjunction one.
  have hδ : Functor.OplaxMonoidal.δ (SheafOfModules.pullback α) M N =
      ((SheafOfModules.pullbackPushforwardAdjunction.{w} α).leftAdjointOplaxMonoidal).δ M N := by
    with_unfolding_all rfl
  rw [← hδ]
  -- Expand the oplax tensor comparison of the composite `sheafification ⋙ pullback`.
  have hcomp : Functor.OplaxMonoidal.δ
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj) ⋙ SheafOfModules.pullback α)
        M.val N.val =
      (SheafOfModules.pullback α).map
        (Functor.OplaxMonoidal.δ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj))
          M.val N.val) ≫
        Functor.OplaxMonoidal.δ (SheafOfModules.pullback α) _ _ := by
    rfl
  -- Sheafification is monoidal, so its tensor comparison is an isomorphism.
  haveI : IsIso (Functor.OplaxMonoidal.δ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj))
      M.val N.val) := inferInstance
  haveI : IsIso ((SheafOfModules.pullback α).map
      (Functor.OplaxMonoidal.δ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj))
        M.val N.val)) := inferInstance
  -- Hence the pullback comparison at the sheafified presheaves is an isomorphism.
  have h' : IsIso (Functor.OplaxMonoidal.δ (SheafOfModules.pullback α)
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).obj M.val)
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).obj N.val)) := by
    simp only at hF1
    rw [hcomp] at hF1
    exact IsIso.of_isIso_comp_left
      ((SheafOfModules.pullback α).map
        (Functor.OplaxMonoidal.δ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj))
          M.val N.val))
      (Functor.OplaxMonoidal.δ (SheafOfModules.pullback α)
        ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).obj M.val)
        ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).obj N.val))
  -- Transport along the sheafification counit isomorphisms to `M` and `N`.
  haveI := h'
  haveI : IsIso ((SheafOfModules.pullback α).map
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R') M).hom) := inferInstance
  haveI : IsIso ((SheafOfModules.pullback α).map
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R') N).hom) := inferInstance
  have hnat := Functor.OplaxMonoidal.δ_natural (SheafOfModules.pullback α)
    (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R') M).hom
    (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R') N).hom
  haveI h4 : IsIso ((SheafOfModules.pullback α).map
      ((MonoidalCategory.tensorHom
        (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R') M).hom
        (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R') N).hom)) ≫
      Functor.OplaxMonoidal.δ (SheafOfModules.pullback α) M N) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((SheafOfModules.pullback α).map ((MonoidalCategory.tensorHom
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R') M).hom
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R') N).hom))) _

end CategoryTheory.Sheaf
