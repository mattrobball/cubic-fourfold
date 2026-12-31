module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.scalar_extension_oplax_iso_from_presheaf.sheaf_composite_transfer_monoidal_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.scalar_extension_oplax_iso_from_presheaf.sheaf_composite_transfer_presheaf_comparison

public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct

universe w

namespace CategoryTheory.Sheaf

/-- Transfer of the oplax tensor iso between the two composite left adjoints on a small site D.
`F₂` is presheaf pullback along `α'` followed by sheafification over `S`; `F₁` is sheafification
over `R'` followed by sheaf pullback along `α`. Both carry the composite oplax monoidal structure
from the strong monoidal sheafification and the adjunction-mate oplax structures on pullback, and
the oplax tensor comparisons are evaluated at the underlying presheaves `M.val` and `N.val`. -/
@[blueprint "sheaf_composite_transfer"]
theorem sheafCompositeTransfer
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R' S : Sheaf K CommRingCat.{w})
    (α : ringCatSheaf R' ⟶
      ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
    [(SheafOfModules.pushforward.{w} α).IsRightAdjoint]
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
          (PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) (R := S.obj) (S := R'.obj)
            α'.hom) M.val N.val))) :
    let F₁ : PresheafOfModules (ringCatSheaf R').obj ⥤ SheafOfModules (ringCatSheaf S) :=
      PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj) ⋙
        SheafOfModules.pullback α
    letI : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R').obj)).OplaxMonoidal := inferInstance
    letI : (SheafOfModules.pullback α).OplaxMonoidal := inferInstance
    IsIso (Functor.OplaxMonoidal.δ F₁ M.val N.val) := by
  let aR := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R').obj)
  let aS := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
  let η := Functor.sheafPushforwardContinuousId RingCat.{w} K
  let β : ringCatSheaf R' ⟶ ringCatSheaf S :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map α'
  have hα_factor : α = β ≫ η.inv.app (ringCatSheaf S) := by
    apply (cancel_mono (η.hom.app (ringCatSheaf S))).mp
    simpa [Category.assoc] using hα.symm
  have hpresheaf : α.hom = Functor.whiskerRight α'.hom (forget₂ CommRingCat RingCat.{w}) := by
    rw [hα_factor]
    ext U
    rfl
  let f := α.hom
  let g := Functor.whiskerRight α'.hom (forget₂ CommRingCat RingCat.{w})
  have hfg : f = g := hpresheaf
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
  letI : aR.OplaxMonoidal := inferInstance
  letI : aS.OplaxMonoidal := inferInstance
  letI : (SheafOfModules.pullback α).OplaxMonoidal := inferInstance
  let F₁ := aR ⋙ SheafOfModules.pullback α
  let F₂ := PresheafOfModules.pullback.{w} (F := 𝟭 D) f ⋙ aS
  let e := SheafOfModules.sheafificationCompPullback (φ := α)
  have hF₂α : IsIso (aS.map
      (Functor.OplaxMonoidal.δ
        (PresheafOfModules.pullback.{w} (F := 𝟭 D) f) M.val N.val)) :=
    sheafCompositeTransferPresheafComparison R' S α M N α' hα hF2
  have hF₂δ : IsIso (Functor.OplaxMonoidal.δ F₂ M.val N.val) := by
    rw [Functor.OplaxMonoidal.comp_δ]
    letI : IsIso (aS.map
        (Functor.OplaxMonoidal.δ
          (PresheafOfModules.pullback.{w} (F := 𝟭 D) f) M.val N.val)) := hF₂α
    infer_instance
  have hcompat :
      e.hom.app (M.val ⊗ N.val) ≫ Functor.OplaxMonoidal.δ F₂ M.val N.val =
        Functor.OplaxMonoidal.δ F₁ M.val N.val ≫
          (e.hom.app M.val ⊗ₘ e.hom.app N.val) :=
    sheafCompositeTransferMonoidalComparison R' S α M N α' hα
  letI : IsIso (e.hom.app (M.val ⊗ N.val)) := inferInstance
  letI : IsIso (e.hom.app M.val ⊗ₘ e.hom.app N.val) := inferInstance
  let ePair := e.hom.app M.val ⊗ₘ e.hom.app N.val
  have hδformula : Functor.OplaxMonoidal.δ F₁ M.val N.val =
      e.hom.app (M.val ⊗ N.val) ≫
        Functor.OplaxMonoidal.δ F₂ M.val N.val ≫
          inv ePair := by
    calc
      _ = Functor.OplaxMonoidal.δ F₁ M.val N.val ≫ 𝟙 _ := by simp
      _ = Functor.OplaxMonoidal.δ F₁ M.val N.val ≫ (ePair ≫ inv ePair) := by
        rw [IsIso.hom_inv_id]
      _ = (Functor.OplaxMonoidal.δ F₁ M.val N.val ≫ ePair) ≫ inv ePair := by
        simp [Category.assoc]
      _ = (e.hom.app (M.val ⊗ N.val) ≫
          Functor.OplaxMonoidal.δ F₂ M.val N.val) ≫
            inv ePair := by rw [← hcompat]
      _ = _ := by simp [Category.assoc]
  have hδiso : IsIso (Functor.OplaxMonoidal.δ F₁ M.val N.val) := by
    rw [hδformula]
    infer_instance
  simpa only [F₁] using hδiso

end CategoryTheory.Sheaf
