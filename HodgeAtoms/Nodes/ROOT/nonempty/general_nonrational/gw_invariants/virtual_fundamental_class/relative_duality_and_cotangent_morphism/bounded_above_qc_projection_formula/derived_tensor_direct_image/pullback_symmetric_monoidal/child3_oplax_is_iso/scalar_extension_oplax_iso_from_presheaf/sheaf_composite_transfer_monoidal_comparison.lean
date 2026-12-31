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

/-- The canonical comparison commuting sheafification past pullback is oplax monoidal. -/
@[blueprint "sheaf_composite_transfer_monoidal_comparison"]
theorem sheafCompositeTransferMonoidalComparison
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
      α ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).hom.app (ringCatSheaf S)) :
    letI : MonoidalCategory (PresheafOfModules.{w}
        ((sheafToPresheaf K RingCat.{w}).obj (ringCatSheaf S))) :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf S
    letI : MonoidalCategory (PresheafOfModules.{w}
        ((sheafToPresheaf K RingCat.{w}).obj (ringCatSheaf R'))) :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf R'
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
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) f)
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f).LaxMonoidal := by
      rw [hfg]
      exact TauCeti.PresheafOfModules.pushforwardLaxMonoidal (F := 𝟭 D) α'.hom
    let adjα := PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 D) f
    letI := adjα.leftAdjointOplaxMonoidal
    let aR := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R').obj)
    let aS := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
    letI : aR.OplaxMonoidal := inferInstance
    letI : aS.OplaxMonoidal := inferInstance
    letI : (SheafOfModules.pullback α).OplaxMonoidal := inferInstance
    let F₁ := aR ⋙ SheafOfModules.pullback α
    let F₂ := PresheafOfModules.pullback.{w} (F := 𝟭 D) f ⋙ aS
    let e := SheafOfModules.sheafificationCompPullback (φ := α)
    e.hom.app (M.val ⊗ N.val) ≫
        Functor.OplaxMonoidal.δ F₂ M.val N.val =
      Functor.OplaxMonoidal.δ F₁ M.val N.val ≫
        (e.hom.app M.val ⊗ₘ e.hom.app N.val) := by
  intro f g η β hα_factor hpresheaf hfg adjα aR aS F₁ F₂ e
  let _ : MonoidalCategory (PresheafOfModules.{w}
      ((sheafToPresheaf K RingCat.{w}).obj (ringCatSheaf S))) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf S
  let _ : MonoidalCategory (PresheafOfModules.{w}
      ((sheafToPresheaf K RingCat.{w}).obj (ringCatSheaf R'))) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf R'
  let _ : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) f)
  let _ : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f).LaxMonoidal := by
    rw [hfg]
    exact TauCeti.PresheafOfModules.pushforwardLaxMonoidal (F := 𝟭 D) α'.hom
  let _ : (PresheafOfModules.pullback.{w} (F := 𝟭 D) f).OplaxMonoidal :=
    adjα.leftAdjointOplaxMonoidal
  let adj₁ := (TauCeti.SheafOfModules.sheafificationForgetAdjunction R').comp
    (SheafOfModules.pullbackPushforwardAdjunction α)
  let adj₂ := adjα.comp (TauCeti.SheafOfModules.sheafificationForgetAdjunction S)
  let G₁ := SheafOfModules.pushforward α ⋙ SheafOfModules.forget (ringCatSheaf R')
  let G₂ := SheafOfModules.forget (ringCatSheaf S) ⋙
    PresheafOfModules.pushforward.{w} (F := 𝟭 D) f
  have hε_eq : Functor.LaxMonoidal.ε (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f) =
      Functor.LaxMonoidal.ε (TauCeti.SheafOfModules.presheafPushforward α) := by
    ext U : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    have h1 : (Functor.LaxMonoidal.ε (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f)).app U r =
        α'.hom.app U r := by
      have hgen : ∀ (f' : (ringCatSheaf R').obj ⟶ (Functor.id D).op ⋙ (ringCatSheaf S).obj)
          (h' : f' = g),
          letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f').LaxMonoidal := by
            rw [h']
            exact TauCeti.PresheafOfModules.pushforwardLaxMonoidal (F := 𝟭 D) α'.hom
          (Functor.LaxMonoidal.ε (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f')).app U r =
            α'.hom.app U r := by
        rintro _ rfl
        exact TauCeti.PresheafOfModules.pushforward_ε_app_apply (𝟭 D) α'.hom U r
      exact hgen f hfg
    have h2 : (Functor.LaxMonoidal.ε (TauCeti.SheafOfModules.presheafPushforward α)).app U r =
        α.hom.app U r :=
      SheafOfModules.presheafPushforward_ε_app_apply α U r
    have h3 : α.hom.app U r = α'.hom.app U r := congrFun (congrArg (fun t => (t.app U).hom) hfg) r
    exact h1.trans (h3.symm.trans h2.symm)
  have hμ_eq (A B : PresheafOfModules.{w} (ringCatSheaf S).obj) :
      Functor.LaxMonoidal.μ (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f) A B =
      Functor.LaxMonoidal.μ (TauCeti.SheafOfModules.presheafPushforward α) A B := by
    ext U : 1
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    let m' : A.obj U := m
    let n' : B.obj U := n
    have h1 : (Functor.LaxMonoidal.μ (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f) A B).app U
        (m' ⊗ₜ[R'.obj.obj U] n') = m' ⊗ₜ[S.obj.obj U] n' := by
      have hgen : ∀ (f' : (ringCatSheaf R').obj ⟶ (Functor.id D).op ⋙ (ringCatSheaf S).obj)
          (h' : f' = g),
          letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f').LaxMonoidal := by
            rw [h']
            exact TauCeti.PresheafOfModules.pushforwardLaxMonoidal (F := 𝟭 D) α'.hom
          (Functor.LaxMonoidal.μ (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f') A B).app U
            (m' ⊗ₜ[R'.obj.obj U] n') = m' ⊗ₜ[S.obj.obj U] n' := by
        rintro _ rfl
        exact TauCeti.PresheafOfModules.pushforward_μ_app_tmul (𝟭 D) α'.hom A B U m' n'
      exact hgen f hfg
    have h2 : (Functor.LaxMonoidal.μ (TauCeti.SheafOfModules.presheafPushforward α) A B).app U
        (m' ⊗ₜ[R'.obj.obj U] n') = m' ⊗ₜ[S.obj.obj U] n' :=
      SheafOfModules.presheafPushforward_μ_app_tmul α A B U m' n'
    exact h1.trans h2.symm
  let τ : G₂ ⟶ G₁ := 𝟙 _
  have hτ : NatTrans.IsMonoidal τ := by
    refine ⟨?_, ?_⟩
    · simp only [τ, NatTrans.id_app, G₁, G₂, Functor.LaxMonoidal.comp_ε,
        SheafOfModules.pushforward_ε, TauCeti.SheafOfModules.forget_ε]
      rw [hε_eq]
      have h1 : Functor.LaxMonoidal.ε (TauCeti.SheafOfModules.presheafPushforward α) =
          (SheafOfModules.unitToPushforwardObjUnit α).val := by
        ext U : 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        exact SheafOfModules.presheafPushforward_ε_app_apply α U
      rw [h1]
      erw [Functor.map_id, Category.comp_id]
    · intro X Y
      simp only [τ, NatTrans.id_app, G₁, G₂, Functor.LaxMonoidal.comp_μ]
      rw [hμ_eq]
      erw [Category.comp_id, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
        Category.id_comp]
      exact (SheafOfModules.forget_μ_comp_map_pushforward_μ α X Y).symm
  have hshR : TauCeti.SheafOfModules.sheafificationForgetAdjunction R' =
      PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R').obj) := by
    apply Adjunction.ext
    ext P : 2
    exact TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app R' P
  have hshS : TauCeti.SheafOfModules.sheafificationForgetAdjunction S =
      PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj) := by
    apply Adjunction.ext
    ext P : 2
    exact TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app S P
  have hconj : conjugateEquiv adj₂ adj₁ e.hom = τ := by
    have hgen : ∀ {C₁ C₂ : Type (w + 1)} [Category.{w} C₁] [Category.{w} C₂]
        {L₁ L₂ : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (a₁ : L₁ ⊣ R) (a₂ : L₂ ⊣ R),
        conjugateEquiv a₂ a₁ (a₁.leftAdjointUniq a₂).hom = 𝟙 R := by
      intro _ _ _ _ _ _ _ a₁ a₂
      ext X
      simp only [conjugateEquiv_apply_app, NatTrans.id_app]
      rw [← Functor.map_comp, Adjunction.leftAdjointUniq_hom_app_counit,
        a₁.right_triangle_components]
    dsimp only [e, SheafOfModules.sheafificationCompPullback, adj₁, adj₂, adjα, τ]
    rw [hshR, hshS]
    exact hgen _ _
  have _ : adjα.IsMonoidal := inferInstance
  let _ : aR.OplaxMonoidal :=
    inferInstanceAs (PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R').obj)).OplaxMonoidal
  let _ : aS.OplaxMonoidal :=
    inferInstanceAs (PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)).OplaxMonoidal
  let _ : F₁.OplaxMonoidal := Functor.OplaxMonoidal.comp aR (SheafOfModules.pullback α)
  let _ : F₂.OplaxMonoidal :=
    Functor.OplaxMonoidal.comp (PresheafOfModules.pullback.{w} (F := 𝟭 D) f) aS
  let _ : G₁.LaxMonoidal :=
    Functor.LaxMonoidal.comp (SheafOfModules.pushforward α)
      (SheafOfModules.forget (ringCatSheaf R'))
  let _ : G₂.LaxMonoidal :=
    Functor.LaxMonoidal.comp (SheafOfModules.forget (ringCatSheaf S))
      (PresheafOfModules.pushforward.{w} (F := 𝟭 D) f)
  have _ : adj₁.IsMonoidal := inferInstance
  have _ : adj₂.IsMonoidal := inferInstance
  exact @Adjunction.app_tensor_comp_δ_of_conjugateEquiv _ _ _ _ _ _ F₂ F₁ G₂ G₁
    adj₂ adj₁ _ _ _ _ _ _ e.hom τ hτ hconj M.val N.val

end CategoryTheory.Sheaf
