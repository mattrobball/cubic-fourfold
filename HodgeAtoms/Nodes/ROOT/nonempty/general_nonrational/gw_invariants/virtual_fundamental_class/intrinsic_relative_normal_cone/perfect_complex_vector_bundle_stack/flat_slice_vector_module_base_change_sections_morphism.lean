module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

/-- The base change between the chosen realizations is a natural transformation of sheaves
of modules whose induced maps on sections, transported through the two chosen realization
identifications, agree with the canonical composition isomorphism for pullback of scheme
modules. -/
@[blueprint "flat_slice_vector_module_base_change_sections_morphism"]
theorem flatSlice_vectorModuleBaseChangeSectionsMorphism
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{w} F.CoGrothendieck} (g : U' ⟶ U) :
    let T := site.structureSheafAsSmall.{v, u, w}
    let W := ringCatSheaf T
    let Q := (AsSmall.down : AsSmall.{w, v, max 1 u} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let V' := (Q.obj U').left
    let f := (Q.map g).left
    let p := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let p' := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U')
    let r := flatSlice_vectorModuleRealizationBundle F site U
    let r' := flatSlice_vectorModuleRealizationBundle F site U'
    let G := FiniteLocallyFreeSheaf.toQuasicoherent V ⋙ r.functor
    let G' := FiniteLocallyFreeSheaf.toQuasicoherent V' ⋙ r'.functor
    let e := r.comparison
    let e' := r'.comparison
    ∃ μ : FiniteLocallyFreeSheaf.pullback f ⋙ G' ⟶ G ⋙ SheafOfModules.overMap W g,
      ∀ (E : FiniteLocallyFreeSheaf V) (B : Over U')
        (x : ((G'.obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).val.obj (op B))),
        let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
        let x' := ((μ.app E).val.app (op B)) x
        let B₁ := p'.obj B
        let B₂ := p.obj ((Over.map g).obj B)
        let s₁ := ((e'.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V').obj E')).app
          (op B) x).down
        let s₂ := ((e.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)).app
          (op ((Over.map g).obj B)) x').down
        (Scheme.Modules.pullbackObjUnitIso B₂.hom).inv ≫
          Scheme.Modules.bigSectionsEquiv E.obj B₂ s₂ =
        ((Scheme.Modules.pullbackObjUnitIso B₁.hom).inv ≫
          Scheme.Modules.bigSectionsEquiv E'.obj B₁ s₁) ≫
            eqToHom (congrArg (Scheme.Modules.pullback B₁.hom).obj
              (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) ≫
            (Scheme.Modules.pullbackComp B₁.hom f).hom.app E.obj := by
  intro T W Q V V' f p p' r r' G G' e e'
  let β : Scheme.bigPresheafFunctor V ⋙
      PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom ≅
      Scheme.Modules.pullback f ⋙ Scheme.bigPresheafFunctor V' :=
    NatIso.ofComponents (fun M => Scheme.Modules.bigPresheafPullbackIso f M)
      (fun φ => Scheme.Modules.bigPresheafPullbackIso_hom_naturality f φ)
  let ν₁ := Functor.whiskerLeft
    (FiniteLocallyFreeSheaf.pullback f ⋙ FiniteLocallyFreeSheaf.toQuasicoherent V') e'.hom
  let ν₂ := Functor.whiskerRight (FiniteLocallyFreeSheaf.pullbackToQuasicoherentIso f).hom
    ((SheafOfModules.isQuasicoherent V'.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor V' ⋙
      PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V').obj ⋙
      (Functor.whiskeringLeft _ _ _).obj p'.op ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0})
  let ν₂' := Functor.whiskerLeft (FiniteLocallyFreeSheaf.toQuasicoherent V)
    (Functor.whiskerRight (QuasicoherentSheaf.pullbackCompιIso f).hom
      (Scheme.bigPresheafFunctor V' ⋙
      PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V').obj ⋙
      (Functor.whiskeringLeft _ _ _).obj p'.op ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}))
  let ν₃ := Functor.whiskerLeft
    (FiniteLocallyFreeSheaf.toQuasicoherent V ⋙ (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι)
    (Functor.whiskerRight β.inv
      (PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V').obj ⋙
        (Functor.whiskeringLeft _ _ _).obj p'.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}))
  let ν₄ := Functor.whiskerLeft (FiniteLocallyFreeSheaf.toQuasicoherent V)
    (Functor.whiskerRight e.inv
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{max 1 v u w}).obj (Over.map g).op))
  let νa := ν₁ ≫ ν₂ ≫ ν₂' ≫ ν₃
  let ν₃' := Functor.whiskerLeft (FiniteLocallyFreeSheaf.toQuasicoherent V ⋙
      (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor V)
    (Functor.whiskerRight
      (PresheafOfModules.pushforwardCompToPresheaf (Scheme.bigRingCatSheafPullback f).hom).hom
      ((Functor.whiskeringLeft _ _ _).obj p'.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}))
  let ι₃ : (Functor.whiskeringLeft _ _ AddCommGrpCat.{0}).obj (Over.map f).op ⋙
        (Functor.whiskeringLeft _ _ _).obj p'.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0} ≅
      (Functor.whiskeringLeft _ _ _).obj p.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0} ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{max 1 v u w}).obj (Over.map g).op :=
    NatIso.ofComponents (fun P => NatIso.ofComponents (fun B => Iso.refl _) (fun _ => rfl))
      (fun _ => rfl)
  let ν₃'' := Functor.whiskerLeft (FiniteLocallyFreeSheaf.toQuasicoherent V ⋙
      (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor V ⋙
      PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj) ι₃.hom
  let νb := νa ≫ ν₃' ≫ ν₃'' ≫ ν₄
  have hK0 : ∀ (E : FiniteLocallyFreeSheaf V) (B : Over U')
      (x : ((G'.obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).val.obj (op B))),
      (νb.app E).app (op B) x =
        (e.inv.app ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)).app
          (op ((Over.map g).obj B))
          (ULift.up
            ((Scheme.Modules.bigPresheafPullbackIso f E.obj).inv.app (op (p'.obj B))
              (((Scheme.bigPresheafFunctor V').map
                  ((QuasicoherentSheaf.pullbackCompιIso f).hom.app
                    ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E))).app (op (p'.obj B))
                (((Scheme.bigPresheafFunctor V').map
                    ((SheafOfModules.isQuasicoherent V'.ringCatSheaf).ι.map
                      ((FiniteLocallyFreeSheaf.pullbackToQuasicoherentIso f).hom.app E))).app
                    (op (p'.obj B))
                  ((e'.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V').obj
                    ((FiniteLocallyFreeSheaf.pullback f).obj E))).app (op B) x).down)))) :=
    fun _ _ _ => rfl
  have hΦ : ∀ (E : FiniteLocallyFreeSheaf V) (B : Over U')
      (s : Γ((Scheme.Modules.pullback (p'.obj B).hom).obj
        ((FiniteLocallyFreeSheaf.pullback f).obj E).obj, ⊤)),
      (Scheme.Modules.bigPresheafPullbackIso f E.obj).inv.app (op (p'.obj B))
          (((Scheme.bigPresheafFunctor V').map
              ((QuasicoherentSheaf.pullbackCompιIso f).hom.app
                ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E))).app (op (p'.obj B))
            (((Scheme.bigPresheafFunctor V').map
                ((SheafOfModules.isQuasicoherent V'.ringCatSheaf).ι.map
                  ((FiniteLocallyFreeSheaf.pullbackToQuasicoherentIso f).hom.app E))).app
                (op (p'.obj B)) s)) =
        ((Scheme.Modules.pullbackComp (p'.obj B).hom f).hom.app E.obj).app ⊤
          ((eqToHom (congrArg (Scheme.Modules.pullback (p'.obj B).hom).obj
            (FiniteLocallyFreeSheaf.pullback_obj_obj f E))).app ⊤ s) := by
    intro E B s
    have hm : (Scheme.Modules.pullback (p'.obj B).hom).map
          ((SheafOfModules.isQuasicoherent V'.ringCatSheaf).ι.map
            ((FiniteLocallyFreeSheaf.pullbackToQuasicoherentIso f).hom.app E)) ≫
        (Scheme.Modules.pullback (p'.obj B).hom).map
          ((QuasicoherentSheaf.pullbackCompιIso f).hom.app
            ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)) =
        eqToHom (congrArg (Scheme.Modules.pullback (p'.obj B).hom).obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) := by
      have ha := FiniteLocallyFreeSheaf.pullbackToQuasicoherentIso_hom_app_hom f E
      have hb := QuasicoherentSheaf.pullbackCompιIso_hom_app f
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)
      refine ((Scheme.Modules.pullback (p'.obj B).hom).map_comp _ _).symm.trans ?_
      refine Eq.trans ?_ (eqToHom_map (Scheme.Modules.pullback (p'.obj B).hom)
        (FiniteLocallyFreeSheaf.pullback_obj_obj f E))
      refine congrArg (Scheme.Modules.pullback (p'.obj B).hom).map ?_
      refine (congrArg₂ (· ≫ ·) ha hb).trans ?_
      exact eqToHom_trans _ _
    refine (Scheme.Modules.bigPresheafPullbackIso_inv_app_apply f E.obj (p'.obj B) _).trans ?_
    refine congrArg (fun t => ((Scheme.Modules.pullbackComp (p'.obj B).hom f).hom.app E.obj).app ⊤ t)
      ?_
    refine Eq.trans (congrArg (fun t => ((Scheme.bigPresheafFunctor V').map
        ((QuasicoherentSheaf.pullbackCompιIso f).hom.app
          ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E))).app (op (p'.obj B)) t)
      (Scheme.bigPresheafFunctor_map_app_apply _ (p'.obj B) s)) ?_
    refine (Scheme.bigPresheafFunctor_map_app_apply _ (p'.obj B) _).trans ?_
    exact congrArg (fun φ => φ.app ⊤ s) hm
  have hinj : ∀ (M : QuasicoherentSheaf V) (X : (Over U)ᵒᵖ)
      (y₁ y₂ : ((r.functor ⋙ SheafOfModules.toSheaf _ ⋙
        sheafToPresheaf _ AddCommGrpCat.{max 1 v u w}).obj M).obj X),
      (e.hom.app M).app X y₁ = (e.hom.app M).app X y₂ → y₁ = y₂ := by
    intro M X y₁ y₂ h
    have h₁ := ConcreteCategory.congr_hom (Iso.hom_inv_id_app_app e M X) y₁
    have h₂ := ConcreteCategory.congr_hom (Iso.hom_inv_id_app_app e M X) y₂
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h₁ h₂
    rw [← h₁, ← h₂, h]
  have hK : ∀ (E : FiniteLocallyFreeSheaf V) (B : Over U')
      (x : ((G'.obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).val.obj (op B))),
      ((e.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)).app
          (op ((Over.map g).obj B))) ((νb.app E).app (op B) x) =
        ULift.up (((Scheme.Modules.pullbackComp (p'.obj B).hom f).hom.app E.obj).app ⊤
          ((eqToHom (congrArg (Scheme.Modules.pullback (p'.obj B).hom).obj
              (FiniteLocallyFreeSheaf.pullback_obj_obj f E))).app ⊤
            (((e'.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V').obj
              ((FiniteLocallyFreeSheaf.pullback f).obj E))).app (op B) x).down))) := by
    intro E B x
    rw [hK0]
    have h := ConcreteCategory.congr_hom
      (Iso.inv_hom_id_app_app e ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)
        (op ((Over.map g).obj B)))
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
    exact (h _).trans (congrArg ULift.up (hΦ E B _))
  have hscalar : ∀ (B : Over U') (a : (ringCatSheaf (T.over U')).obj.obj (op B)),
      ((r'.ringIso.hom.app (op B) a).down) =
        ((r.ringIso.hom.app (op ((Over.map g).obj B)) a).down) := by
    intro B a
    rw [r'.ringIso_hom_app, r.ringIso_hom_app]
    rfl
  have hL : ∀ {Y : Scheme.{0}} (M : Y.Modules) (T' : Over Y)
      (s : Γ((Scheme.Modules.pullback T'.hom).obj M, ⊤)),
      AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _
        ((Scheme.Modules.pullbackObjUnitIso T'.hom).inv ≫
          Scheme.Modules.bigSectionsEquiv M T' s) = s := by
    intro Y M T' s
    exact (Scheme.Modules.unitHomEquivTop_apply _ _).trans
      ((Scheme.Modules.bigSectionsEquiv_symm_apply M T' _).symm.trans
        (Equiv.symm_apply_apply _ s))
  refine ⟨{ app E := ⟨PresheafOfModules.homMk (νb.app E) (fun X a m => ?_)⟩
            naturality := ?_ }, ?_⟩
  · obtain ⟨B⟩ := X
    refine hinj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E) (op ((Over.map g).obj B))
      _ _ ?_
    refine (hK E B (a • m)).trans (Eq.trans ?_ (r.comparison_smul
      ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E) (op ((Over.map g).obj B)) a
      ((νb.app E).app (op B) m)).symm)
    rw [hK E B m]
    erw [r'.comparison_smul]
    dsimp only
    rw [hscalar B a]
    congr 1
    erw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
    rfl
  · intro E₁ E₂ ψ
    apply SheafOfModules.hom_ext
    apply (PresheafOfModules.toPresheaf _).map_injective
    exact νb.naturality ψ
  · intro E B x E' x' B₁ B₂ s₁ s₂
    let ψ := eqToHom (congrArg (Scheme.Modules.pullback B₁.hom).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) ≫
      (Scheme.Modules.pullbackComp B₁.hom f).hom.app E.obj
    apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).injective
    refine (hL E.obj B₂ s₂).trans ?_
    refine Eq.trans ?_ (Scheme.Modules.unitHomEquivTop_comp _ _ ψ).symm
    refine Eq.trans ?_ (congrArg (fun t => ψ.app ⊤ t) (hL E'.obj B₁ s₁)).symm
    exact congrArg ULift.down (hK E B x)

end HodgeAtoms.Stack
