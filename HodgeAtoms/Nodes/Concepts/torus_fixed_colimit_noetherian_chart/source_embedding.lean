module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transfer a representation along a fully faithful map that is essentially
surjective over the given test, without requiring an equivalence elsewhere. -/
theorem SpaceRep.exists_of_sourceEmbedding {A₁ A₂ B : StackInGroupoids.{u}}
    {f₁ : StackInGroupoids.Hom A₁ B} {f₂ : StackInGroupoids.Hom A₂ B}
    (eA : StackInGroupoids.Hom A₁ A₂)
    (hFF : ∀ b : Scheme.{u}ᵒᵖ, (eA.app ⟨b⟩).toFunctor.Full ∧
      (eA.app ⟨b⟩).toFunctor.Faithful)
    (ηComm : Pseudofunctor.StrongTrans.Modification (eA.vcomp f₂) f₁)
    {T : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) B}
    (hLift : ∀ (b : Scheme.{u}ᵒᵖ)
      (d : CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      (eA.app ⟨b⟩).toFunctor.essImage d.fst)
    (R₁ : SpaceRep f₁ t) :
    ∃ (R₂ : SpaceRep f₂ t) (e : R₂.space ≅ R₁.space), R₂.toBase = e.hom ≫ R₁.toBase := by
  let grpdIso {G : Type (u + 1)} [Category.{u} G] (hG : IsGroupoid G) {x y : G} (f : x ⟶ y) :
      x ≅ y :=
    @asIso _ _ _ _ f (hG.all_isIso f)
  let isoComm (b : Scheme.{u}ᵒᵖ) (x : A₁.toSchPseudofunctor.obj ⟨b⟩) :
      (f₂.app ⟨b⟩).toFunctor.obj ((eA.app ⟨b⟩).toFunctor.obj x) ≅
        (f₁.app ⟨b⟩).toFunctor.obj x :=
    grpdIso ((B).isGroupoid _) ((ηComm.app ⟨b⟩).toNatTrans.app x)
  let isoCommFun (b : Scheme.{u}ᵒᵖ) :
      (eA.app ⟨b⟩).toFunctor ⋙ (f₂.app ⟨b⟩).toFunctor ≅
        (f₁.app ⟨b⟩).toFunctor :=
    NatIso.ofComponents (fun x => isoComm b x) (by
      intro x y m
      exact (ηComm.app ⟨b⟩).toNatTrans.naturality m)
  let ψF (b : Scheme.{u}ᵒᵖ) :
      CatCospanTransform (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
        (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { left := (eA.app ⟨b⟩).toFunctor
      base := 𝟭 _
      right := 𝟭 _
      squareLeft := ⟨Functor.rightUnitor (f₁.app ⟨b⟩).toFunctor ≪≫
        (isoCommFun b).symm⟩
      squareRight := CatCommSq.vId (t.app ⟨b⟩).toFunctor }
  let F (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
      (((CategoricalPullback.CatCommSqOver.transform _).obj (ψF b)).obj
        ((CategoricalPullback.toCatCommSqOver _ _ _).obj (𝟭 _)))
  have hF_obj_fst (b : Scheme.{u}ᵒᵖ) (c : CategoricalPullback
      (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      ((F b).obj c).fst = (eA.app ⟨b⟩).toFunctor.obj c.fst := by rfl
  have hF_obj_snd (b : Scheme.{u}ᵒᵖ) (c : CategoricalPullback
      (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      ((F b).obj c).snd = c.snd := by rfl
  have hF_obj_iso (b : Scheme.{u}ᵒᵖ) (c : CategoricalPullback
      (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      ((F b).obj c).iso.hom = (isoComm b c.fst).hom ≫ c.iso.hom := by
    dsimp only [F, CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
      CategoricalPullback.CatCommSqOver.transform, CategoricalPullback.toCatCommSqOver]
    simp [ψF, isoCommFun, CatCommSq.iso]
    change (isoComm b c.fst).hom ≫ c.iso.hom = _
    rfl
  have hF_map_fst (b : Scheme.{u}ᵒᵖ) {c d : CategoricalPullback
      (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (m : c ⟶ d) :
      ((F b).map m).fst = (eA.app ⟨b⟩).toFunctor.map m.fst := by
    rfl
  have hF_map_snd (b : Scheme.{u}ᵒᵖ) {c d : CategoricalPullback
      (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (m : c ⟶ d) :
      ((F b).map m).snd = m.snd := by
    rfl
  have hFG_eqv : ∀ b : Scheme.{u}ᵒᵖ, (F b).IsEquivalence := by
    intro b
    have := (hFF b).1
    have := (hFF b).2
    refine
      { faithful := ⟨fun {c d} m₁ m₂ hm => by
          apply CategoricalPullback.hom_ext
          · exact (eA.app ⟨b⟩).toFunctor.map_injective (congrArg CategoricalPullback.Hom.fst hm)
          · have hs := congrArg CategoricalPullback.Hom.snd hm
            dsimp only [F, CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
              CategoricalPullback.CatCommSqOver.transform, CategoricalPullback.toCatCommSqOver]
              at hs ⊢
            exact hs⟩
        full := ⟨fun {c d} m => by
          let k : c.fst ⟶ d.fst := (eA.app ⟨b⟩).toFunctor.preimage m.fst
          have hk : (eA.app ⟨b⟩).toFunctor.map k = m.fst := (eA.app ⟨b⟩).toFunctor.map_preimage m.fst
          have hw : (f₁.app ⟨b⟩).toFunctor.map k ≫ d.iso.hom =
              c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd := by
            have hm_w := m.w
            rw [hF_obj_iso b d, hF_obj_iso b c] at hm_w
            rw [← hk] at hm_w
            have hnat := (ηComm.app ⟨b⟩).toNatTrans.naturality k
            erw [← Category.assoc, hnat, Category.assoc, Category.assoc] at hm_w
            exact (cancel_epi (isoComm b c.fst).hom).1 hm_w
          refine ⟨⟨k, m.snd, hw⟩, ?_⟩
          apply CategoricalPullback.hom_ext
          · dsimp only [F, CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
              CategoricalPullback.CatCommSqOver.transform, CategoricalPullback.toCatCommSqOver]
            exact hk
          · dsimp only [F, CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
              CategoricalPullback.CatCommSqOver.transform, CategoricalPullback.toCatCommSqOver]
            rfl⟩
        essSurj := ⟨fun d => by
          obtain ⟨x, ⟨e⟩⟩ := hLift b d
          let c : CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
            ⟨x, d.snd, (isoComm b x).symm ≪≫ (f₂.app ⟨b⟩).toFunctor.mapIso e ≪≫ d.iso⟩
          refine ⟨c, ⟨CategoricalPullback.mkIso e (Iso.refl d.snd) ?_⟩⟩
          rw [hF_obj_iso b c]
          change (f₂.app ⟨b⟩).toFunctor.map e.hom ≫ d.iso.hom =
            ((isoComm b x).hom ≫ (isoComm b x).inv ≫
              (f₂.app ⟨b⟩).toFunctor.map e.hom ≫ d.iso.hom) ≫
              (t.app ⟨b⟩).toFunctor.map (𝟙 d.snd)
          rw [Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.comp_id]⟩ }
  let E (b : Scheme.{u}ᵒᵖ) := R₁.equiv b ⋙ F b
  have hE_eqv : ∀ b : Scheme.{u}ᵒᵖ, (E b).IsEquivalence := fun b =>
    haveI := R₁.isEquivalence b
    haveI := hFG_eqv b
    inferInstance
  have hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).map u.toLoc).toFunctor ⋙ E b' ≅
        E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₂ t u := by
    intro b b' u
    have h2fp : ∀ {X₁ Y₁ Z₁ : SchPseudofunctor.{u}} (f : X₁.StrongTrans Y₁) (g : Z₁.StrongTrans Y₁)
        (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
          (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (Y₁.map u.toLoc).toFunctor.map c.iso.hom ≫
            (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
      intro X₁ Y₁ Z₁ f g c
      exact twoFibreProduct_map_obj_iso_hom f g u c
    have hNatF : TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ t u ⋙ F b' ≅ F b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₂ t u := by
      refine CategoricalPullback.mkNatIso
        (Functor.isoWhiskerLeft
          (CategoricalPullback.π₁ (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
          (Cat.Hom.toNatIso (eA.naturality u.toLoc)))
        (Iso.refl _) ?_
      ext c
      simp only [Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
        Functor.associator_hom_app, Functor.associator_inv_app,
        Functor.whiskerLeft_app, CategoricalPullback.catCommSq_iso_hom_app,
        Category.id_comp]
      dsimp only [Functor.comp_obj]
      erw [h2fp]
      rw [hF_obj_iso b c]
      rw [hF_obj_iso b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ t u).obj c)]
      erw [h2fp]
      erw [CategoryTheory.Functor.map_comp]
      have hmod := congrArg (fun α => α.toNatTrans.app c.fst) (ηComm.naturality u.toLoc)
      have hmod' : (f₂.app ⟨b'⟩).toFunctor.map
              ((eA.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (f₂.naturality u.toLoc).hom.toNatTrans.app
              ((eA.app ⟨b⟩).toFunctor.obj c.fst) ≫
            (B.toSchPseudofunctor.map u.toLoc).toFunctor.map (isoComm b c.fst).hom =
          (isoComm b' ((A₁.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst)).hom ≫
            (f₁.naturality u.toLoc).hom.toNatTrans.app c.fst := by
        have hcp := Pseudofunctor.StrongTrans.comp_naturality_hom_app eA f₂ u.toLoc c.fst
        have h1 : (((eA.vcomp f₂).naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (B.toSchPseudofunctor.map u.toLoc).toFunctor.map (isoComm b c.fst).hom =
            (isoComm b' ((A₁.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst)).hom ≫
            (f₁.naturality u.toLoc).hom.toNatTrans.app c.fst := hmod.symm
        erw [hcp, Category.assoc] at h1
        exact h1
      have hcoh :
          (f₂.app ⟨b'⟩).toFunctor.map
                ((eA.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (f₂.naturality u.toLoc).hom.toNatTrans.app
                ((eA.app ⟨b⟩).toFunctor.obj c.fst) ≫
                (B.toSchPseudofunctor.map u.toLoc).toFunctor.map (isoComm b c.fst).hom ≫
                  (B.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                    (t.naturality u.toLoc).inv.toNatTrans.app c.snd =
            (isoComm b' ((A₁.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst)).hom ≫
              (f₁.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
                (B.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                  (t.naturality u.toLoc).inv.toNatTrans.app c.snd := by
        repeat rw [← Category.assoc]
        have hmodLeft := hmod'
        repeat rw [← Category.assoc] at hmodLeft
        rw [hmodLeft]
      set_option backward.isDefEq.respectTransparency false in
      set_option backward.defeqAttrib.useBackward true in
        convert hcoh using 1 <;> simp [hF_obj_fst, hF_obj_snd]
      set_option backward.isDefEq.respectTransparency false in
      set_option backward.defeqAttrib.useBackward true in
        congr 1
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (R₁.naturality u) (F b') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (R₁.equiv b) hNatF ≪≫
      (Functor.associator _ _ _).symm
  exact ⟨
    { space := R₁.space
      isAlgebraicSpace := R₁.isAlgebraicSpace
      equiv := E
      isEquivalence := hE_eqv
      naturality := hNat },
    Iso.refl _, by
      ext b x
      rfl⟩

end HodgeAtoms.Stack
