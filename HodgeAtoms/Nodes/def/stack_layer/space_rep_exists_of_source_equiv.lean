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

/-- A space representation of `f₁ : A₁ ⟶ B` over `t` transfers to `f₂ : A₂ ⟶ B` along an
equivalence `eA : A₁ ≃ A₂` over `B`, with an isomorphism of representing spaces over `h_T`. -/
@[blueprint "space_rep_exists_of_source_equiv"]
theorem SpaceRep.exists_of_sourceEquiv {A₁ A₂ B : StackInGroupoids.{u}}
    {f₁ : StackInGroupoids.Hom A₁ B} {f₂ : StackInGroupoids.Hom A₂ B}
    (eA : StackInGroupoids.Hom A₁ A₂) (eA' : StackInGroupoids.Hom A₂ A₁)
    (ηAA' : Pseudofunctor.StrongTrans.Modification
      (eA.vcomp eA') (Pseudofunctor.StrongTrans.id _))
    (ηA'A : Pseudofunctor.StrongTrans.Modification
      (eA'.vcomp eA) (Pseudofunctor.StrongTrans.id _))
    (ηComm : Pseudofunctor.StrongTrans.Modification (eA.vcomp f₂) f₁)
    {T : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) B}
    (R₁ : SpaceRep f₁ t) :
    ∃ (R₂ : SpaceRep f₂ t) (e : R₂.space ≅ R₁.space), R₂.toBase = e.hom ≫ R₁.toBase := by
  let grpdIso {G : Type (u + 1)} [Category.{u} G] (hG : IsGroupoid G) {x y : G} (f : x ⟶ y) :
      x ≅ y :=
    @asIso _ _ _ _ f (hG.all_isIso f)
  let isoAA' (b : Scheme.{u}ᵒᵖ) (x : A₁.toSchPseudofunctor.obj ⟨b⟩) :
      (eA'.app ⟨b⟩).toFunctor.obj ((eA.app ⟨b⟩).toFunctor.obj x) ≅ x :=
    grpdIso ((A₁).isGroupoid _) ((ηAA'.app ⟨b⟩).toNatTrans.app x)
  let isoA'A (b : Scheme.{u}ᵒᵖ) (y : A₂.toSchPseudofunctor.obj ⟨b⟩) :
      (eA.app ⟨b⟩).toFunctor.obj ((eA'.app ⟨b⟩).toFunctor.obj y) ≅ y :=
    grpdIso ((A₂).isGroupoid _) ((ηA'A.app ⟨b⟩).toNatTrans.app y)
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
  let isoA'Afun (b : Scheme.{u}ᵒᵖ) :
      (eA'.app ⟨b⟩).toFunctor ⋙ (eA.app ⟨b⟩).toFunctor ≅ 𝟭 _ :=
    NatIso.ofComponents (fun y => isoA'A b y) (by
      intro x y m
      exact (ηA'A.app ⟨b⟩).toNatTrans.naturality m)
  let isoBackFun (b : Scheme.{u}ᵒᵖ) :
      (f₂.app ⟨b⟩).toFunctor ≅
        (eA'.app ⟨b⟩).toFunctor ⋙ (f₁.app ⟨b⟩).toFunctor :=
    (Functor.leftUnitor (f₂.app ⟨b⟩).toFunctor).symm ≪≫
      (Functor.isoWhiskerRight (isoA'Afun b) (f₂.app ⟨b⟩).toFunctor).symm ≪≫
      Functor.associator (eA'.app ⟨b⟩).toFunctor (eA.app ⟨b⟩).toFunctor
        (f₂.app ⟨b⟩).toFunctor ≪≫
      Functor.isoWhiskerLeft (eA'.app ⟨b⟩).toFunctor (isoCommFun b)
  let ψF (b : Scheme.{u}ᵒᵖ) :
      CatCospanTransform (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
        (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { left := (eA.app ⟨b⟩).toFunctor
      base := 𝟭 _
      right := 𝟭 _
      squareLeft := ⟨Functor.rightUnitor (f₁.app ⟨b⟩).toFunctor ≪≫
        (isoCommFun b).symm⟩
      squareRight := CatCommSq.vId (t.app ⟨b⟩).toFunctor }
  let ψG (b : Scheme.{u}ᵒᵖ) :
      CatCospanTransform (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
        (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { left := (eA'.app ⟨b⟩).toFunctor
      base := 𝟭 _
      right := 𝟭 _
      squareLeft := ⟨Functor.rightUnitor (f₂.app ⟨b⟩).toFunctor ≪≫ isoBackFun b⟩
      squareRight := CatCommSq.vId (t.app ⟨b⟩).toFunctor }
  let F (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
      (((CategoricalPullback.CatCommSqOver.transform _).obj (ψF b)).obj
        ((CategoricalPullback.toCatCommSqOver _ _ _).obj (𝟭 _)))
  let G (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
      (((CategoricalPullback.CatCommSqOver.transform _).obj (ψG b)).obj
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
  have hG_obj_fst (b : Scheme.{u}ᵒᵖ) (c : CategoricalPullback
      (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      ((G b).obj c).fst = (eA'.app ⟨b⟩).toFunctor.obj c.fst := by rfl
  have hG_obj_snd (b : Scheme.{u}ᵒᵖ) (c : CategoricalPullback
      (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      ((G b).obj c).snd = c.snd := by rfl
  have hG_obj_iso (b : Scheme.{u}ᵒᵖ) (c : CategoricalPullback
      (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      ((G b).obj c).iso.hom = (isoBackFun b).inv.app c.fst ≫ c.iso.hom := by
    dsimp only [G, CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
      CategoricalPullback.CatCommSqOver.transform, CategoricalPullback.toCatCommSqOver]
    simp [ψG, isoBackFun, CatCommSq.iso]
    rfl
  have hFG_eqv : ∀ b : Scheme.{u}ᵒᵖ, (F b).IsEquivalence := by
    intro b
    have heA_eqv : (eA.app ⟨b⟩).toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk' (eA'.app ⟨b⟩).toFunctor
        (NatIso.ofComponents (fun x => (isoAA' b x).symm) (fun {x y} k => by
          have hnat := (ηAA'.app ⟨b⟩).toNatTrans.naturality k
          dsimp only [Iso.symm_hom]
          rw [← cancel_mono (isoAA' b y).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc]
          erw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          rfl))
        (NatIso.ofComponents (fun y => isoA'A b y) (fun {x y} k =>
          (ηA'A.app ⟨b⟩).toNatTrans.naturality k))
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
          refine ⟨(G b).obj d, ⟨CategoricalPullback.mkIso (isoA'A b d.fst) (Iso.refl d.snd) ?_⟩⟩
          have hback :
              (isoComm b ((eA'.app ⟨b⟩).toFunctor.obj d.fst)).hom ≫
                  (isoBackFun b).inv.app d.fst =
                (f₂.app ⟨b⟩).toFunctor.map (isoA'A b d.fst).hom := by
            dsimp [isoBackFun, isoA'Afun, isoCommFun]
            simp only [Category.comp_id]
            change (isoComm b ((eA'.app ⟨b⟩).toFunctor.obj d.fst)).hom ≫
                (isoComm b ((eA'.app ⟨b⟩).toFunctor.obj d.fst)).inv ≫
                  (f₂.app ⟨b⟩).toFunctor.map (isoA'A b d.fst).hom =
                (f₂.app ⟨b⟩).toFunctor.map (isoA'A b d.fst).hom
            simp
          rw [hF_obj_iso b ((G b).obj d), hG_obj_iso b d]
          dsimp only [G, CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
            CategoricalPullback.CatCommSqOver.transform, CategoricalPullback.toCatCommSqOver,
            Iso.refl_hom, ψG]
          change (f₂.app ⟨b⟩).toFunctor.map (isoA'A b d.fst).hom ≫ d.iso.hom =
            ((isoComm b ((eA'.app ⟨b⟩).toFunctor.obj d.fst)).hom ≫
                (isoBackFun b).inv.app d.fst ≫ d.iso.hom) ≫
              (t.app ⟨b⟩).toFunctor.map (𝟙 d.snd)
          repeat rw [← Category.assoc]
          rw [hback]
          simp⟩ }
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
