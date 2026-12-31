module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

/-!
# The projection of the chosen representation of a base change of a morphism of `X_et` is étale

New-layer restatement (over all schemes of a universe `u`, no base) of the old `projection_etale`
(stated there for pseudofunctors on schemes over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers).
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry MorphismProperty
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a pseudofunctor `X` on all schemes, a morphism `f : U ⟶ V` of `X_et`, a scheme `T` and a
morphism `t : h_T ⟶ h_V`, the projection to `h_T` of the chosen algebraic space representing the
2-fibre product of `h_φ : h_U ⟶ h_V` with `t` is étale on some étale presentation. -/
@[blueprint "def.stack_layer.users.relative_duality.projection_etale"]
theorem projection_etale {X : SchPseudofunctor.{u}} (U V : AlgebraicSpaceEtaleObject X)
    (f : U ⟶ V) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace V.V).toSchPseudofunctor) :
    HoldsViaSome @Etale (etaleSiteHomRepresentation U V f T t).toBase := by
  classical
  let R := etaleSiteHomRepresentation U V f T t
  let m : (ofAlgSpace U.V).toSchPseudofunctor.StrongTrans (ofAlgSpace V.V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ f).hom
  have twoFP_iso : ∀ {F₁ F₂ G : SchPseudofunctor.{u}} (f₁ : F₁.StrongTrans G)
      (f₂ : F₂.StrongTrans G) {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : CategoricalPullback (f₁.app ⟨b⟩).toFunctor (f₂.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ f₂ u).obj c).iso.hom =
        (f₁.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (f₂.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F₁ F₂ G f₁ f₂ b b' u c
    rfl
  have vcomp_nat_hom : ∀ {F₁ F₂ F₃ : SchPseudofunctor.{u}}
      (η : F₁.StrongTrans F₂) (θ : F₂.StrongTrans F₃) {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (x : F₁.obj ⟨b⟩),
      ((η.vcomp θ).naturality u.toLoc).hom.toNatTrans.app x =
        (θ.app ⟨b'⟩).toFunctor.map ((η.naturality u.toLoc).hom.toNatTrans.app x) ≫
          (θ.naturality u.toLoc).hom.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) := by
    intro F₁ F₂ F₃ η θ b b' u x
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  have vcomp_nat_inv : ∀ {F₁ F₂ F₃ : SchPseudofunctor.{u}}
      (η : F₁.StrongTrans F₂) (θ : F₂.StrongTrans F₃) {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (x : F₁.obj ⟨b⟩),
      ((η.vcomp θ).naturality u.toLoc).inv.toNatTrans.app x =
        (θ.naturality u.toLoc).inv.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) ≫
          (θ.app ⟨b'⟩).toFunctor.map ((η.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro F₁ F₂ F₃ η θ b b' u x
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    erw [Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  have nat_hom_inv : ∀ {F₁ F₂ : SchPseudofunctor.{u}} (η : F₁.StrongTrans F₂)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : F₁.obj ⟨b⟩),
      (η.naturality u.toLoc).hom.toNatTrans.app x ≫
        (η.naturality u.toLoc).inv.toNatTrans.app x = 𝟙 _ := by
    intro F₁ F₂ η b b' u x
    exact congrArg (fun k => k.toNatTrans.app x) (η.naturality u.toLoc).hom_inv_id
  have nat_inv_hom : ∀ {F₁ F₂ : SchPseudofunctor.{u}} (η : F₁.StrongTrans F₂)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : F₁.obj ⟨b⟩),
      (η.naturality u.toLoc).inv.toNatTrans.app x ≫
        (η.naturality u.toLoc).hom.toNatTrans.app x = 𝟙 _ := by
    intro F₁ F₂ η b b' u x
    exact congrArg (fun k => k.toNatTrans.app x) (η.naturality u.toLoc).inv_hom_id
  -- Step 1: Represent the base change of `U.v` along `t ≫ V.v` with an étale presentation `a_S : h_S ⟶ R_U`.
  let tV : (schemeStack T).toSchPseudofunctor.StrongTrans X := t.vcomp V.v
  obtain ⟨R_U, π_U, hg_S⟩ := U.isEtale.2.2 T tV
  let S : Scheme.{u} := π_U.U
  let a_S : yoneda.obj S ⟶ R_U.space := π_U.a
  have ha_S : EtaleAtlas a_S := π_U.isEtaleAtlas
  let g_S : S ⟶ T := yoneda.preimage (a_S ≫ R_U.toBase)
  have : Etale g_S := hg_S
  have hgs_eq : yoneda.map g_S = a_S ≫ R_U.toBase := yoneda.map_preimage _
  -- Step 2: Construct the canonical morphism `δ : R.space ⟶ R_U.space` over `h_T`.
  let e_f (b : Scheme.{u}ᵒᵖ) := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso ⟨b⟩)
  have he_f_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (x : (ofAlgSpace U.V).toSchPseudofunctor.obj ⟨b⟩),
      (U.v.naturality u.toLoc).hom.toNatTrans.app x ≫
          (X.map u.toLoc).toFunctor.map ((e_f b).hom.app x) =
        (e_f b').hom.app (((ofAlgSpace U.V).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≫
          (V.v.app ⟨b'⟩).toFunctor.map ((m.naturality u.toLoc).hom.toNatTrans.app x) ≫
          (V.v.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj x) := by
    intro b b' u x
    have hα : ∀ (b₀ : Scheme.{u}ᵒᵖ) (y : (ofAlgSpace U.V).toSchPseudofunctor.obj ⟨b₀⟩),
        (e_f b₀).hom.app y = (f.iso.hom.as.app ⟨b₀⟩).toNatTrans.app y := fun b₀ y =>
      congrArg (fun k => k.toNatTrans.app y) (Pseudofunctor.StrongTrans.isoApp_hom f.iso ⟨b₀⟩)
    have h := congrArg (fun k => k.toNatTrans.app x) (f.iso.hom.as.naturality u.toLoc).symm
    change (U.v.naturality u.toLoc).hom.toNatTrans.app x ≫
        (X.map u.toLoc).toFunctor.map ((f.iso.hom.as.app ⟨b⟩).toNatTrans.app x) =
      (f.iso.hom.as.app ⟨b'⟩).toNatTrans.app
          (((ofAlgSpace U.V).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≫
        ((m.vcomp V.v).naturality u.toLoc).hom.toNatTrans.app x at h
    rw [← hα b x, ← hα b' _, vcomp_nat_hom] at h
    exact h
  let Φ (b : Scheme.{u}ᵒᵖ) (c : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      CategoricalPullback (U.v.app ⟨b⟩).toFunctor (tV.app ⟨b⟩).toFunctor :=
    ⟨c.fst, c.snd, (e_f b).app c.fst ≪≫ (V.v.app ⟨b⟩).toFunctor.mapIso c.iso⟩
  let Φ_map (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (k : c₁ ⟶ c₂) :
      Φ b c₁ ⟶ Φ b c₂ :=
    { fst := k.fst
      snd := k.snd
      w := by
        change (U.v.app ⟨b⟩).toFunctor.map k.fst ≫
            ((e_f b).hom.app c₂.fst ≫ (V.v.app ⟨b⟩).toFunctor.map c₂.iso.hom) =
          ((e_f b).hom.app c₁.fst ≫ (V.v.app ⟨b⟩).toFunctor.map c₁.iso.hom) ≫
            (tV.app ⟨b⟩).toFunctor.map k.snd
        refine Eq.trans (Category.assoc _ _ _).symm ?_
        refine Eq.trans (congrArg (· ≫ _) ((e_f b).hom.naturality k.fst)) ?_
        refine Eq.trans (Category.assoc _ _ _) ?_
        refine Eq.trans (congrArg ((e_f b).hom.app c₁.fst ≫ ·)
          (((V.v.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
            ((congrArg ((V.v.app ⟨b⟩).toFunctor.map) k.w).trans
              ((V.v.app ⟨b⟩).toFunctor.map_comp _ _)))) ?_
        exact (Category.assoc _ _ _).symm }
  let Φ_iso (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (k : c₁ ≅ c₂) :
      Φ b c₁ ≅ Φ b c₂ :=
    CategoricalPullback.mkIso
      (CategoricalPullback.π₁ _ _ |>.mapIso k)
      (CategoricalPullback.π₂ _ _ |>.mapIso k)
      (Φ_map b k.hom).w
  have hΦ_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Φ b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} m t u).obj c) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U.v tV u).obj (Φ b c) := by
    intro b b' u c
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    change (U.v.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U.v tV u).obj (Φ b c)).iso.hom =
      ((e_f b').hom.app (((ofAlgSpace U.V).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst) ≫
        (V.v.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} m t u).obj c).iso.hom) ≫
      (tV.app ⟨b'⟩).toFunctor.map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.comp_id]
    rw [twoFP_iso U.v tV u (Φ b c), twoFP_iso m t u c]
    change (U.v.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
        (X.map u.toLoc).toFunctor.map ((e_f b).hom.app c.fst ≫ (V.v.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
        (tV.naturality u.toLoc).inv.toNatTrans.app c.snd = _
    have hVnat := ((V.v.naturality u.toLoc).hom.toNatTrans.naturality c.iso.hom).symm
    change (V.v.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj c.fst) ≫
        (X.map u.toLoc).toFunctor.map ((V.v.app ⟨b⟩).toFunctor.map c.iso.hom) =
      (V.v.app ⟨b'⟩).toFunctor.map
          (((ofAlgSpace V.V).toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
        (V.v.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) at hVnat
    have hmid : (V.v.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj c.fst) ≫
        (X.map u.toLoc).toFunctor.map ((V.v.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
        (tV.naturality u.toLoc).inv.toNatTrans.app c.snd =
      (V.v.app ⟨b'⟩).toFunctor.map
        (((ofAlgSpace V.V).toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
          (t.naturality u.toLoc).inv.toNatTrans.app c.snd) := by
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (_ ≫ ·) (vcomp_nat_inv t V.v u c.snd)) ?_
      refine Eq.trans (congrArg (· ≫ _) hVnat) ?_
      refine Eq.trans (Category.assoc _ _ _) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) (nat_hom_inv V.v u _))) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (Category.id_comp _)) ?_
      exact ((V.v.app ⟨b'⟩).toFunctor.map_comp _ _).symm
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) ((X.map u.toLoc).toFunctor.map_comp _ _))) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ _) (he_f_nat u c.fst)) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hmid)) ?_
    exact congrArg (_ ≫ ·) (((V.v.app ⟨b'⟩).toFunctor.map_comp _ _).symm)
  let δ_app (b : Scheme.{u}ᵒᵖ) (r : R.space.obj b) : R_U.space.obj b :=
    letI := R_U.isEquivalence b
    pt R_U.space (T := b.unop)
      ((R_U.equiv b).asEquivalence.inverse.obj
        (Φ b ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r⟩⟩))))
  let hδ_iso (b : Scheme.{u}ᵒᵖ) (r : R.space.obj b) :
      (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨δ_app b r⟩⟩) ≅
        Φ b ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r⟩⟩)) :=
    letI := R_U.isEquivalence b
    (R_U.equiv b).asEquivalence.counitIso.app _
  let δ : R.space ⟶ R_U.space :=
    { app := fun b => TypeCat.ofHom (δ_app b)
      naturality := fun {b b'} u => by
        ext r
        have := R_U.isEquivalence b'
        let x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r⟩⟩)
        let y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_U.space).obj ⟨b⟩ :=
          (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨δ_app b r⟩⟩)
        let e : (R_U.equiv b').obj (show ULift.{u + 1} (Discrete (R_U.space.obj b')) from
              ⟨⟨δ_app b' (R.space.map u r)⟩⟩) ≅
            (R_U.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_U.space).map u.toLoc).toFunctor.obj y) :=
          hδ_iso b' (R.space.map u r) ≪≫
          Φ_iso b' ((R.naturality u).app x) ≪≫
          hΦ_nat u ((R.equiv b).obj x) ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U.v tV u).mapIso (hδ_iso b r).symm ≪≫
          ((R_U.naturality u).symm.app y)
        exact hom_eq R_U.space ((R_U.equiv b').preimage e.hom) }
  have hδ_base : δ ≫ R_U.toBase = R.toBase := by
    ext b r
    exact hom_eq (yoneda.obj T) (hδ_iso b r).hom.snd
  have hδ_inj : ∀ (b : Scheme.{u}ᵒᵖ) (r₁ r₂ : R.space.obj b),
      δ.app b r₁ = δ.app b r₂ → r₁ = r₂ := by
    intro b r₁ r₂ h
    have := R.isEquivalence b
    have heq : (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨δ_app b r₁⟩⟩) =
        (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨δ_app b r₂⟩⟩) :=
      congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R_U.space.obj b)))) h
    let eΦ : Φ b ((R.equiv b).obj ⟨⟨r₁⟩⟩) ≅ Φ b ((R.equiv b).obj ⟨⟨r₂⟩⟩) :=
      (hδ_iso b r₁).symm ≪≫ (R_U.equiv b).mapIso (eqToIso heq) ≪≫ hδ_iso b r₂
    let k : (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r₁⟩⟩) ⟶
        (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r₂⟩⟩) :=
      { fst := eΦ.hom.fst
        snd := eΦ.hom.snd
        w := Discrete.hom_eq }
    exact hom_eq R.space ((R.equiv b).preimage k)
  -- Step 3: Pull back `V.v` along `s₂ ≫ V.v : h_S ⟶ X`, getting `R_V` and an étale presentation `a_Q : h_Q ⟶ R_V`.
  let s_map : (schemeStack S).toSchPseudofunctor.StrongTrans (schemeStack T).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map g_S)
  let s₂_st : (schemeStack S).toSchPseudofunctor.StrongTrans (ofAlgSpace V.V).toSchPseudofunctor :=
    s_map.vcomp t
  let s₂V : (schemeStack S).toSchPseudofunctor.StrongTrans X := s₂_st.vcomp V.v
  obtain ⟨R_V, π_V, hq_S⟩ := V.isEtale.2.2 S s₂V
  let Q : Scheme.{u} := π_V.U
  let a_Q : yoneda.obj Q ⟶ R_V.space := π_V.a
  have ha_Q : EtaleAtlas a_Q := π_V.isEtaleAtlas
  let q_S : Q ⟶ S := yoneda.preimage (a_Q ≫ R_V.toBase)
  have : Etale q_S := hq_S
  have hqs_eq : yoneda.map q_S = a_Q ≫ R_V.toBase := yoneda.map_preimage _
  -- Step 4 & 5: Construct two sections `σ₁, σ₂ : h_S ⟶ R_V.space` of `R_V.toBase` such that
  -- `pullback δ a_S` is also the pullback of `σ₁` and `σ₂`.
  let P₁ : SchemePresheaf.{u} := pullback δ a_S
  let fst₁ : P₁ ⟶ R.space := pullback.fst δ a_S
  let snd₁ : P₁ ⟶ yoneda.obj S := pullback.snd δ a_S
  let isoEq : ∀ (F : SchemePresheaf.{u}) (b : Scheme.{u}ᵒᵖ)
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}, pt F (T := b.unop) M = pt F N → (M ≅ N) :=
    fun F _ _ _ h => ⟨homOfEq F h, homOfEq F h.symm, Discrete.hom_eq, Discrete.hom_eq⟩
  let iso_snd (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj S).obj b) :
      ((R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨a_S.app b w⟩⟩)).snd ≅
        (s_map.app ⟨b⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from ⟨⟨w⟩⟩) :=
    isoEq (yoneda.obj T) b (by
      change R_U.toBase.app b (a_S.app b w) = (yoneda.map g_S).app b w
      rw [hgs_eq]
      rfl)
  let obj₁ (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj S).obj b) :
      CategoricalPullback (V.v.app ⟨b⟩).toFunctor (s₂V.app ⟨b⟩).toFunctor :=
    let c := (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨a_S.app b w⟩⟩)
    ⟨(m.app ⟨b⟩).toFunctor.obj c.fst,
      (show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from ⟨⟨w⟩⟩),
      ((e_f b).app c.fst).symm ≪≫ c.iso ≪≫ (tV.app ⟨b⟩).toFunctor.mapIso (iso_snd b w)⟩
  let obj₂ (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj S).obj b) :
      CategoricalPullback (V.v.app ⟨b⟩).toFunctor (s₂V.app ⟨b⟩).toFunctor :=
    let mkW : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩ :=
      (show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from ⟨⟨w⟩⟩)
    ⟨(s₂_st.app ⟨b⟩).toFunctor.obj mkW, mkW, Iso.refl _⟩
  let σ₁_app (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj S).obj b) : R_V.space.obj b :=
    letI := R_V.isEquivalence b
    pt R_V.space (T := b.unop) ((R_V.equiv b).asEquivalence.inverse.obj (obj₁ b w))
  let hσ₁_iso (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj S).obj b) :
      (R_V.equiv b).obj (show ULift.{u + 1} (Discrete (R_V.space.obj b)) from ⟨⟨σ₁_app b w⟩⟩) ≅
        obj₁ b w :=
    letI := R_V.isEquivalence b
    (R_V.equiv b).asEquivalence.counitIso.app _
  let σ₂_app (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj S).obj b) : R_V.space.obj b :=
    letI := R_V.isEquivalence b
    pt R_V.space (T := b.unop) ((R_V.equiv b).asEquivalence.inverse.obj (obj₂ b w))
  let hσ₂_iso (b : Scheme.{u}ᵒᵖ) (w : (yoneda.obj S).obj b) :
      (R_V.equiv b).obj (show ULift.{u + 1} (Discrete (R_V.space.obj b)) from ⟨⟨σ₂_app b w⟩⟩) ≅
        obj₂ b w :=
    letI := R_V.isEquivalence b
    (R_V.equiv b).asEquivalence.counitIso.app _
  have hσ₁_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : (yoneda.obj S).obj b),
      obj₁ b' ((yoneda.obj S).map u w) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v s₂V u).obj (obj₁ b w) := by
    intro b b' u w
    let mkW : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩ :=
      (show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from ⟨⟨w⟩⟩)
    let w' : (yoneda.obj S).obj b' := (yoneda.obj S).map u w
    let c := (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨a_S.app b w⟩⟩)
    let c' := (R_U.equiv b').obj (show ULift.{u + 1} (Discrete (R_U.space.obj b')) from ⟨⟨a_S.app b' w'⟩⟩)
    have ha_nat : a_S.app b' w' = R_U.space.map u (a_S.app b w) :=
      NatTrans.naturality_apply a_S u w
    let k : c' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U.v tV u).obj c :=
      (R_U.equiv b').mapIso (eqToIso (congrArg
        (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R_U.space.obj b')))) ha_nat)) ≪≫
        (R_U.naturality u).app (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨a_S.app b w⟩⟩)
    refine CategoricalPullback.mkIso
      ((m.app ⟨b'⟩).toFunctor.mapIso (CategoricalPullback.π₁ _ _ |>.mapIso k) ≪≫
        (Cat.Hom.toNatIso (m.naturality u.toLoc)).app c.fst)
      (Iso.refl _) ?_
    change (V.v.app ⟨b'⟩).toFunctor.map
          ((m.app ⟨b'⟩).toFunctor.map k.hom.fst ≫ (m.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v s₂V u).obj (obj₁ b w)).iso.hom =
      ((e_f b').inv.app c'.fst ≫ c'.iso.hom ≫ (tV.app ⟨b'⟩).toFunctor.map (iso_snd b' w').hom) ≫
        (s₂V.app ⟨b'⟩).toFunctor.map (𝟙 _)
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [twoFP_iso V.v s₂V u (obj₁ b w)]
    change (V.v.app ⟨b'⟩).toFunctor.map
          ((m.app ⟨b'⟩).toFunctor.map k.hom.fst ≫ (m.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
        (V.v.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj c.fst) ≫
        (X.map u.toLoc).toFunctor.map
          ((e_f b).inv.app c.fst ≫ c.iso.hom ≫ (tV.app ⟨b⟩).toFunctor.map (iso_snd b w).hom) ≫
        (s₂V.naturality u.toLoc).inv.toNatTrans.app mkW = _
    have hf_inv : (V.v.app ⟨b'⟩).toFunctor.map ((m.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
        (V.v.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj c.fst) =
      (e_f b').inv.app (((ofAlgSpace U.V).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst) ≫
        (U.v.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
        (X.map u.toLoc).toFunctor.map ((e_f b).hom.app c.fst) := by
      refine Eq.trans (Category.id_comp _).symm ?_
      refine Eq.trans (congrArg (· ≫ _) ((e_f b').inv_hom_id_app _).symm) ?_
      refine Eq.trans (Category.assoc _ _ _) ?_
      exact congrArg ((e_f b').inv.app _ ≫ ·) (he_f_nat u c.fst).symm
    have hinv_cancel : (X.map u.toLoc).toFunctor.map ((e_f b).hom.app c.fst) ≫
        (X.map u.toLoc).toFunctor.map ((e_f b).inv.app c.fst) = 𝟙 _ :=
      ((X.map u.toLoc).toFunctor.map_comp _ _).symm.trans
        ((congrArg ((X.map u.toLoc).toFunctor.map) ((e_f b).hom_inv_id_app c.fst)).trans
          ((X.map u.toLoc).toFunctor.map_id _))
    have he_nat : (V.v.app ⟨b'⟩).toFunctor.map ((m.app ⟨b'⟩).toFunctor.map k.hom.fst) ≫
        (e_f b').inv.app (((ofAlgSpace U.V).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst) =
      (e_f b').inv.app c'.fst ≫ (U.v.app ⟨b'⟩).toFunctor.map k.hom.fst :=
      (e_f b').inv.naturality k.hom.fst
    have hkw' : (U.v.app ⟨b'⟩).toFunctor.map k.hom.fst ≫
        (U.v.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
        (X.map u.toLoc).toFunctor.map c.iso.hom =
      c'.iso.hom ≫ (tV.app ⟨b'⟩).toFunctor.map k.hom.snd ≫
        (tV.naturality u.toLoc).hom.toNatTrans.app c.snd := by
      have hkw := k.hom.w
      rw [twoFP_iso U.v tV u c] at hkw
      refine Eq.trans (Category.comp_id _).symm ?_
      refine Eq.trans (congrArg (_ ≫ ·) (nat_inv_hom tV u c.snd).symm) ?_
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (· ≫ _) (Category.assoc _ _ _)) ?_
      refine Eq.trans (congrArg (· ≫ _) (congrArg (_ ≫ ·) (Category.assoc _ _ _))) ?_
      refine Eq.trans (congrArg (· ≫ _) hkw) ?_
      exact Category.assoc _ _ _
    have htV_nat := ((tV.naturality u.toLoc).hom.toNatTrans.naturality (iso_snd b w).hom).symm
    change (tV.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
        (X.map u.toLoc).toFunctor.map ((tV.app ⟨b⟩).toFunctor.map (iso_snd b w).hom) =
      (tV.app ⟨b'⟩).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (iso_snd b w).hom) ≫
        (tV.naturality u.toLoc).hom.toNatTrans.app ((s_map.app ⟨b⟩).toFunctor.obj mkW) at htV_nat
    have hcancel : (tV.naturality u.toLoc).hom.toNatTrans.app ((s_map.app ⟨b⟩).toFunctor.obj mkW) ≫
        (s₂V.naturality u.toLoc).inv.toNatTrans.app mkW =
      (tV.app ⟨b'⟩).toFunctor.map ((s_map.naturality u.toLoc).inv.toNatTrans.app mkW) := by
      refine Eq.trans (congrArg (· ≫ _) (vcomp_nat_hom t V.v u _)) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (vcomp_nat_inv s₂_st V.v u mkW)) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (congrArg ((V.v.app ⟨b'⟩).toFunctor.map) (vcomp_nat_inv s_map t u mkW)))) ?_
      refine Eq.trans (Category.assoc _ _ _) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) (nat_hom_inv V.v u _))) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (Category.id_comp _)) ?_
      refine Eq.trans ((V.v.app ⟨b'⟩).toFunctor.map_comp _ _).symm ?_
      refine Eq.trans (congrArg ((V.v.app ⟨b'⟩).toFunctor.map) (Category.assoc _ _ _).symm) ?_
      refine Eq.trans (congrArg ((V.v.app ⟨b'⟩).toFunctor.map)
        (congrArg (· ≫ _) (nat_hom_inv t u _))) ?_
      exact congrArg ((V.v.app ⟨b'⟩).toFunctor.map) (Category.id_comp _)
    have htail : (tV.app ⟨b'⟩).toFunctor.map k.hom.snd ≫
        (tV.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
        (X.map u.toLoc).toFunctor.map ((tV.app ⟨b⟩).toFunctor.map (iso_snd b w).hom) ≫
        (s₂V.naturality u.toLoc).inv.toNatTrans.app mkW =
      (tV.app ⟨b'⟩).toFunctor.map (iso_snd b' w').hom := by
      refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) htV_nat)) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hcancel)) ?_
      refine Eq.trans (congrArg (_ ≫ ·) ((tV.app ⟨b'⟩).toFunctor.map_comp _ _).symm) ?_
      refine Eq.trans ((tV.app ⟨b'⟩).toFunctor.map_comp _ _).symm ?_
      exact congrArg ((tV.app ⟨b'⟩).toFunctor.map) Discrete.hom_eq
    refine Eq.trans (congrArg (· ≫ _) ((V.v.app ⟨b'⟩).toFunctor.map_comp _ _)) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) hf_inv)) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm) ?_
    refine Eq.trans (congrArg (· ≫ _) (congrArg (· ≫ _) he_nat)) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (· ≫ _) ((X.map u.toLoc).toFunctor.map_comp _ _))))) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (Category.assoc _ _ _)))) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (· ≫ _) hinv_cancel))) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (· ≫ _) ((X.map u.toLoc).toFunctor.map_comp _ _)))) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) hkw')) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))) ?_
    exact congrArg (_ ≫ ·) (congrArg (c'.iso.hom ≫ ·) htail)
  have hσ₂_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : (yoneda.obj S).obj b),
      obj₂ b' ((yoneda.obj S).map u w) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v s₂V u).obj (obj₂ b w) := by
    intro b b' u w
    let mkW : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩ :=
      (show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from ⟨⟨w⟩⟩)
    refine CategoricalPullback.mkIso ((Cat.Hom.toNatIso (s₂_st.naturality u.toLoc)).app mkW)
      (Iso.refl _) ?_
    change (V.v.app ⟨b'⟩).toFunctor.map ((s₂_st.naturality u.toLoc).hom.toNatTrans.app mkW) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v s₂V u).obj (obj₂ b w)).iso.hom =
      𝟙 _ ≫ (s₂V.app ⟨b'⟩).toFunctor.map (𝟙 _)
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [twoFP_iso V.v s₂V u (obj₂ b w)]
    change (V.v.app ⟨b'⟩).toFunctor.map ((s₂_st.naturality u.toLoc).hom.toNatTrans.app mkW) ≫
        (V.v.naturality u.toLoc).hom.toNatTrans.app ((s₂_st.app ⟨b⟩).toFunctor.obj mkW) ≫
        (X.map u.toLoc).toFunctor.map (𝟙 _) ≫
        (s₂V.naturality u.toLoc).inv.toNatTrans.app mkW = 𝟙 _
    erw [CategoryTheory.Functor.map_id, Category.id_comp, vcomp_nat_inv s₂_st V.v u mkW]
    erw [reassoc_of% (nat_hom_inv V.v u ((s₂_st.app ⟨b⟩).toFunctor.obj mkW))]
    exact ((V.v.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans
      ((congrArg ((V.v.app ⟨b'⟩).toFunctor.map) (nat_hom_inv s₂_st u mkW)).trans
        ((V.v.app ⟨b'⟩).toFunctor.map_id _))
  let σ₁ : yoneda.obj S ⟶ R_V.space :=
    { app := fun b => TypeCat.ofHom (σ₁_app b)
      naturality := fun {b b'} u => by
        ext w
        have := R_V.isEquivalence b'
        let e : (R_V.equiv b').obj (show ULift.{u + 1} (Discrete (R_V.space.obj b')) from
              ⟨⟨σ₁_app b' ((yoneda.obj S).map u w)⟩⟩) ≅
            (R_V.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_V.space).map u.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (R_V.space.obj b)) from ⟨⟨σ₁_app b w⟩⟩)) :=
          hσ₁_iso b' _ ≪≫
          hσ₁_nat u w ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v s₂V u).mapIso (hσ₁_iso b w).symm ≪≫
          ((R_V.naturality u).symm.app _)
        exact hom_eq R_V.space ((R_V.equiv b').preimage e.hom) }
  let σ₂ : yoneda.obj S ⟶ R_V.space :=
    { app := fun b => TypeCat.ofHom (σ₂_app b)
      naturality := fun {b b'} u => by
        ext w
        have := R_V.isEquivalence b'
        let e : (R_V.equiv b').obj (show ULift.{u + 1} (Discrete (R_V.space.obj b')) from
              ⟨⟨σ₂_app b' ((yoneda.obj S).map u w)⟩⟩) ≅
            (R_V.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_V.space).map u.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (R_V.space.obj b)) from ⟨⟨σ₂_app b w⟩⟩)) :=
          hσ₂_iso b' _ ≪≫
          hσ₂_nat u w ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v s₂V u).mapIso (hσ₂_iso b w).symm ≪≫
          ((R_V.naturality u).symm.app _)
        exact hom_eq R_V.space ((R_V.equiv b').preimage e.hom) }
  have hσ₁_sec : σ₁ ≫ R_V.toBase = 𝟙 (yoneda.obj S) := by
    ext b w
    exact hom_eq (yoneda.obj S) (hσ₁_iso b w).hom.snd
  have hσ₂_sec : σ₂ ≫ R_V.toBase = 𝟙 (yoneda.obj S) := by
    ext b w
    exact hom_eq (yoneda.obj S) (hσ₂_iso b w).hom.snd
  have hfst₁_pb : IsPullback fst₁ snd₁ δ a_S := IsPullback.of_hasPullback δ a_S
  have hP₁_pb : IsPullback snd₁ snd₁ σ₁ σ₂ := by
    refine IsPullback.of_forall_isPullback_app fun b => ?_
    rw [Types.isPullback_iff]
    have hpb := (Types.isPullback_iff _ _ _ _).1 (hfst₁_pb.app b)
    have := R.isEquivalence b
    have := R_U.isEquivalence b
    have := R_V.isEquivalence b
    refine ⟨?_, ?_, ?_⟩
    · ext p
      let r : R.space.obj b := fst₁.app b p
      let w : (yoneda.obj S).obj b := snd₁.app b p
      have hdw : δ.app b r = a_S.app b w := ConcreteCategory.congr_hom hpb.1 p
      let d := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r⟩⟩)
      let c := (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨a_S.app b w⟩⟩)
      let e : Φ b d ≅ c :=
        (hδ_iso b r).symm ≪≫
          (R_U.equiv b).mapIso (eqToIso (congrArg
            (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R_U.space.obj b)))) hdw))
      let k₁₂ : obj₁ b w ⟶ obj₂ b w :=
        { fst := (m.app ⟨b⟩).toFunctor.map e.inv.fst ≫ d.iso.hom ≫
            (t.app ⟨b⟩).toFunctor.map (e.hom.snd ≫ (iso_snd b w).hom)
          snd := 𝟙 _
          w := by
            change (V.v.app ⟨b⟩).toFunctor.map
                  ((m.app ⟨b⟩).toFunctor.map e.inv.fst ≫ d.iso.hom ≫
                    (t.app ⟨b⟩).toFunctor.map (e.hom.snd ≫ (iso_snd b w).hom)) ≫ 𝟙 _ =
              ((e_f b).inv.app c.fst ≫ c.iso.hom ≫ (tV.app ⟨b⟩).toFunctor.map (iso_snd b w).hom) ≫
                (s₂V.app ⟨b⟩).toFunctor.map (𝟙 _)
            erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
            have h1 : (V.v.app ⟨b⟩).toFunctor.map ((m.app ⟨b⟩).toFunctor.map e.inv.fst) ≫
                (e_f b).inv.app d.fst =
              (e_f b).inv.app c.fst ≫ (U.v.app ⟨b⟩).toFunctor.map e.inv.fst :=
              (e_f b).inv.naturality e.inv.fst
            have he_id : (U.v.app ⟨b⟩).toFunctor.map e.inv.fst ≫
                (U.v.app ⟨b⟩).toFunctor.map e.hom.fst = 𝟙 _ := by
              erw [← CategoryTheory.Functor.map_comp]
              have : e.inv.fst ≫ e.hom.fst = 𝟙 _ := Discrete.hom_eq
              erw [this, CategoryTheory.Functor.map_id]
            have h3 : (U.v.app ⟨b⟩).toFunctor.map e.hom.fst ≫ c.iso.hom =
                (e_f b).hom.app d.fst ≫ (V.v.app ⟨b⟩).toFunctor.map d.iso.hom ≫
                  (tV.app ⟨b⟩).toFunctor.map e.hom.snd := by
              have h := e.hom.w
              change (U.v.app ⟨b⟩).toFunctor.map e.hom.fst ≫ c.iso.hom =
                ((e_f b).hom.app d.fst ≫ (V.v.app ⟨b⟩).toFunctor.map d.iso.hom) ≫
                  (tV.app ⟨b⟩).toFunctor.map e.hom.snd at h
              exact h.trans (Category.assoc _ _ _)
            have h1' : (e_f b).inv.app c.fst ≫ (U.v.app ⟨b⟩).toFunctor.map e.inv.fst ≫
                (e_f b).hom.app d.fst =
                (V.v.app ⟨b⟩).toFunctor.map ((m.app ⟨b⟩).toFunctor.map e.inv.fst) := by
              refine Eq.trans (Category.assoc _ _ _).symm ?_
              refine Eq.trans (congrArg (· ≫ _) h1.symm) ?_
              refine Eq.trans (Category.assoc _ _ _) ?_
              refine Eq.trans (congrArg (_ ≫ ·) ((e_f b).inv_hom_id_app d.fst)) ?_
              exact Category.comp_id _
            have h2' : (e_f b).inv.app c.fst ≫ c.iso.hom =
                (V.v.app ⟨b⟩).toFunctor.map ((m.app ⟨b⟩).toFunctor.map e.inv.fst) ≫
                  (V.v.app ⟨b⟩).toFunctor.map d.iso.hom ≫
                  (tV.app ⟨b⟩).toFunctor.map e.hom.snd := by
              refine Eq.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm) ?_
              refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) he_id.symm)) ?_
              refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)) ?_
              refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h3)) ?_
              refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) ?_
              refine Eq.trans (Category.assoc _ _ _).symm ?_
              exact congrArg (· ≫ _) h1'
            refine Eq.trans ((V.v.app ⟨b⟩).toFunctor.map_comp _ _) ?_
            refine Eq.trans (congrArg (_ ≫ ·) ((V.v.app ⟨b⟩).toFunctor.map_comp _ _)) ?_
            refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
              (congrArg ((V.v.app ⟨b⟩).toFunctor.map) ((t.app ⟨b⟩).toFunctor.map_comp _ _)))) ?_
            refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
              ((V.v.app ⟨b⟩).toFunctor.map_comp _ _))) ?_
            refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) ?_
            refine Eq.trans (Category.assoc _ _ _).symm ?_
            refine Eq.trans (congrArg (· ≫ _) h2'.symm) ?_
            exact Category.assoc _ _ _ }
      let k : (R_V.equiv b).obj (show ULift.{u + 1} (Discrete (R_V.space.obj b)) from ⟨⟨σ₁.app b w⟩⟩) ⟶
          (R_V.equiv b).obj (show ULift.{u + 1} (Discrete (R_V.space.obj b)) from ⟨⟨σ₂.app b w⟩⟩) :=
        (hσ₁_iso b w).hom ≫ k₁₂ ≫ (hσ₂_iso b w).inv
      exact hom_eq R_V.space ((R_V.equiv b).preimage k)
    · rintro p₁ p₂ ⟨h₁, _⟩
      apply hpb.2.1 p₁ p₂
      refine ⟨hδ_inj b _ _ ?_, h₁⟩
      have hd₁ : δ.app b (fst₁.app b p₁) = a_S.app b (snd₁.app b p₁) :=
        ConcreteCategory.congr_hom hpb.1 p₁
      have hd₂ : δ.app b (fst₁.app b p₂) = a_S.app b (snd₁.app b p₂) :=
        ConcreteCategory.congr_hom hpb.1 p₂
      rw [hd₁, hd₂, h₁]
    · intro w₁ w₂ hσ
      have hw : w₁ = w₂ := by
        have := congrArg (R_V.toBase.app b) hσ
        have h1 : R_V.toBase.app b (σ₁.app b w₁) = w₁ :=
          congrArg (fun η : yoneda.obj S ⟶ yoneda.obj S => η.app b w₁) hσ₁_sec
        have h2 : R_V.toBase.app b (σ₂.app b w₂) = w₂ :=
          congrArg (fun η : yoneda.obj S ⟶ yoneda.obj S => η.app b w₂) hσ₂_sec
        rw [h1, h2] at this
        exact this
      subst hw
      let c := (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨a_S.app b w₁⟩⟩)
      let j : obj₁ b w₁ ≅ obj₂ b w₁ :=
        (hσ₁_iso b w₁).symm ≪≫
          (R_V.equiv b).mapIso (eqToIso (congrArg
            (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R_V.space.obj b)))) hσ)) ≪≫
          hσ₂_iso b w₁
      let j_iso : (m.app ⟨b⟩).toFunctor.obj c.fst ≅ (t.app ⟨b⟩).toFunctor.obj c.snd :=
        (CategoricalPullback.π₁ _ _ |>.mapIso j) ≪≫
          (t.app ⟨b⟩).toFunctor.mapIso (iso_snd b w₁).symm
      let d : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        ⟨c.fst, c.snd, j_iso⟩
      let r : R.space.obj b := pt R.space (T := b.unop) ((R.equiv b).asEquivalence.inverse.obj d)
      let hr_iso : (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r⟩⟩) ≅ d :=
        (R.equiv b).asEquivalence.counitIso.app d
      let eΦ : Φ b d ≅ c :=
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (U.v.app ⟨b⟩).toFunctor.map (𝟙 c.fst) ≫ c.iso.hom =
            ((e_f b).hom.app c.fst ≫
              (V.v.app ⟨b⟩).toFunctor.map
                (j.hom.fst ≫ (t.app ⟨b⟩).toFunctor.map (iso_snd b w₁).inv)) ≫
            (tV.app ⟨b⟩).toFunctor.map (𝟙 c.snd)
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          have hjw : (V.v.app ⟨b⟩).toFunctor.map j.hom.fst =
              (e_f b).inv.app c.fst ≫ c.iso.hom ≫
                (tV.app ⟨b⟩).toFunctor.map (iso_snd b w₁).hom := by
            have h := j.hom.w
            change (V.v.app ⟨b⟩).toFunctor.map j.hom.fst ≫ 𝟙 _ =
              ((e_f b).inv.app c.fst ≫ c.iso.hom ≫
                (tV.app ⟨b⟩).toFunctor.map (iso_snd b w₁).hom) ≫
                (s₂V.app ⟨b⟩).toFunctor.map j.hom.snd at h
            have hsnd : j.hom.snd = 𝟙 _ := Discrete.hom_eq
            erw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at h
            exact h
          have hjw' : (e_f b).hom.app c.fst ≫
              (V.v.app ⟨b⟩).toFunctor.map j.hom.fst =
            c.iso.hom ≫ (tV.app ⟨b⟩).toFunctor.map (iso_snd b w₁).hom := by
            refine Eq.trans (congrArg ((e_f b).hom.app c.fst ≫ ·) hjw) ?_
            refine Eq.trans (Category.assoc _ _ _).symm ?_
            refine Eq.trans (congrArg (· ≫ _) ((e_f b).hom_inv_id_app c.fst)) ?_
            exact Category.id_comp _
          have h_snd_inv : (tV.app ⟨b⟩).toFunctor.map (iso_snd b w₁).hom ≫
              (tV.app ⟨b⟩).toFunctor.map (iso_snd b w₁).inv = 𝟙 _ :=
            ((tV.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
              ((congrArg ((tV.app ⟨b⟩).toFunctor.map) (iso_snd b w₁).hom_inv_id).trans
                ((tV.app ⟨b⟩).toFunctor.map_id _))
          refine Eq.trans (Category.comp_id _).symm ?_
          refine Eq.trans (congrArg (_ ≫ ·) h_snd_inv.symm) ?_
          refine Eq.trans (Category.assoc _ _ _).symm ?_
          refine Eq.trans (congrArg (· ≫ _) hjw'.symm) ?_
          refine Eq.trans (Category.assoc _ _ _) ?_
          exact congrArg ((e_f b).hom.app c.fst ≫ ·)
            (((V.v.app ⟨b⟩).toFunctor.map_comp _ _).symm) )
      have hδr : δ.app b r = a_S.app b w₁ := by
        let e : (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨δ.app b r⟩⟩) ≅
            (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨a_S.app b w₁⟩⟩) :=
          hδ_iso b r ≪≫ Φ_iso b hr_iso ≪≫ eΦ
        exact hom_eq R_U.space ((R_U.equiv b).preimage e.hom)
      obtain ⟨p, _, hp₂⟩ := hpb.2.2 r w₁ hδr
      exact ⟨p, hp₂, hp₂⟩
  -- Step 6: Pull back `a_Q` along `σ₁` and `σ₂` to get schemes `S₁, S₂` with étale maps `r₁, r₂` to `Q`.
  let hr := ha_Q.relativelyRepresentable
  let S₁ : Scheme.{u} := hr.pullback σ₁
  let r₁ : S₁ ⟶ Q := yoneda.preimage (hr.fst σ₁)
  let p₁ : S₁ ⟶ S := hr.snd σ₁
  have hsq₁ : IsPullback (yoneda.map r₁) (yoneda.map p₁) a_Q σ₁ := by
    simpa [r₁, yoneda.map_preimage] using hr.isPullback σ₁
  have : Etale p₁ := ha_Q.etale_snd σ₁
  have hr₁_comp : r₁ ≫ q_S = p₁ := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hqs_eq, ← Category.assoc, hsq₁.w, Category.assoc, hσ₁_sec, Category.comp_id]
  have : Etale (r₁ ≫ q_S) := hr₁_comp ▸ inferInstance
  have : Etale r₁ := Etale.of_comp r₁ q_S
  let S₂ : Scheme.{u} := hr.pullback σ₂
  let r₂ : S₂ ⟶ Q := yoneda.preimage (hr.fst σ₂)
  let p₂ : S₂ ⟶ S := hr.snd σ₂
  have hsq₂ : IsPullback (yoneda.map r₂) (yoneda.map p₂) a_Q σ₂ := by
    simpa [r₂, yoneda.map_preimage] using hr.isPullback σ₂
  have : Etale p₂ := ha_Q.etale_snd σ₂
  have hr₂_comp : r₂ ≫ q_S = p₂ := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hqs_eq, ← Category.assoc, hsq₂.w, Category.assoc, hσ₂_sec, Category.comp_id]
  have : Etale (r₂ ≫ q_S) := hr₂_comp ▸ inferInstance
  have : Etale r₂ := Etale.of_comp r₂ q_S
  -- Form the scheme `W := S₁ ×_Q S₂`.
  let W : Scheme.{u} := pullback r₁ r₂
  let w₁ : W ⟶ S₁ := pullback.fst r₁ r₂
  let w₂ : W ⟶ S₂ := pullback.snd r₁ r₂
  have : Etale w₁ :=
    MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback r₁ r₂).flip ‹Etale r₂›
  have : Etale (w₁ ≫ p₁ ≫ g_S) := inferInstance
  -- Construct `α : h_W ⟶ P₁` fitting in a pullback square over `a_Q`.
  have hW_pb : IsPullback (yoneda.map w₁) (yoneda.map w₂) (yoneda.map r₁) (yoneda.map r₂) :=
    (IsPullback.of_hasPullback r₁ r₂).map yoneda
  have hα_cond : yoneda.map (w₁ ≫ p₁) ≫ σ₁ = yoneda.map (w₂ ≫ p₂) ≫ σ₂ := by
    calc yoneda.map (w₁ ≫ p₁) ≫ σ₁
        = yoneda.map w₁ ≫ yoneda.map p₁ ≫ σ₁ := by rw [Functor.map_comp, Category.assoc]
      _ = yoneda.map w₁ ≫ yoneda.map r₁ ≫ a_Q := by rw [hsq₁.w]
      _ = (yoneda.map w₁ ≫ yoneda.map r₁) ≫ a_Q := by rw [Category.assoc]
      _ = (yoneda.map w₂ ≫ yoneda.map r₂) ≫ a_Q := by rw [hW_pb.w]
      _ = yoneda.map w₂ ≫ yoneda.map r₂ ≫ a_Q := by rw [Category.assoc]
      _ = yoneda.map w₂ ≫ yoneda.map p₂ ≫ σ₂ := by rw [hsq₂.w]
      _ = yoneda.map (w₂ ≫ p₂) ≫ σ₂ := by rw [Functor.map_comp, Category.assoc]
  let α : yoneda.obj W ⟶ P₁ := hP₁_pb.lift (yoneda.map (w₁ ≫ p₁)) (yoneda.map (w₂ ≫ p₂)) hα_cond
  have hα_snd : α ≫ snd₁ = yoneda.map (w₁ ≫ p₁) := hP₁_pb.lift_fst _ _ _
  have hα_snd₂ : α ≫ snd₁ = yoneda.map (w₂ ≫ p₂) := hP₁_pb.lift_snd _ _ _
  have hα_pb : IsPullback (yoneda.map (w₁ ≫ r₁)) α a_Q (snd₁ ≫ σ₁) := by
    have hcomm : yoneda.map (w₁ ≫ r₁) ≫ a_Q = α ≫ snd₁ ≫ σ₁ := by
      rw [Functor.map_comp, Category.assoc, hsq₁.w, ← Category.assoc, ← Functor.map_comp, ← hα_snd,
        Category.assoc]
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro c
      have hc₁ : c.fst ≫ a_Q = (c.snd ≫ snd₁) ≫ σ₁ := by simpa [Category.assoc] using c.condition
      have hc₂ : c.fst ≫ a_Q = (c.snd ≫ snd₁) ≫ σ₂ :=
        calc c.fst ≫ a_Q
            = (c.snd ≫ snd₁) ≫ σ₁ := hc₁
          _ = c.snd ≫ snd₁ ≫ σ₁ := Category.assoc _ _ _
          _ = c.snd ≫ snd₁ ≫ σ₂ := congrArg (c.snd ≫ ·) hP₁_pb.w
          _ = (c.snd ≫ snd₁) ≫ σ₂ := (Category.assoc _ _ _).symm
      let l₁ : c.pt ⟶ yoneda.obj S₁ := hsq₁.lift c.fst (c.snd ≫ snd₁) hc₁
      let l₂ : c.pt ⟶ yoneda.obj S₂ := hsq₂.lift c.fst (c.snd ≫ snd₁) hc₂
      exact hW_pb.lift l₁ l₂ (by rw [hsq₁.lift_fst, hsq₂.lift_fst])
    · intro c
      simp only [Functor.map_comp, ← Category.assoc, hW_pb.lift_fst, hsq₁.lift_fst]
    · intro c
      apply hP₁_pb.hom_ext
      · rw [Category.assoc, hα_snd, Functor.map_comp, ← Category.assoc, hW_pb.lift_fst, hsq₁.lift_snd]
      · rw [Category.assoc, hα_snd₂, Functor.map_comp, ← Category.assoc, hW_pb.lift_snd, hsq₂.lift_snd]
    · intro c k hk₁ hk₂
      apply hW_pb.hom_ext
      · rw [hW_pb.lift_fst]
        apply hsq₁.hom_ext
        · rw [hsq₁.lift_fst, Category.assoc, ← Functor.map_comp]
          exact hk₁
        · rw [hsq₁.lift_snd, Category.assoc, ← Functor.map_comp, ← hα_snd, ← Category.assoc, hk₂]
      · rw [hW_pb.lift_snd]
        apply hsq₂.hom_ext
        · rw [hsq₂.lift_fst, Category.assoc, ← hW_pb.w, ← Category.assoc, Category.assoc k,
            ← Functor.map_comp]
          exact hk₁
        · rw [hsq₂.lift_snd, Category.assoc, ← Functor.map_comp, ← hα_snd₂, ← Category.assoc, hk₂]
  -- Show `α ≫ fst₁ : h_W ⟶ R.space` is an étale atlas of `R.space`.
  have key : ∀ (P : MorphismProperty Scheme.{u}) [P.IsStableUnderComposition]
      [P.IsStableUnderBaseChange], P.presheaf a_S → P.presheaf a_Q →
      P.presheaf (α ≫ fst₁) := by
    intro P _ _ hPaS hPaQ
    have : (P.presheaf).IsStableUnderBaseChange := relative_isStableUnderBaseChange P
    have : (P.presheaf).IsStableUnderComposition := inferInstance
    have hα_P : P.presheaf α := (P.presheaf).of_isPullback hα_pb hPaQ
    have hfst₁_P : P.presheaf fst₁ := (P.presheaf).of_isPullback hfst₁_pb.flip hPaS
    exact (P.presheaf).comp_mem _ _ hα_P hfst₁_P
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have ha_W : EtaleAtlas (α ≫ fst₁) := ⟨key @Etale ha_S.etale ha_Q.etale, key @Surjective ha_S.surjective ha_Q.surjective⟩
  refine ⟨⟨W, α ≫ fst₁, ha_W⟩, ?_⟩
  have hcomp : (α ≫ fst₁) ≫ R.toBase = yoneda.map (w₁ ≫ p₁ ≫ g_S) := by
    calc (α ≫ fst₁) ≫ R.toBase
        = α ≫ fst₁ ≫ δ ≫ R_U.toBase := by rw [Category.assoc, hδ_base]
      _ = α ≫ snd₁ ≫ a_S ≫ R_U.toBase := by rw [← Category.assoc fst₁, pullback.condition, Category.assoc]
      _ = (α ≫ snd₁) ≫ yoneda.map g_S := by rw [← hgs_eq, Category.assoc]
      _ = yoneda.map (w₁ ≫ p₁) ≫ yoneda.map g_S := by rw [hα_snd]
      _ = yoneda.map (w₁ ≫ p₁ ≫ g_S) := by rw [← Functor.map_comp, Category.assoc]
  rw [hcomp, yoneda.preimage_map]
  infer_instance

end HodgeAtoms.Stack
