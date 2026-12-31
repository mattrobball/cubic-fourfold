module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The value map from the pullback of the pointwise presheaf along `e` to the pointwise
presheaf over `T₀`: a section given by `u : X ⟶ T'` and an isomorphism `i` is sent to
`u ≫ φ` with `i` transported along the restrictions of the given fibre isomorphisms. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pt_pullback_app"]
noncomputable def ptPullbackCompApp {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (e : T' ⟶ T)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (φ : T' ⟶ T₀)
    (ha : (a.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (hb : (b.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj (mapObj φ)) (X : Scheme.{u}ᵒᵖ)
    (t : (Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).obj X) :
    (isomPointwise a₀ b₀).obj X := by
  have hcond : ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).1 =
      (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ e := by
    have hcond0 : Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e) ≫
          isomPointwiseToBase a b =
        Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e) ≫ yoneda.map e :=
      Limits.pullback.condition
    have h : (isomPointwiseToBase a b).app X
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t) =
        (yoneda.map e).app X
          ((Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t) :=
      ConcreteCategory.congr_hom (congrArg (fun η :
        Limits.pullback (isomPointwiseToBase a b) (yoneda.map e) ⟶ yoneda.obj T =>
        η.app X) hcond0) t
    rw [isomPointwiseToBase_app] at h
    exact h
  exact ⟨(Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ φ,
    (eqToIso (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q)) hcond) ≪≫
      transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
        (yoneda.map e)).app X t) ha).symm ≪≫
      ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2 ≪≫
      (eqToIso (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q)) hcond) ≪≫
        transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
          (yoneda.map e)).app X t) hb)⟩

/-- The value map of the pointwise pullback transport presheaf at a section `t` over `X`:
writing `s` for the second projection of `t` and `(m, f)` for its first projection, so `f`
is the fibre isomorphism at `X` along `m` and `h : m = s ≫ e`, the value is the pair
`s ≫ φ` and `f` conjugated by `ha` and `hb` transported along `s`, via the `eqToIso`
identifications along `h`. It depends on `f`, `h`, `ha` and `hb`, not on `s` alone. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pt_pullback_app_apply"]
theorem ptPullbackCompApp_apply {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (e : T' ⟶ T)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (φ : T' ⟶ T₀)
    (ha : (a.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (hb : (b.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (X : Scheme.{u}ᵒᵖ)
    (t : (Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).obj X)
    (h : ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).1 =
      (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ e) :
    ptPullbackCompApp e φ ha hb X t =
      ⟨(Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ φ,
        (eqToIso (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q)) h) ≪≫
          transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
            (yoneda.map e)).app X t) ha).symm ≪≫
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2 ≪≫
          (eqToIso (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q)) h) ≪≫
            transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
              (yoneda.map e)).app X t) hb)⟩ := by
  unfold ptPullbackCompApp
  rfl

private theorem eqToIso_inv' {C : Type*} [Category C] {X Y : C} (p : X = Y) :
    (eqToIso p).inv = eqToHom p.symm := by
  cases p
  rfl

private theorem transpIso_trans {G : SchPseudofunctor.{u}} {S₁ S₂ S₃ Z X : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G}
    {γ : (schemeStack S₃).toSchPseudofunctor.StrongTrans G} (f : Z ⟶ X)
    {p₁ : X ⟶ S₁} {p₂ : X ⟶ S₂} {p₃ : X ⟶ S₃}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p₁) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj p₂))
    (j : (β.app (.mk (op X))).toFunctor.obj (mapObj p₂) ≅
      (γ.app (.mk (op X))).toFunctor.obj (mapObj p₃)) :
    transpIso (α := α) (β := γ) f (i ≪≫ j) =
      transpIso (α := α) (β := β) f i ≪≫ transpIso (α := β) (β := γ) f j := by
  apply Iso.ext
  simp only [transpIso_eq]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    Iso.trans_hom]
  simp only [CategoryTheory.Functor.mapIso_hom]
  erw [Iso.trans_hom]
  simp only [Iso.symm_hom, CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Category.id_comp]

private theorem transpIso_symm {G : SchPseudofunctor.{u}} {S₁ S₂ Z X : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G} (f : Z ⟶ X)
    {p₁ : X ⟶ S₁} {p₂ : X ⟶ S₂}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p₁) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj p₂)) :
    transpIso (α := β) (β := α) f i.symm = (transpIso (α := α) (β := β) f i).symm := by
  apply Iso.ext
  simp only [transpIso_eq]
  simp only [Iso.symm_hom]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_inv, Iso.trans_inv]
  simp only [Iso.symm_hom, Iso.symm_inv, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.mapIso_inv, Category.assoc]

/-- Transporting an isomorphism along equal morphisms differs by the eqToIso casts. -/
private theorem transpIso_congrArg {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans G}
    {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans G}
    {p : X ⟶ S₁} {q : X ⟶ S₂}
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj q))
    {g₁ g₂ : Z ⟶ X} (hg : g₁ = g₂) :
    transpIso (α := α) (β := β) g₁ i =
      (eqToIso (congrArg (fun g => (α.app (.mk (op Z))).toFunctor.obj (mapObj (g ≫ p)))
        hg.symm)).symm ≪≫
        transpIso (α := α) (β := β) g₂ i ≪≫
          eqToIso (congrArg (fun g => (β.app (.mk (op Z))).toFunctor.obj (mapObj (g ≫ q)))
            hg.symm) := by
  have hcast : cast (congrArg
        (fun g => (α.app (.mk (op Z))).toFunctor.obj (mapObj (g ≫ p)) ≅
          (β.app (.mk (op Z))).toFunctor.obj (mapObj (g ≫ q))) hg.symm)
        (transpIso (α := α) (β := β) g₂ i) =
      transpIso (α := α) (β := β) g₁ i := by
    induction hg
    rfl
  exact hcast.symm.trans (cast_iso_congr
    (A := fun g => (α.app (.mk (op Z))).toFunctor.obj (mapObj (g ≫ p)))
    (B := fun g => (β.app (.mk (op Z))).toFunctor.obj (mapObj (g ≫ q))) hg.symm _)

/-- Naturality of the pointwise pullback transport value map: restricting a transported
section is transporting the restriction, by compatibility of transpIso with composition
and with equality casts. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_pt_pullback_naturality"]
theorem ptPullbackCompApp_naturality {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (e : T' ⟶ T)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (φ : T' ⟶ T₀)
    (ha : (a.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (hb : (b.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (X Y : Scheme.{u}ᵒᵖ) (f : X ⟶ Y)
    (t : (Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).obj X) :
    ptPullbackCompApp e φ ha hb Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t) =
      (isomPointwise a₀ b₀).map f (ptPullbackCompApp e φ ha hb X t) := by
  have hcond : ∀ (X : Scheme.{u}ᵒᵖ)
      (t : (Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).obj X),
      ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).1 =
        (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ e := by
    intro X t
    have hcond0 : Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e) ≫
          isomPointwiseToBase a b =
        Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e) ≫ yoneda.map e :=
      Limits.pullback.condition
    have h : (isomPointwiseToBase a b).app X
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t) =
        (yoneda.map e).app X
          ((Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t) :=
      ConcreteCategory.congr_hom (congrArg (fun η :
        Limits.pullback (isomPointwiseToBase a b) (yoneda.map e) ⟶ yoneda.obj T =>
        η.app X) hcond0) t
    rw [isomPointwiseToBase_app] at h
    exact h
  have hsnd : (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t) =
      f.unop ≫ (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t :=
    ConcreteCategory.congr_hom
      ((Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).naturality f) t
  have hfst : (Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t) =
      (isomPointwise a b).map f
        ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t) :=
    ConcreteCategory.congr_hom
      ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).naturality f) t
  have hf1 : ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)).1 =
      f.unop ≫ ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).1 := by
    rw [hfst, isomPointwise_map_apply]
  have hfsteq : (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t) ≫ φ =
      f.unop ≫ ((Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ φ) :=
    (congrArg (· ≫ φ) hsnd).trans
      (Category.assoc f.unop
        ((Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t) φ)
  have hf2 : ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)).2 ≍
      transpIso f.unop
        ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2 := by
    rw [hfst, isomPointwise_map_apply]
  have hf2eq : (((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)).2 :
        (a.app (.mk (op Y.unop))).toFunctor.obj
            (mapObj ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app Y
              ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)).1) ≅
          (b.app (.mk (op Y.unop))).toFunctor.obj
            (mapObj ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app Y
              ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)).1)) =
      cast (congrArg (fun q => (a.app (.mk (op Y.unop))).toFunctor.obj (mapObj q) ≅
          (b.app (.mk (op Y.unop))).toFunctor.obj (mapObj q)) hf1.symm)
        (transpIso f.unop
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2) :=
    eq_of_heq (hf2.trans (cast_heq (congrArg
      (fun q => (a.app (.mk (op Y.unop))).toFunctor.obj (mapObj q) ≅
        (b.app (.mk (op Y.unop))).toFunctor.obj (mapObj q)) hf1.symm) _).symm)
  have hf2hom : (((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)).2).hom =
      eqToHom (congrArg (fun q => (a.app (.mk (op Y.unop))).toFunctor.obj (mapObj q)) hf1) ≫
        (transpIso f.unop
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2).hom ≫
        eqToHom (congrArg (fun q => (b.app (.mk (op Y.unop))).toFunctor.obj (mapObj q))
          hf1).symm := by
    have h := congrArg Iso.hom hf2eq
    rw [cast_iso_congr] at h
    simpa only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom, eqToIso_inv'] using h
    exact congrArg mapObj hf1.symm
  show (⟨(Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app Y
        ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t) ≫ φ,
      (eqToIso (congrArg (fun q => (a.app ⟨Y⟩).toFunctor.obj (mapObj q))
          (hcond Y _)) ≪≫
        transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
          (yoneda.map e)).app Y
          ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)) ha).symm ≪≫
        ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app Y
          ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)).2 ≪≫
        (eqToIso (congrArg (fun q => (b.app ⟨Y⟩).toFunctor.obj (mapObj q))
            (hcond Y _)) ≪≫
          transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
            (yoneda.map e)).app Y
            ((Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).map f t)) hb)⟩ :
      isomPointwiseObj a₀ b₀ Y) =
    (⟨f.unop ≫ ((Limits.pullback.snd (isomPointwiseToBase a b)
          (yoneda.map e)).app X t ≫ φ),
      transpIso f.unop
        ((eqToIso (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q))
            (hcond X t)) ≪≫
          transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
            (yoneda.map e)).app X t) ha).symm ≪≫
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2 ≪≫
          (eqToIso (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q))
              (hcond X t)) ≪≫
            transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
              (yoneda.map e)).app X t) hb))⟩ : isomPointwiseObj a₀ b₀ Y)
  refine Sigma.ext hfsteq ?_
  refine HEq.trans (cast_heq (congrArg
    (fun q => (a₀.app ⟨Y⟩).toFunctor.obj (mapObj q) ≅
      (b₀.app ⟨Y⟩).toFunctor.obj (mapObj q)) hfsteq) _).symm (heq_of_eq ?_)
  have hcompa := transpIso_comp_iso (α := a) (β := a₀)
    ((Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t).op
    (f.unop).op ha
  have hcompb := transpIso_comp_iso (α := b) (β := b₀)
    ((Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t).op
    (f.unop).op hb
  simp only [Quiver.Hom.unop_op] at hcompa hcompb
  rw [cast_iso_congr, transpIso_trans, transpIso_trans, transpIso_symm,
    transpIso_trans, transpIso_eqToIso, transpIso_trans, transpIso_eqToIso,
    hcompa, hcompb, transpIso_congrArg ha hsnd, transpIso_congrArg hb hsnd]
  dsimp only
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
  rw [hf2hom]
  have hEqRefl : ∀ {C : Type (u + 1)} [Category.{u} C] {X : C} (p : X = X), eqToHom p = 𝟙 X :=
    fun p => eqToHom_refl _ _
  simp [transpIso_hom, transpIso_inv, hEqRefl]
  all_goals
    first
      | exact congrArg mapObj hfsteq
      | exact congrArg mapObj hf1
      | exact congrArg mapObj hf1.symm
      | exact hcond X t

end HodgeAtoms.Stack.StacksBridge
