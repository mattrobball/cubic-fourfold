module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pt_pullback

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem eqToIso_inv' {C : Type*} [Category C] {X Y : C} (p : X = Y) :
    (eqToIso p).inv = eqToHom p.symm := by
  cases p
  rfl

private theorem eqToIso_symm' {C : Type*} [Category C] {X Y : C} (h : X = Y) :
    (eqToIso h).symm = eqToIso h.symm := by
  cases h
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

/-- Transporting an isomorphism along equal morphisms `g₁ = g₂` differs by the eqToIso
casts along that equality. -/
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

/-- The map from the pullback of the pointwise presheaf along `e` to the pointwise presheaf
over `T₀`, built from the pointwise transport value map of
`separated_descent_cover_isom_pt_pullback`. -/
private noncomputable def ptPullbackComp {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (e : T' ⟶ T)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (φ : T' ⟶ T₀)
    (ha : (a.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (hb : (b.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj (mapObj φ)) :
    Limits.pullback (isomPointwiseToBase a b) (yoneda.map e) ⟶ isomPointwise a₀ b₀ where
  app X := TypeCat.ofHom (ptPullbackCompApp e φ ha hb X)
  naturality X Y f := by
    refine ConcreteCategory.ext_apply fun t => ?_
    exact ptPullbackCompApp_naturality e φ ha hb X Y f t

private theorem ptPullbackComp_app {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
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
    (ptPullbackComp e φ ha hb).app X t =
      ⟨(Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ φ,
        (eqToIso (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q)) h) ≪≫
          transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
            (yoneda.map e)).app X t) ha).symm ≪≫
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2 ≪≫
          (eqToIso (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q)) h) ≪≫
            transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
              (yoneda.map e)).app X t) hb)⟩ :=
  ptPullbackCompApp_apply e φ ha hb X t h


private theorem ptPullbackComp_toBase {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (e : T' ⟶ T)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (φ : T' ⟶ T₀)
    (ha : (a.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (hb : (b.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj (mapObj φ)) :
    ptPullbackComp e φ ha hb ≫ isomPointwiseToBase a₀ b₀ =
      Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e) ≫ yoneda.map φ := by
  apply CategoryTheory.NatTrans.ext
  funext X
  refine ConcreteCategory.ext_apply fun t => ?_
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
  show (isomPointwiseToBase a₀ b₀).app X ((ptPullbackComp e φ ha hb).app X t) =
    (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ φ
  rw [ptPullbackComp_app e φ ha hb X t hcond, isomPointwiseToBase_app]

private theorem ptPullbackComp_fst_comp_self {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (e : T' ⟶ T)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (φ : T' ⟶ T₀)
    (ha : (a.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (hb : (b.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (X : Scheme.{u}ᵒᵖ)
    (t : (Limits.pullback (isomPointwiseToBase a b) (yoneda.map e)).obj X) :
    (ptPullbackComp φ e ha.symm hb.symm).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t) =
      (Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t := by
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
  have hfstF : (Limits.pullback.fst (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t) =
      (ptPullbackComp e φ ha hb).app X t := by
    have hlift : Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb) ≫
        Limits.pullback.fst (isomPointwiseToBase a₀ b₀) (yoneda.map φ) =
      ptPullbackComp e φ ha hb :=
      Limits.pullback.lift_fst _ _ _
    exact ConcreteCategory.congr_hom (congrArg (fun η :
      Limits.pullback (isomPointwiseToBase a b) (yoneda.map e) ⟶ isomPointwise a₀ b₀ =>
      η.app X) hlift) t
  have hsndF : (Limits.pullback.snd (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t) =
      (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t := by
    have hlift : Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb) ≫
        Limits.pullback.snd (isomPointwiseToBase a₀ b₀) (yoneda.map φ) =
      Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e) :=
      Limits.pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (congrArg (fun η :
      Limits.pullback (isomPointwiseToBase a b) (yoneda.map e) ⟶ yoneda.obj T' =>
      η.app X) hlift) t
  have hf1F : ((Limits.pullback.fst (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t)).1 =
      (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)).app X t ≫ φ := by
    rw [hfstF, ptPullbackComp_app e φ ha hb X t (hcond X t)]
  have h0 : ((Limits.pullback.fst (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t)).1 =
      (Limits.pullback.snd (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t) ≫ φ :=
    hf1F.trans (congrArg (· ≫ φ) hsndF).symm
  have hfsteq : (Limits.pullback.snd (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t) ≫ e =
      ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).1 :=
    (congrArg (· ≫ e) hsndF).trans (hcond X t).symm
  have hf2 : ((Limits.pullback.fst (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t)).2 ≍
      (eqToIso (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q)) (hcond X t)) ≪≫
        transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
          (yoneda.map e)).app X t) ha).symm ≪≫
        ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2 ≪≫
        (eqToIso (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q)) (hcond X t)) ≪≫
          transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
            (yoneda.map e)).app X t) hb) := by
    rw [hfstF, ptPullbackComp_app e φ ha hb X t (hcond X t)]
  have hf2eq : ((Limits.pullback.fst (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X
        ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
          (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
          (ptPullbackComp_toBase e φ ha hb)).app X t)).2 =
      cast (congrArg (fun q => (a₀.app ⟨X⟩).toFunctor.obj (mapObj q) ≅
          (b₀.app ⟨X⟩).toFunctor.obj (mapObj q)) hf1F.symm)
        (((eqToIso (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q)) (hcond X t)) ≪≫
          transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
            (yoneda.map e)).app X t) ha).symm ≪≫
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2 ≪≫
          (eqToIso (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q)) (hcond X t)) ≪≫
            transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
              (yoneda.map e)).app X t) hb)) :
          (a₀.app ⟨X⟩).toFunctor.obj
              (mapObj ((Limits.pullback.snd (isomPointwiseToBase a b)
                (yoneda.map e)).app X t ≫ φ)) ≅
            (b₀.app ⟨X⟩).toFunctor.obj
              (mapObj ((Limits.pullback.snd (isomPointwiseToBase a b)
                (yoneda.map e)).app X t ≫ φ))) :=
    eq_of_heq (hf2.trans (cast_heq (congrArg
      (fun q => (a₀.app ⟨X⟩).toFunctor.obj (mapObj q) ≅
        (b₀.app ⟨X⟩).toFunctor.obj (mapObj q)) hf1F.symm)
      (((eqToIso (congrArg (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q)) (hcond X t)) ≪≫
          transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
            (yoneda.map e)).app X t) ha).symm ≪≫
          ((Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t).2 ≪≫
          (eqToIso (congrArg (fun q => (b.app ⟨X⟩).toFunctor.obj (mapObj q)) (hcond X t)) ≪≫
            transpIso ((Limits.pullback.snd (isomPointwiseToBase a b)
              (yoneda.map e)).app X t) hb)) :
          (a₀.app ⟨X⟩).toFunctor.obj
              (mapObj ((Limits.pullback.snd (isomPointwiseToBase a b)
                (yoneda.map e)).app X t ≫ φ)) ≅
            (b₀.app ⟨X⟩).toFunctor.obj
              (mapObj ((Limits.pullback.snd (isomPointwiseToBase a b)
                (yoneda.map e)).app X t ≫ φ)))).symm)
  rw [ptPullbackComp_app φ e ha.symm hb.symm X _ h0]
  refine Sigma.ext hfsteq ?_
  refine HEq.trans (cast_heq (congrArg
    (fun q => (a.app ⟨X⟩).toFunctor.obj (mapObj q) ≅
      (b.app ⟨X⟩).toFunctor.obj (mapObj q)) hfsteq) _).symm (heq_of_eq ?_)
  dsimp only
  rw [cast_iso_congr, hf2eq, cast_iso_congr,
    transpIso_congrArg ha.symm hsndF, transpIso_congrArg hb.symm hsndF,
    transpIso_symm, transpIso_symm]
  apply Iso.ext
  have hEqRefl : ∀ {C : Type (u + 1)} [Category.{u} C] {X : C} (p : X = X), eqToHom p = 𝟙 X :=
    fun p => eqToHom_refl _ _
  simp [transpIso_hom, transpIso_inv, hEqRefl]
  exact congrArg mapObj hf1F.symm
  exact congrArg mapObj hfsteq

private theorem pullback_pt_iso_of_fibre_isos {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (e : T' ⟶ T)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (φ : T' ⟶ T₀)
    (ha : (a.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj (mapObj φ))
    (hb : (b.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj (mapObj φ)) :
    ∃ iso : Limits.pullback (isomPointwiseToBase a b) (yoneda.map e) ≅
        Limits.pullback (isomPointwiseToBase a₀ b₀) (yoneda.map φ),
      iso.hom ≫ Limits.pullback.snd (isomPointwiseToBase a₀ b₀) (yoneda.map φ) =
        Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e) := by
  refine ⟨⟨Limits.pullback.lift (ptPullbackComp e φ ha hb)
      (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
      (ptPullbackComp_toBase e φ ha hb),
    Limits.pullback.lift (ptPullbackComp φ e ha.symm hb.symm)
      (Limits.pullback.snd (isomPointwiseToBase a₀ b₀) (yoneda.map φ))
      (ptPullbackComp_toBase φ e ha.symm hb.symm), ?_, ?_⟩,
    Limits.pullback.lift_snd _ _ _⟩
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst]
      apply CategoryTheory.NatTrans.ext
      funext X
      refine ConcreteCategory.ext_apply fun t => ?_
      show (ptPullbackComp φ e ha.symm hb.symm).app X
          ((Limits.pullback.lift (ptPullbackComp e φ ha hb)
            (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e))
            (ptPullbackComp_toBase e φ ha hb)).app X t) =
        (Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e)).app X t
      exact ptPullbackComp_fst_comp_self e φ ha hb X t
    · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        Category.id_comp]
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst]
      apply CategoryTheory.NatTrans.ext
      funext X
      refine ConcreteCategory.ext_apply fun t => ?_
      show (ptPullbackComp e φ ha hb).app X
          ((Limits.pullback.lift (ptPullbackComp φ e ha.symm hb.symm)
            (Limits.pullback.snd (isomPointwiseToBase a₀ b₀) (yoneda.map φ))
            (ptPullbackComp_toBase φ e ha.symm hb.symm)).app X t) =
        (Limits.pullback.fst (isomPointwiseToBase a₀ b₀) (yoneda.map φ)).app X t
      exact ptPullbackComp_fst_comp_self φ e ha.symm hb.symm X t
    · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        Category.id_comp]

private theorem pullback_isomToBase_iso_pullback_pt {G : SchPseudofunctor.{u}} {T T' : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b) (e : T' ⟶ T)
    (isoR : R.isomSpace ≅ isomPointwise a b)
    (hRbase : isoR.hom ≫ isomPointwiseToBase a b = R.isomToBase) :
    ∃ iso : Limits.pullback R.isomToBase (yoneda.map e) ≅
        Limits.pullback (isomPointwiseToBase a b) (yoneda.map e),
      iso.hom ≫ Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e) =
        Limits.pullback.snd R.isomToBase (yoneda.map e) := by
  have hGbase : isoR.inv ≫ R.isomToBase = isomPointwiseToBase a b := by
    rw [← hRbase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨⟨Limits.pullback.lift
      (Limits.pullback.fst R.isomToBase (yoneda.map e) ≫ isoR.hom)
      (Limits.pullback.snd R.isomToBase (yoneda.map e)) (by
        rw [Category.assoc, hRbase]
        exact Limits.pullback.condition),
    Limits.pullback.lift
      (Limits.pullback.fst (isomPointwiseToBase a b) (yoneda.map e) ≫ isoR.inv)
      (Limits.pullback.snd (isomPointwiseToBase a b) (yoneda.map e)) (by
        rw [Category.assoc, hGbase]
        exact Limits.pullback.condition), ?_, ?_⟩,
    Limits.pullback.lift_snd _ _ _⟩
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        Limits.pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        Category.id_comp]
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        Limits.pullback.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        Category.id_comp]

/-- Base change of an Isom space along a morphism of schemes (Stacks, Tag 04YP), transported
along fibre isomorphisms: the pullback of `Isom_T(a, b) ⟶ h_T` along `e : T' ⟶ T` is isomorphic
over `h_{T'}` to the pullback of `Isom_{T₀}(a₀, b₀) ⟶ h_{T₀}` along `φ : T' ⟶ T₀` whenever `a(e)`
is isomorphic to `a₀(φ)` and `b(e)` is isomorphic to `b₀(φ)` in the fibre over `T'`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.isom_base_change"]
theorem pullback_isomToBase_iso_of_etale_cover {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b)
    (e : T' ⟶ T) (φ : T' ⟶ T₀)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (R₀ : SpaceRep a₀ b₀)
    (ha : Nonempty ((a.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T)) from ⟨⟨e⟩⟩) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T₀)) from ⟨⟨φ⟩⟩)))
    (hb : Nonempty ((b.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T)) from ⟨⟨e⟩⟩) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T₀)) from ⟨⟨φ⟩⟩))) :
    ∃ iso : Limits.pullback R.isomToBase (yoneda.map e) ≅
        Limits.pullback R₀.isomToBase (yoneda.map φ),
      iso.hom ≫ Limits.pullback.snd R₀.isomToBase (yoneda.map φ) =
        Limits.pullback.snd R.isomToBase (yoneda.map e) := by
  obtain ⟨ha'⟩ := ha
  obtain ⟨hb'⟩ := hb
  have haM : (a.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj (mapObj φ) := by
    rw [mapObj_eq, mapObj_eq]
    exact ha'
  have hbM : (b.app (.mk (op T'))).toFunctor.obj (mapObj e) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj (mapObj φ) := by
    rw [mapObj_eq, mapObj_eq]
    exact hb'
  obtain ⟨isoR, hR1, -⟩ := isomSpace_iso_isomPointwise R
  obtain ⟨isoR0, hR01, -⟩ := isomSpace_iso_isomPointwise R₀
  have hRbase : isoR.hom ≫ isomPointwiseToBase a b = R.isomToBase := by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    obtain ⟨i, hi⟩ := hR1 X s
    show (isomPointwiseToBase a b).app X (isoR.hom.app X s) = R.isomToBase.app X s
    rw [hi, isomPointwiseToBase_app]
  have hR0base : isoR0.hom ≫ isomPointwiseToBase a₀ b₀ = R₀.isomToBase := by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    obtain ⟨i, hi⟩ := hR01 X s
    show (isomPointwiseToBase a₀ b₀).app X (isoR0.hom.app X s) = R₀.isomToBase.app X s
    rw [hi, isomPointwiseToBase_app]
  obtain ⟨iso1, hiso1⟩ := pullback_isomToBase_iso_pullback_pt R e isoR hRbase
  obtain ⟨iso2, hiso2⟩ := pullback_pt_iso_of_fibre_isos e φ haM hbM
  obtain ⟨iso3, hiso3⟩ := pullback_isomToBase_iso_pullback_pt R₀ φ isoR0 hR0base
  refine ⟨iso1 ≪≫ iso2 ≪≫ iso3.symm, ?_⟩
  have h3 : iso3.inv ≫ Limits.pullback.snd R₀.isomToBase (yoneda.map φ) =
      Limits.pullback.snd (isomPointwiseToBase a₀ b₀) (yoneda.map φ) := by
    rw [← hiso3, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Category.assoc, h3,
    Category.assoc, hiso2, hiso1]

end HodgeAtoms.Stack.StacksBridge
