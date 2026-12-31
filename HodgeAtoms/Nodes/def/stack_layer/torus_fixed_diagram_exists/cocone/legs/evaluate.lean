module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe r w z

namespace HodgeAtoms

variable {C : Type*} [Category C] {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
  [∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)]

/-- Evaluating coherent fixed objects at the identity label, landed in the fibre of `F`. -/
noncomputable def HomotopyFixedFiber.evaluateToFiber (U : C) :
    HomotopyFixedFiber ρ A U ⥤ F.obj ⟨op U⟩ :=
  Classical.choose (HomotopyFixedFiber.evaluate_lift ρ A U)

omit [∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)] in
/-- Evaluation at the identity label landed in the fibre is evaluation in the total category. -/
theorem HomotopyFixedFiber.evaluateToFiber_spec (U : C) :
    HomotopyFixedFiber.evaluateToFiber ρ A U ⋙ actionFiberInclusion A U
      = HomotopyFixedFiber.evaluate ρ A U :=
  Classical.choose_spec (HomotopyFixedFiber.evaluate_lift ρ A U)

/-- The identity-label pullback transformation between evaluations landed in fibres. -/
noncomputable def HomotopyFixedFiber.evaluatePullbackTrans {V U : C} (f : V ⟶ U) :
    (HomotopyFixedFiber.evaluateToFiber ρ A U ⋙ (F.map ⟨f.op⟩).toFunctor) ⟶
      (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f ⋙
        HomotopyFixedFiber.evaluateToFiber ρ A V) :=
  Classical.choose (HomotopyFixedFiber.pullback_natTrans ρ A f _
    (HomotopyFixedFiber.evaluateToFiber_spec ρ A U) _
    (HomotopyFixedFiber.evaluateToFiber_spec ρ A V))

/-- The identity-label pullback transformation is the fibre part of evaluation on the
identity-label pullback arrow. -/
theorem HomotopyFixedFiber.evaluatePullbackTrans_spec {V U : C} (f : V ⟶ U)
    (x : HomotopyFixedFiber ρ A U) :
    HEq ((HomotopyFixedFiber.evaluatePullbackTrans ρ A f).app x)
      (((HomotopyFixedFiber.inclusion ρ A U).obj x).map (fixedLabelPullback H f)).fiber :=
  Classical.choose_spec (HomotopyFixedFiber.pullback_natTrans ρ A f _
    (HomotopyFixedFiber.evaluateToFiber_spec ρ A U) _
    (HomotopyFixedFiber.evaluateToFiber_spec ρ A V)) x

/-- The identity-label pullback transformation landed in fibres is an isomorphism, since the
fibres of `F` are groupoids. -/
noncomputable def HomotopyFixedFiber.evaluatePullbackIso {V U : C} (f : V ⟶ U) :
    (HomotopyFixedFiber.evaluateToFiber ρ A U ⋙ (F.map ⟨f.op⟩).toFunctor) ≅
      (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f ⋙
        HomotopyFixedFiber.evaluateToFiber ρ A V) :=
  NatIso.ofComponents (fun x => asIso ((HomotopyFixedFiber.evaluatePullbackTrans ρ A f).app x))
    (fun α => by
      simp only [asIso_hom]
      exact (HomotopyFixedFiber.evaluatePullbackTrans ρ A f).naturality α)

/-- The inverse of the identity-label pullback isomorphism landed in fibres. -/
noncomputable def HomotopyFixedFiber.evaluatePullbackIsoInv {V U : C} (f : V ⟶ U) :
    (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f ⋙
        HomotopyFixedFiber.evaluateToFiber ρ A V) ≅
      (HomotopyFixedFiber.evaluateToFiber ρ A U ⋙ (F.map ⟨f.op⟩).toFunctor) :=
  (HomotopyFixedFiber.evaluatePullbackIso ρ A f).symm

/-- The inverse component of the inverse pullback isomorphism is the pullback transformation. -/
theorem HomotopyFixedFiber.evaluatePullbackIsoInv_inv_app {V U : C} (f : V ⟶ U)
    (x : HomotopyFixedFiber ρ A U) :
    (HomotopyFixedFiber.evaluatePullbackIsoInv ρ A f).inv.app x
      = (HomotopyFixedFiber.evaluatePullbackTrans ρ A f).app x := by
  simp [HomotopyFixedFiber.evaluatePullbackIsoInv, HomotopyFixedFiber.evaluatePullbackIso]

/-- The direct component of the inverse pullback isomorphism is the inverse of the pullback
transformation. -/
theorem HomotopyFixedFiber.evaluatePullbackIsoInv_hom_app {V U : C} (f : V ⟶ U)
    (x : HomotopyFixedFiber ρ A U) :
    (HomotopyFixedFiber.evaluatePullbackIsoInv ρ A f).hom.app x
      = inv ((HomotopyFixedFiber.evaluatePullbackTrans ρ A f).app x) := by
  simp [HomotopyFixedFiber.evaluatePullbackIsoInv, HomotopyFixedFiber.evaluatePullbackIso]

private theorem heq_of_conj {D : Type*} [Category D] {a a' b b' : D} {M : a ⟶ b} {S : a' ⟶ b'}
    (e : a = a') (e' : b' = b) (h : M = eqToHom e ≫ S ≫ eqToHom e') : HEq M S := by
  subst e e'
  simpa using h

private theorem grothArrow_eq {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}}
    {a b a' b' : Pseudofunctor.Grothendieck P} (φ : a' ⟶ b') (ha : a = a') (hb : b = b')
    (β : a.base ⟶ b.base) (hβ : HEq β φ.base)
    (n : (P.map β.toLoc).toFunctor.obj a.fiber ⟶ b.fiber) (hn : HEq n φ.fiber) :
    @Eq (a ⟶ b) ⟨β, n⟩ (eqToHom ha ≫ φ ≫ eqToHom hb.symm) := by
  subst ha hb
  obtain ⟨β', n'⟩ := φ
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq hn
  simp

private theorem comp_eq_comp_of_eq {D : Type*} [Category D] {a b c : D} {p p' : a ⟶ b}
    {q q' : b ⟶ c} (hp : p = p') (hq : q = q') : p ≫ q = p' ≫ q' := by
  rw [hp, hq]

private theorem map_conj_comp {D E : Type*} [Category D] [Category E] (L : D ⥤ E)
    {x y y₁ t : D} (p : x ⟶ y₁) (q : x ⟶ y) (m : y ⟶ t) (h : y₁ = t)
    (hp : p ≫ eqToHom h = q ≫ m) {a c d : E} (ea : a = L.obj x) (eb : L.obj y₁ = d)
    (ec : L.obj y = c) (ec' : c = L.obj y) (ed : L.obj t = d) :
    eqToHom ea ≫ L.map p ≫ eqToHom eb =
      (eqToHom ea ≫ L.map q ≫ eqToHom ec) ≫ (eqToHom ec' ≫ L.map m ≫ eqToHom ed) := by
  subst h ea eb ec
  rw [eqToHom_refl, Category.comp_id] at hp
  subst hp
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_comp_law {𝒮 : Type*} [Category 𝒮] (P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z})
    (s : Cᵒᵖ ⥤ 𝒮) {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W)
    {a : P.obj ⟨s.obj U⟩} {b : P.obj ⟨s.obj V⟩} {c : P.obj ⟨s.obj W⟩}
    (nf : (P.map (s.map f).toLoc).toFunctor.obj a ⟶ b)
    (ng : (P.map (s.map g).toLoc).toFunctor.obj b ⟶ c)
    (nfg : (P.map (s.map (f ≫ g)).toLoc).toFunctor.obj a ⟶ c)
    (E : @Eq ((⟨s.obj U, a⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨s.obj W, c⟩) ⟨s.map (f ≫ g), nfg⟩
      (CategoryStruct.comp (X := (⟨s.obj U, a⟩ : Pseudofunctor.Grothendieck P))
        (Y := ⟨s.obj V, b⟩) (Z := ⟨s.obj W, c⟩) ⟨s.map f, nf⟩ ⟨s.map g, ng⟩)) :
    nfg = ((s.toPseudofunctor.comp P).mapComp ⟨f⟩ ⟨g⟩).hom.toNatTrans.app a ≫
      (P.map (s.map g).toLoc).toFunctor.map nf ≫ ng := by
  have hE := Pseudofunctor.Grothendieck.Hom.congr E
  simp [PrelaxFunctor.map₂_eqToHom] at hE ⊢
  exact hE

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_id_law {𝒮 : Type*} [Category 𝒮] (P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z})
    (s : Cᵒᵖ ⥤ 𝒮) {U : Cᵒᵖ} {a b : P.obj ⟨s.obj U⟩}
    (n : (P.map (s.map (𝟙 U)).toLoc).toFunctor.obj a ⟶ b) (hab : b = a)
    (h : (⟨s.obj U, a⟩ : Pseudofunctor.Grothendieck P) = ⟨s.obj U, b⟩)
    (E : (⟨s.map (𝟙 U), n⟩ : (⟨s.obj U, a⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨s.obj U, b⟩) =
      eqToHom h) :
    n ≫ eqToHom hab = ((s.toPseudofunctor.comp P).mapId ⟨U⟩).hom.toNatTrans.app a := by
  subst hab
  rw [eqToHom_refl] at E
  have hE := Pseudofunctor.Grothendieck.Hom.congr E
  simp [PrelaxFunctor.map₂_eqToHom] at hE ⊢
  exact hE

/-- The total arrow of the pullback transformation is the value of a fixed object on the
identity-label pullback arrow. -/
private theorem evaluatePullback_arrow
    (act : LocallyDiscrete (Grothendieck (deloopedPresheaf G)) ⥤ᵖ Cat.{w, z})
    [∀ U : Cᵒᵖ, IsGroupoid ((G.singleObjSection.toFunctor.toPseudofunctor.comp act).obj ⟨U⟩)]
    {V U : C} (f : V ⟶ U) (x : HomotopyFixedFiber ρ (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ U)
    (L : FixedLabels H U ⥤ Pseudofunctor.Grothendieck act)
    (hL : (HomotopyFixedFiber.inclusion ρ (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ U).obj x = L)
    {c : act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩}
    (n : (act.map (G.singleObjSection.toFunctor.map f.op).toLoc).toFunctor.obj
        ((HomotopyFixedFiber.evaluateToFiber ρ (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ U).obj x) ⟶ c)
    (hc : (HomotopyFixedFiber.evaluateToFiber ρ (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ V).obj
      ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ f).obj x) = c)
    (hn : HEq n ((HomotopyFixedFiber.evaluatePullbackTrans ρ (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ f).app x)) :
    ∃ (e : (⟨_, (HomotopyFixedFiber.evaluateToFiber ρ (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ U).obj x⟩ :
          Pseudofunctor.Grothendieck act) = L.obj (fixedLabelIdentity H U))
      (e' : L.obj ((changeFixedLabels (𝟙 H) f).obj (fixedLabelIdentity H V)) =
        (⟨_, c⟩ : Pseudofunctor.Grothendieck act)),
      @Eq ((⟨_, (HomotopyFixedFiber.evaluateToFiber ρ (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ U).obj x⟩ :
          Pseudofunctor.Grothendieck act) ⟶ ⟨_, c⟩) ⟨G.singleObjSection.toFunctor.map f.op, n⟩
        (eqToHom e ≫ L.map (fixedLabelPullback H f) ≫ eqToHom e') := by
  subst hL hc
  let A : CoherentGroupPresheafAction G (G.singleObjSection.toFunctor.toPseudofunctor.comp act) :=
    ⟨act, rfl⟩
  have eU : (actionFiberInclusion A U).obj ((HomotopyFixedFiber.evaluateToFiber ρ A U).obj x) =
      ((HomotopyFixedFiber.inclusion ρ A U).obj x).obj (fixedLabelIdentity H U) :=
    (Functor.congr_obj (HomotopyFixedFiber.evaluateToFiber_spec ρ A U) x).trans
      (Functor.congr_obj (HomotopyFixedFiber.evaluate_eq_inclusion_comp ρ A U) x)
  have eV : (actionFiberInclusion A V).obj ((HomotopyFixedFiber.evaluateToFiber ρ A V).obj
      ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).obj x)) =
      ((HomotopyFixedFiber.inclusion ρ A U).obj x).obj
        ((changeFixedLabels (𝟙 H) f).obj (fixedLabelIdentity H V)) :=
    ((Functor.congr_obj (HomotopyFixedFiber.evaluateToFiber_spec ρ A V) _).trans
      (Functor.congr_obj (HomotopyFixedFiber.evaluate_eq_inclusion_comp ρ A V) _)).trans
      (Functor.congr_obj (HomotopyFixedFiber.inclusion_obj_restrict ρ (𝟙 H) ρ
        (Category.id_comp ρ) A f x) (fixedLabelIdentity H V))
  refine ⟨eU, eV.symm, grothArrow_eq _ eU eV _ ?_ n
    (hn.trans (HomotopyFixedFiber.evaluatePullbackTrans_spec ρ A f x))⟩
  have hx := Functor.congr_hom (Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const ρ A U) x)
    (fixedLabelPullback H f)
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.const_obj_obj,
    Functor.comp_map, Pseudofunctor.Grothendieck.forget_map] at hx
  exact ((heq_of_conj _ _ hx).trans
    (heq_of_conj _ _ (fixedLabelsToAction_map_pullback ρ f))).symm

/-- The unit law for the pullback transformations landed in fibres. -/
theorem HomotopyFixedFiber.evaluatePullbackTrans_id (U : C) (y : HomotopyFixedFiber ρ A U)
    (hr : (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A (𝟙 U)).obj y = y) :
    (HomotopyFixedFiber.evaluatePullbackTrans ρ A (𝟙 U)).app y ≫
        eqToHom (congrArg (HomotopyFixedFiber.evaluateToFiber ρ A U).obj hr) =
      (F.mapId ⟨op U⟩).hom.toNatTrans.app ((HomotopyFixedFiber.evaluateToFiber ρ A U).obj y) := by
  obtain ⟨act, hF⟩ := A
  subst hF
  obtain ⟨e, e', E⟩ := evaluatePullback_arrow ρ act (𝟙 U) y _ rfl _ rfl HEq.rfl
  rw [fixedLabelPullback_id, eqToHom_map, eqToHom_trans, eqToHom_trans] at E
  exact pullback_id_law act G.singleObjSection.toFunctor _ _ _ E

/-- The composition law for the pullback transformations landed in fibres. -/
theorem HomotopyFixedFiber.evaluatePullbackTrans_comp {W V U : C} (f : V ⟶ U) (g : W ⟶ V)
    (y : HomotopyFixedFiber ρ A U)
    (hr : (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A (g ≫ f)).obj y
      = (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f ⋙
          HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A g).obj y) :
    (HomotopyFixedFiber.evaluatePullbackTrans ρ A (g ≫ f)).app y ≫
        eqToHom (congrArg (HomotopyFixedFiber.evaluateToFiber ρ A W).obj hr) =
      (F.mapComp ⟨f.op⟩ ⟨g.op⟩).hom.toNatTrans.app
          ((HomotopyFixedFiber.evaluateToFiber ρ A U).obj y) ≫
        (F.map ⟨g.op⟩).toFunctor.map ((HomotopyFixedFiber.evaluatePullbackTrans ρ A f).app y) ≫
        (HomotopyFixedFiber.evaluatePullbackTrans ρ A g).app
          ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).obj y) := by
  obtain ⟨act, hF⟩ := A
  subst hF
  obtain ⟨e₁, e₁', E₁⟩ := evaluatePullback_arrow ρ act f y _ rfl _ rfl HEq.rfl
  obtain ⟨e₂, e₂', E₂⟩ := evaluatePullback_arrow ρ act g
    ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) _ f).obj y) _
    (HomotopyFixedFiber.inclusion_obj_restrict ρ (𝟙 H) ρ (Category.id_comp ρ) _ f y) _ rfl HEq.rfl
  have hr' := congrArg (HomotopyFixedFiber.evaluateToFiber ρ
    (⟨act, rfl⟩ : CoherentGroupPresheafAction G
      (G.singleObjSection.toFunctor.toPseudofunctor.comp act)) W).obj hr
  obtain ⟨e₃, e₃', E₃⟩ := evaluatePullback_arrow ρ act (g ≫ f) y _ rfl
    ((HomotopyFixedFiber.evaluatePullbackTrans ρ _ (g ≫ f)).app y ≫ eqToHom hr') hr'
    (comp_eqToHom_heq _ _)
  refine pullback_comp_law act G.singleObjSection.toFunctor f.op g.op _ _ _ ?_
  have E₁₂ := comp_eq_comp_of_eq (D := Pseudofunctor.Grothendieck act) E₁ E₂
  refine E₃.trans (Eq.trans ?_ E₁₂.symm)
  have hp : fixedLabelPullback H (g ≫ f) ≫
      eqToHom (Functor.congr_obj (changeFixedLabels_comp (𝟙 H) (𝟙 H) f g) _).symm =
      fixedLabelPullback H f ≫ (changeFixedLabels (𝟙 H) f).map (fixedLabelPullback H g) := by
    have key := fixedLabelPullback_comp_loop H f g 1 1
      (Functor.congr_obj (changeFixedLabels_comp (𝟙 H) (𝟙 H) f g) _).symm
    rw [map_one, mul_one] at key
    simp only [fixedLabelLoop_one, CategoryTheory.Functor.map_id, Category.comp_id] at key
    exact key
  exact map_conj_comp _ _ _ _ _ hp _ _ _ _ _

/-- The unit law for the inverse pullback isomorphisms landed in fibres, on components. -/
theorem HomotopyFixedFiber.evaluatePullbackIsoInv_id (U : C)
    (y : HomotopyFixedFiber ρ A U)
    (hr : (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A (𝟙 U)).obj y = y) :
    (HomotopyFixedFiber.evaluatePullbackIsoInv ρ A (𝟙 U)).hom.app y
      ≫ (F.mapId ⟨op U⟩).hom.toNatTrans.app ((HomotopyFixedFiber.evaluateToFiber ρ A U).obj y)
      = eqToHom (congrArg (HomotopyFixedFiber.evaluateToFiber ρ A U).obj hr) := by
  rw [HomotopyFixedFiber.evaluatePullbackIsoInv_hom_app, IsIso.inv_comp_eq]
  exact (HomotopyFixedFiber.evaluatePullbackTrans_id ρ A U y hr).symm

/-- The composition law for the inverse pullback isomorphisms landed in fibres, on components. -/
theorem HomotopyFixedFiber.evaluatePullbackIsoInv_comp {W V U : C} (f : V ⟶ U) (g : W ⟶ V)
    (y : HomotopyFixedFiber ρ A U)
    (hr : (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A (g ≫ f)).obj y
      = (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f ⋙
          HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A g).obj y) :
    (HomotopyFixedFiber.evaluatePullbackIsoInv ρ A (g ≫ f)).hom.app y
      ≫ (F.mapComp ⟨f.op⟩ ⟨g.op⟩).hom.toNatTrans.app ((HomotopyFixedFiber.evaluateToFiber ρ A U).obj y)
      = (HomotopyFixedFiber.evaluateToFiber ρ A W).map (eqToHom hr)
        ≫ (HomotopyFixedFiber.evaluatePullbackIsoInv ρ A g).hom.app
            ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).obj y)
        ≫ (F.map ⟨g.op⟩).toFunctor.map
            ((HomotopyFixedFiber.evaluatePullbackIsoInv ρ A f).hom.app y) := by
  rw [HomotopyFixedFiber.evaluatePullbackIsoInv_hom_app,
    HomotopyFixedFiber.evaluatePullbackIsoInv_hom_app,
    HomotopyFixedFiber.evaluatePullbackIsoInv_hom_app, IsIso.inv_comp_eq, eqToHom_map]
  rw [← Category.assoc, HomotopyFixedFiber.evaluatePullbackTrans_comp ρ A f g y hr]
  simp only [Category.assoc]
  rw [IsIso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

end HodgeAtoms
