module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
  {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
  {act : LocallyDiscrete (Grothendieck (deloopedPresheaf G)) ⥤ᵖ Cat.{w, z}}
  (β : Z ⟶ G.singleObjSection.toFunctor.toPseudofunctor.comp act)
  (L : ∀ U : C, Z.obj ⟨op U⟩ ⥤ (FixedLabels H U ⥤ Pseudofunctor.Grothendieck act))

/-- The label arrow of an arrow of the delooping. -/
private noncomputable def labelArrow {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) :
    fixedLabelIdentity H x.base.unop ⟶
      (changeFixedLabels (𝟙 H) g.base.unop).obj (fixedLabelIdentity H y.base.unop) :=
  fixedLabelPullback H g.base.unop ≫ (changeFixedLabels (𝟙 H) g.base.unop).map
    (fixedLabelLoop H y.base.unop (show H.obj y.base from g.fiber))

private theorem labelArrow_section {U V : Cᵒᵖ} (f : U ⟶ V) :
    labelArrow (H := H) (H.singleObjSection.toFunctor.map f) = fixedLabelPullback H f.unop := by
  unfold labelArrow
  have h : (show H.obj V from (H.singleObjSection.toFunctor.map f).fiber) = 1 := rfl
  erw [h, fixedLabelLoop_one, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem labelArrow_loop (U : Cᵒᵖ) (t : H.obj U) :
    ∃ a b, labelArrow (H := H) (⟨𝟙 U, t⟩ : H.singleObjSection.toFunctor.obj U ⟶
        H.singleObjSection.toFunctor.obj U) =
      eqToHom a ≫ fixedLabelLoop H U.unop t ≫ eqToHom b := by
  have h := Functor.congr_hom (changeFixedLabels_id H U.unop) (fixedLabelLoop H U.unop t)
  have h' : (changeFixedLabels (𝟙 H) (𝟙 U.unop)).map (fixedLabelLoop H U.unop t) =
      eqToHom (Functor.congr_obj (changeFixedLabels_id H U.unop) _) ≫
        fixedLabelLoop H U.unop t ≫
        eqToHom (Functor.congr_obj (changeFixedLabels_id H U.unop) _).symm := h
  exact ⟨_, _, (congrArg₂ (· ≫ ·) (fixedLabelPullback_id H U.unop) h').trans
    (eqToHom_trans_assoc _ _ _)⟩

/-- The point of the total category over an object of the delooping given by the component
of the underlying transformation. -/
private def liftPoint (x : Grothendieck (deloopedPresheaf H)) (z : Z.obj ⟨x.base⟩) :
    Pseudofunctor.Grothendieck act :=
  ⟨(Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).obj x,
    (β.app ⟨x.base⟩).toFunctor.obj z⟩

variable
  (hid : ∀ U : C, L U ⋙ (CategoryTheory.evaluation _ _).obj (fixedLabelIdentity H U) =
    (β.app ⟨op U⟩).toFunctor ⋙
      actionFiberInclusion (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act)
        ⟨act, rfl⟩ U)
  (hres : ∀ {U V : C} (f : V ⟶ U), (Z.map f.op.toLoc).toFunctor ⋙ L V =
    L U ⋙ (Functor.whiskeringLeft _ _ _).obj (changeFixedLabels (𝟙 H) f))

private theorem map₂_app_eq_eqToHom {E : Type*} [Category E]
    (W : LocallyDiscrete E ⥤ᵖ Cat.{w, z}) {a b : LocallyDiscrete E} {f g : a ⟶ b} (η : f ⟶ g)
    (y : W.obj a) : ∃ h, (W.map₂ η).toNatTrans.app y = eqToHom h := by
  obtain rfl := LocallyDiscrete.eq_of_hom η
  have : η = 𝟙 f := Subsingleton.elim _ _
  subst this
  refine ⟨rfl, ?_⟩
  rw [PrelaxFunctor.map₂_id]
  rfl

private theorem pseudofunctorComp_mapId_hom_app {D E : Type*} [Category D] [Category E]
    (F : D ⥤ E) (W : LocallyDiscrete E ⥤ᵖ Cat.{w, z}) (d : D) (y : W.obj ⟨F.obj d⟩) :
    ∃ h, ((F.toPseudofunctor.comp W).mapId ⟨d⟩).hom.toNatTrans.app y =
      eqToHom h ≫ (W.mapId ⟨F.obj d⟩).hom.toNatTrans.app y := by
  obtain ⟨h, e⟩ := map₂_app_eq_eqToHom W (F.toPseudofunctor.mapId ⟨d⟩).hom y
  exact ⟨h, congrArg (· ≫ (W.mapId ⟨F.obj d⟩).hom.toNatTrans.app y) e⟩

private theorem pseudofunctorComp_mapComp_hom_app {D E : Type*} [Category D] [Category E]
    (F : D ⥤ E) (W : LocallyDiscrete E ⥤ᵖ Cat.{w, z}) {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    (y : W.obj ⟨F.obj a⟩) :
    ∃ h, ((F.toPseudofunctor.comp W).mapComp f.toLoc g.toLoc).hom.toNatTrans.app y =
      eqToHom h ≫
        (W.mapComp (F.map f).toLoc (F.map g).toLoc).hom.toNatTrans.app y := by
  obtain ⟨h, e⟩ := map₂_app_eq_eqToHom W (F.toPseudofunctor.mapComp f.toLoc g.toLoc).hom y
  exact ⟨h, congrArg
    (· ≫ (W.mapComp (F.map f).toLoc (F.map g).toLoc).hom.toNatTrans.app y) e⟩

private theorem eq_conj_of_heq {D : Type*} [Category D] {a b a' b' : D} (t : a ⟶ b)
    (s : a' ⟶ b') (p : a = a') (q : b' = b) (h : HEq t s) : t = eqToHom p ≫ s ≫ eqToHom q := by
  subst p q
  obtain rfl := eq_of_heq h
  simp

private theorem identity_law {D : Type*} [Category D] {X W X' W' V Y : D} (T : X ⟶ W)
    [IsIso T] (i : W' ≅ X') (p : X = X') (q : W = W') (h : HEq T i.inv) (b : X' = V)
    (a : X = V) (m : V ⟶ Y) (n : W' ⟶ Y) (hn : i.hom ≫ eqToHom b ≫ m = n) (c : W = W')
    (u : W ⟶ W') (hu : u = eqToHom c) :
    inv T ≫ eqToHom a ≫ m = (u ≫ n) ≫ 𝟙 _ ≫ 𝟙 _ := by
  subst p q b hu
  obtain rfl := eq_of_heq h
  subst hn
  simp

private theorem composition_law {D : Type*} [Category D] {X W X' Y V W' : D} (T : X ⟶ W)
    [IsIso T] (mc : X' ⟶ Y) (M : Y ⟶ V) [IsIso M] (K : V ⟶ W') [IsIso K] (p : X = X')
    (q : W' = W) (hT : T = eqToHom p ≫ (mc ≫ M ≫ K) ≫ eqToHom q) (a : X = X') (c : W = W')
    (u : W ⟶ W') (hu : u = eqToHom c) (N : V ⟶ Y)
    (hN : N = inv M) : inv T ≫ eqToHom a ≫ mc = u ≫ 𝟙 _ ≫ inv K ≫ 𝟙 _ ≫ N ≫ 𝟙 _ := by
  subst p q hu hN
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hT ⊢
  subst hT
  simp

include hid in
private theorem liftPoint_source (x : Grothendieck (deloopedPresheaf H)) (z : Z.obj ⟨x.base⟩) :
    liftPoint ρ β x z = ((L x.base.unop).obj z).obj (fixedLabelIdentity H x.base.unop) :=
  (Functor.congr_obj (hid x.base.unop) z).symm

include hid hres in
private theorem liftPoint_target {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y)
    (z : Z.obj ⟨x.base⟩) :
    ((L x.base.unop).obj z).obj
        ((changeFixedLabels (𝟙 H) g.base.unop).obj (fixedLabelIdentity H y.base.unop)) =
      liftPoint ρ β y ((Z.map g.base.toLoc).toFunctor.obj z) :=
  (Functor.congr_obj (Functor.congr_obj (hres g.base.unop) z) _).symm.trans
    (Functor.congr_obj (hid y.base.unop) _)

/-- The arrow of the total category lifting an arrow of the delooping. -/
private noncomputable def liftArrow {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y)
    (z : Z.obj ⟨x.base⟩) :
    liftPoint ρ β x z ⟶ liftPoint ρ β y ((Z.map g.base.toLoc).toFunctor.obj z) :=
  eqToHom (liftPoint_source ρ β L hid x z) ≫ ((L x.base.unop).obj z).map (labelArrow g) ≫
    eqToHom (liftPoint_target ρ β L hid hres g z)

include hid in
private theorem liftArrow_base
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) (z : Z.obj ⟨x.base⟩) :
    (liftArrow ρ β L hid hres g z).base =
      (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map
        g := by
  apply eq_of_heq
  unfold liftArrow
  rw [groth_conj_base]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  have h := Functor.congr_hom (htop x.base.unop z) (labelArrow g)
  change (((L x.base.unop).obj z).map (labelArrow g)).base = _ at h
  rw [h]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  unfold labelArrow
  rw [fixedLabelsToAction_map_pullback_loop ρ g.base.unop
    (show H.obj y.base from g.fiber) g rfl HEq.rfl
    ((Functor.congr_obj (htop x.base.unop z) _).symm.trans
      (congrArg Pseudofunctor.Grothendieck.base (liftPoint_source ρ β L hid x z).symm))
    ((congrArg Pseudofunctor.Grothendieck.base (liftPoint_target ρ β L hid hres g z)).symm.trans
      (Functor.congr_obj (htop x.base.unop z) _))]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem conj_square {D : Type*} [Category D] {a a' b b' c c' d d' : D}
    (m : a ⟶ b) (m' : c ⟶ d) (I : a' ⟶ c') (J : b' ⟶ d') (p : b = b') (q : d' = d)
    (r : a = a') (s : c' = c) (e₁ : a' = a) (e₂ : b = b') (e₃ : c' = c) (e₄ : d = d')
    (n : m ≫ (eqToHom p ≫ J ≫ eqToHom q) = (eqToHom r ≫ I ≫ eqToHom s) ≫ m') :
    I ≫ (eqToHom e₃ ≫ m' ≫ eqToHom e₄) = (eqToHom e₁ ≫ m ≫ eqToHom e₂) ≫ J := by
  subst p q r s
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at n ⊢
  exact n.symm

private theorem conj_comp {D : Type*} [Category D] {a a' b b' c c' d e e' f : D}
    (l : a ⟶ b) (m : a ⟶ c) (n : c ⟶ d) (k : c' ⟶ e) (p : b = d)
    (hl : l ≫ eqToHom p = m ≫ n) (q : c = c') (s : e = d) (hn : n = eqToHom q ≫ k ≫ eqToHom s)
    (h₁ : a' = a) (h₂ : b = b') (h₃ : c = f) (h₄ : f = c') (h₅ : e = e') (h₆ : b' = e') :
    (eqToHom h₁ ≫ l ≫ eqToHom h₂) ≫ eqToHom h₆ =
      (eqToHom h₁ ≫ m ≫ eqToHom h₃) ≫ eqToHom h₄ ≫ k ≫ eqToHom h₅ := by
  subst h₁ h₂ h₄ h₃ h₅ s p hn
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hl ⊢
  exact hl

include hid hres in
private theorem liftArrow_natural {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y)
    {z z' : Z.obj ⟨x.base⟩} (φ : z ⟶ z') :
    (⟨𝟙 _, (act.mapId _).hom.toNatTrans.app _ ≫ (β.app ⟨x.base⟩).toFunctor.map φ⟩ :
        liftPoint ρ β x z ⟶ liftPoint ρ β x z') ≫ liftArrow ρ β L hid hres g z' =
      liftArrow ρ β L hid hres g z ≫
        (⟨𝟙 _, (act.mapId _).hom.toNatTrans.app _ ≫
          (β.app ⟨y.base⟩).toFunctor.map ((Z.map g.base.toLoc).toFunctor.map φ)⟩ :
        liftPoint ρ β y ((Z.map g.base.toLoc).toFunctor.obj z) ⟶
          liftPoint ρ β y ((Z.map g.base.toLoc).toFunctor.obj z')) := by
  have ha := Functor.congr_hom (hid x.base.unop) φ
  simp only [Functor.comp_map, evaluation_obj_map] at ha
  erw [actionFiberInclusion_mk_map] at ha
  have hb := Functor.congr_hom (hid y.base.unop) ((Z.map g.base.toLoc).toFunctor.map φ)
  simp only [Functor.comp_map, evaluation_obj_map] at hb
  erw [actionFiberInclusion_mk_map] at hb
  have hc := NatTrans.congr_app (Functor.congr_hom (hres g.base.unop) φ)
    (fixedLabelIdentity H y.base.unop)
  simp only [Functor.comp_map, NatTrans.comp_app, eqToHom_app,
    Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] at hc
  erw [hb] at hc
  have n := ((L x.base.unop).map φ).naturality (labelArrow g)
  have hd : ((L x.base.unop).map φ).app
      ((changeFixedLabels (𝟙 H) g.base.unop).obj (fixedLabelIdentity H y.base.unop)) =
      eqToHom ((liftPoint_target ρ β L hid hres g z).trans rfl) ≫
        (⟨𝟙 _, (act.mapId _).hom.toNatTrans.app _ ≫
          (β.app ⟨y.base⟩).toFunctor.map ((Z.map g.base.toLoc).toFunctor.map φ)⟩ :
          liftPoint ρ β y ((Z.map g.base.toLoc).toFunctor.obj z) ⟶
            liftPoint ρ β y ((Z.map g.base.toLoc).toFunctor.obj z')) ≫
        eqToHom (liftPoint_target ρ β L hid hres g z').symm := by
    refine (conj_eqToHom_iff_heq _ _ _ (liftPoint_target ρ β L hid hres g z')).2 ?_
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm.trans
      ((heq_of_eq hc.symm).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))
  rw [hd, ha] at n
  exact conj_square _ _ _ _ _ _ _ _ _ _ _ _ n

include hid hres in
private theorem liftArrow_comp
    (hZ : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (z : Z.obj a),
      ∃ h, (Z.mapComp f g).hom.toNatTrans.app z = eqToHom h)
    {x y t : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) (k : y ⟶ t) (z : Z.obj ⟨x.base⟩)
    (h : (Z.map (g ≫ k).base.toLoc).toFunctor.obj z =
      (Z.map k.base.toLoc).toFunctor.obj ((Z.map g.base.toLoc).toFunctor.obj z)) :
    liftArrow ρ β L hid hres (g ≫ k) z ≫ eqToHom (congrArg (liftPoint ρ β t) h) =
      liftArrow ρ β L hid hres g z ≫
        liftArrow ρ β L hid hres k ((Z.map g.base.toLoc).toFunctor.obj z) := by
  have hobj : (changeFixedLabels (𝟙 H) (g ≫ k).base.unop).obj
        (fixedLabelIdentity H t.base.unop) =
      (changeFixedLabels (𝟙 H) g.base.unop).obj
        ((changeFixedLabels (𝟙 H) k.base.unop).obj (fixedLabelIdentity H t.base.unop)) := by
    have e := Functor.congr_obj
      (changeFixedLabels_comp (𝟙 H) (𝟙 H) g.base.unop k.base.unop)
      (fixedLabelIdentity H t.base.unop)
    rw [Category.comp_id] at e
    exact e.symm
  have hfib : (show H.obj t.base from (g ≫ k).fiber) =
      (show H.obj t.base from k.fiber) * (H.map k.base).hom (show H.obj y.base from g.fiber) := by
    change ((show H.obj t.base from k.fiber) *
      (H.map k.base).hom (show H.obj y.base from g.fiber)) * 1 = _
    rw [mul_one]
  have hl : labelArrow (g ≫ k) ≫ eqToHom hobj =
      labelArrow g ≫ (changeFixedLabels (𝟙 H) g.base.unop).map (labelArrow k) := by
    unfold labelArrow
    rw [hfib]
    exact fixedLabelPullback_comp_loop H g.base.unop k.base.unop
      (show H.obj y.base from g.fiber) (show H.obj t.base from k.fiber) hobj
  have hl' := congrArg ((L x.base.unop).obj z).map hl
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map] at hl'
  have hn := Functor.congr_hom (Functor.congr_obj (hres g.base.unop) z) (labelArrow k)
  have hn' : ((L x.base.unop).obj z).map
      ((changeFixedLabels (𝟙 H) g.base.unop).map (labelArrow k)) =
        eqToHom (Functor.congr_obj (Functor.congr_obj (hres g.base.unop) z) _).symm ≫
          ((L y.base.unop).obj ((Z.map g.base.toLoc).toFunctor.obj z)).map (labelArrow k) ≫
          eqToHom (Functor.congr_obj (Functor.congr_obj (hres g.base.unop) z) _) := by
    refine (conj_eqToHom_iff_heq _ _ _
      (Functor.congr_obj (Functor.congr_obj (hres g.base.unop) z) _).symm).2 ?_
    exact ((conj_eqToHom_iff_heq _ _ _
      (Functor.congr_obj (Functor.congr_obj (hres g.base.unop) z) _)).1 hn).symm
  unfold liftArrow
  exact conj_comp _ _ _ _ _ hl' _ _ hn' _ _ _ _ _ _

include hid hres in
private theorem liftArrow_fiber_section
    (hpull : ∀ {U V : C} (f : V ⟶ U) (z : Z.obj ⟨op U⟩),
      HEq ((β.naturality f.op.toLoc).inv.toNatTrans.app z)
        (((L U).obj z).map (fixedLabelPullback H f)).fiber)
    {U V : Cᵒᵖ} (f : U ⟶ V) (z : Z.obj ⟨U⟩) :
    HEq (liftArrow ρ β L hid hres (x := H.singleObjSection.toFunctor.obj U)
        (y := H.singleObjSection.toFunctor.obj V) (H.singleObjSection.toFunctor.map f) z).fiber
      ((β.naturality f.toLoc).inv.toNatTrans.app z) := by
  unfold liftArrow
  refine (groth_conj_fiber_heq _ _ _).trans ?_
  rw [labelArrow_section]
  exact (hpull f.unop z).symm

/-- The fibre component of the lifted arrow. -/
private noncomputable def liftFiber
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) (z : Z.obj ⟨x.base⟩) :
    (act.map ((Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map g).toLoc).toFunctor.obj
      ((β.app ⟨x.base⟩).toFunctor.obj z) ⟶
      (β.app ⟨y.base⟩).toFunctor.obj ((Z.map g.base.toLoc).toFunctor.obj z) :=
  eqToHom (by rw [liftArrow_base ρ β L hid hres htop g z]; rfl) ≫
    (liftArrow ρ β L hid hres g z).fiber

include hid hres in
private theorem liftArrow_eq_mk
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) (z : Z.obj ⟨x.base⟩) :
    liftArrow ρ β L hid hres g z = ⟨_, liftFiber ρ β L hid hres htop g z⟩ := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (liftArrow_base ρ β L hid hres htop g z) ?_
  simp only [liftFiber]
  rfl

include hid hres in
private theorem liftFiber_natural
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y)
    {z z' : Z.obj ⟨x.base⟩} (φ : z ⟶ z') :
    (act.map ((Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map g).toLoc).toFunctor.map
      ((β.app ⟨x.base⟩).toFunctor.map φ) ≫ liftFiber ρ β L hid hres htop g z' =
    liftFiber ρ β L hid hres htop g z ≫
      (β.app ⟨y.base⟩).toFunctor.map ((Z.map g.base.toLoc).toFunctor.map φ) := by
  have n := liftArrow_natural ρ β L hid hres g φ
  rw [liftArrow_eq_mk ρ β L hid hres htop, liftArrow_eq_mk ρ β L hid hres htop] at n
  erw [groth_incl_comp, groth_comp_incl] at n
  have m := Pseudofunctor.Grothendieck.Hom.congr n
  refine m.trans ?_
  erw [eqToHom_refl, Category.id_comp]
  rfl

include hid hres in
private theorem liftFiber_isIso
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) (z : Z.obj ⟨x.base⟩) :
    IsIso (liftFiber ρ β L hid hres htop g z) := by
  have := hgrp y.base.unop
  exact IsGroupoid.all_isIso (C := act.obj ⟨G.singleObjSection.toFunctor.obj y.base⟩) _

include hid hres in
private noncomputable def liftIso
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) :
    (β.app ⟨x.base⟩).toFunctor ⋙ (act.map ((Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map g).toLoc).toFunctor ≅
      (Z.map g.base.toLoc).toFunctor ⋙ (β.app ⟨y.base⟩).toFunctor :=
  NatIso.ofComponents
    (fun z => have := liftFiber_isIso ρ β L hid hres htop hgrp g z
      asIso (liftFiber ρ β L hid hres htop g z))
    (fun φ => liftFiber_natural ρ β L hid hres htop g φ)

include hid hres in
private theorem liftFiber_id
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hpull : ∀ {U V : C} (f : V ⟶ U) (z : Z.obj ⟨op U⟩),
      HEq ((β.naturality f.op.toLoc).inv.toNatTrans.app z)
        (((L U).obj z).map (fixedLabelPullback H f)).fiber)
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    (x : Grothendieck (deloopedPresheaf H)) (z : Z.obj ⟨x.base⟩) :
    (liftIso ρ β L hid hres htop hgrp (𝟙 x)).inv.app z ≫
        (((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp act).mapId
            ⟨x⟩).hom.toNatTrans.app ((β.app ⟨x.base⟩).toFunctor.obj z) =
      (β.app ⟨x.base⟩).toFunctor.map
        ((((Grothendieck.forget (deloopedPresheaf H)).toPseudofunctor.comp Z).mapId
          ⟨x⟩).hom.toNatTrans.app z) ≫ 𝟙 _ ≫ 𝟙 _ := by
  have := liftFiber_isIso ρ β L hid hres htop hgrp (𝟙 x) z
  change inv (liftFiber ρ β L hid hres htop (𝟙 x) z) ≫ _ = _
  have e₁ : H.singleObjSection.toFunctor.map (𝟙 x.base) = 𝟙 x :=
    CategoryTheory.Functor.map_id _ x.base
  have hs : HEq (liftFiber ρ β L hid hres htop (𝟙 x) z)
      ((β.naturality (𝟙 x.base).toLoc).inv.toNatTrans.app z) := by
    rw [← e₁]
    exact (eqToHom_comp_heq _ _).trans
      (liftArrow_fiber_section ρ β L hid hres hpull (𝟙 x.base) z)
  obtain ⟨hQ, eQ⟩ := pseudofunctorComp_mapId_hom_app
    (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
    act x ((β.app ⟨x.base⟩).toFunctor.obj z)
  obtain ⟨hJ, eJ⟩ := pseudofunctorComp_mapId_hom_app G.singleObjSection.toFunctor
    act x.base ((β.app ⟨x.base⟩).toFunctor.obj z)
  obtain ⟨hP, eP⟩ := pseudofunctorComp_mapId_hom_app
    (Grothendieck.forget (deloopedPresheaf H)) Z x z
  have hn := β.naturality_id_hom_app ⟨x.base⟩ z
  have hn' : (β.naturality (𝟙 x.base).toLoc).hom.toNatTrans.app z ≫
      ((G.singleObjSection.toFunctor.toPseudofunctor.comp act).mapId
        ⟨x.base⟩).hom.toNatTrans.app ((β.app ⟨x.base⟩).toFunctor.obj z) =
      (β.app ⟨x.base⟩).toFunctor.map ((Z.mapId ⟨x.base⟩).hom.toNatTrans.app z) := by
    refine (congrArg (· ≫ _) hn).trans ((Category.assoc _ _ _).trans ?_)
    erw [(Cat.Hom.toNatIso ((G.singleObjSection.toFunctor.toPseudofunctor.comp act).mapId
      ⟨x.base⟩)).inv_hom_id_app]
    exact Category.comp_id _
  erw [eJ] at hn'
  rw [eQ, eP]
  erw [Functor.map_comp]
  exact identity_law (liftFiber ρ β L hid hres htop (𝟙 x) z)
    ((Cat.Hom.toNatIso (β.naturality (𝟙 x.base).toLoc)).app z)
    (by
      change _ = (act.map (G.singleObjSection.toFunctor.map (𝟙 x.base)).toLoc).toFunctor.obj
        ((β.app ⟨x.base⟩).toFunctor.obj z)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl)
    rfl hs _ _ _ _ hn' (congrArg (β.app ⟨x.base⟩).toFunctor.obj (by exact hP.trans rfl)) _
      (eqToHom_map _ _)

include hid hres in
private theorem liftFiber_comp
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hZ : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (z : Z.obj a),
      ∃ h, (Z.mapComp f g).hom.toNatTrans.app z = eqToHom h)
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    {x y t : Grothendieck (deloopedPresheaf H)} (g' : x ⟶ y) (k : y ⟶ t) (z : Z.obj ⟨x.base⟩) :
    (liftIso ρ β L hid hres htop hgrp (g' ≫ k)).inv.app z ≫
        (((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp act).mapComp
            g'.toLoc k.toLoc).hom.toNatTrans.app ((β.app ⟨x.base⟩).toFunctor.obj z) =
      (β.app ⟨t.base⟩).toFunctor.map
        ((((Grothendieck.forget (deloopedPresheaf H)).toPseudofunctor.comp Z).mapComp
          g'.toLoc k.toLoc).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
        (liftIso ρ β L hid hres htop hgrp k).inv.app
          ((Z.map g'.base.toLoc).toFunctor.obj z) ≫ 𝟙 _ ≫
        (act.map ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map k).toLoc).toFunctor.map
            ((liftIso ρ β L hid hres htop hgrp g').inv.app z) ≫ 𝟙 _ := by
  have := liftFiber_isIso ρ β L hid hres htop hgrp (g' ≫ k) z
  have := liftFiber_isIso ρ β L hid hres htop hgrp g' z
  have := liftFiber_isIso ρ β L hid hres htop hgrp k ((Z.map g'.base.toLoc).toFunctor.obj z)
  change inv (liftFiber ρ β L hid hres htop (g' ≫ k) z) ≫ _ =
    _ ≫ 𝟙 _ ≫ inv (liftFiber ρ β L hid hres htop k ((Z.map g'.base.toLoc).toFunctor.obj z)) ≫
      𝟙 _ ≫ (act.map ((Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map k).toLoc).toFunctor.map
          (inv (liftFiber ρ β L hid hres htop g' z)) ≫ 𝟙 _
  obtain ⟨hz, ez⟩ := hZ g'.base.toLoc k.base.toLoc z
  have hlift := (liftArrow_comp ρ β L hid hres hZ g' k z hz).trans
    (congrArg₂ (· ≫ ·) (liftArrow_eq_mk ρ β L hid hres htop g' z)
      (liftArrow_eq_mk ρ β L hid hres htop k ((Z.map g'.base.toLoc).toFunctor.obj z)))
  have hs : HEq (liftFiber ρ β L hid hres htop (g' ≫ k) z)
      ((act.mapComp ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map g').toLoc
        ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map k).toLoc).hom.toNatTrans.app
            ((β.app ⟨x.base⟩).toFunctor.obj z) ≫
        (act.map ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map k).toLoc).toFunctor.map
            (liftFiber ρ β L hid hres htop g' z) ≫
        liftFiber ρ β L hid hres htop k ((Z.map g'.base.toLoc).toFunctor.obj z)) := by
    have h₄ := groth_conj_fiber_heq rfl (liftArrow ρ β L hid hres (g' ≫ k) z)
      (congrArg (liftPoint ρ β t) hz)
    have E := (by rw [eqToHom_refl, Category.id_comp] : eqToHom rfl ≫
      liftArrow ρ β L hid hres (g' ≫ k) z ≫ eqToHom (congrArg (liftPoint ρ β t) hz) =
        liftArrow ρ β L hid hres (g' ≫ k) z ≫ eqToHom (congrArg (liftPoint ρ β t) hz)).trans hlift
    exact (eqToHom_comp_heq _ _).trans
      (h₄.symm.trans (congr_arg_heq (fun φ => φ.fiber) E))
  obtain ⟨hQ, eQ⟩ := pseudofunctorComp_mapComp_hom_app
    (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
    act g' k ((β.app ⟨x.base⟩).toFunctor.obj z)
  obtain ⟨hP, eP⟩ := pseudofunctorComp_mapComp_hom_app
    (Grothendieck.forget (deloopedPresheaf H)) Z g' k z
  erw [eQ, eP, ez]
  have hp : (act.map ((Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map (g' ≫ k)).toLoc).toFunctor.obj
        ((β.app ⟨x.base⟩).toFunctor.obj z) =
      (act.map (((Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map g').toLoc ≫
        ((Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map k).toLoc)).toFunctor.obj
        ((β.app ⟨x.base⟩).toFunctor.obj z) := by
    rw [CategoryTheory.Functor.map_comp]
    rfl
  have hq := congrArg (β.app ⟨t.base⟩).toFunctor.obj hz.symm
  have : IsIso ((act.map ((Grothendieck.map (Functor.whiskerRight ρ
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map k).toLoc).toFunctor.map
        (liftFiber ρ β L hid hres htop g' z)) := Functor.map_isIso _ _
  exact composition_law (liftFiber ρ β L hid hres htop (g' ≫ k) z) _ _ _ hp hq
    (eq_conj_of_heq _ _ hp hq hs) _ hq.symm _
    ((congrArg (β.app ⟨t.base⟩).toFunctor.map (eqToHom_trans _ _)).trans (eqToHom_map _ _))
    _ (Functor.map_inv _ _)

include hid hres in
private noncomputable def liftTrans
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hpull : ∀ {U V : C} (f : V ⟶ U) (z : Z.obj ⟨op U⟩),
      HEq ((β.naturality f.op.toLoc).inv.toNatTrans.app z)
        (((L U).obj z).map (fixedLabelPullback H f)).fiber)
    (hZ : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (z : Z.obj a),
      ∃ h, (Z.mapComp f g).hom.toNatTrans.app z = eqToHom h)
    : (Grothendieck.forget (deloopedPresheaf H)).toPseudofunctor.comp Z ⟶
      (Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp act :=
    { app := fun a => β.app ⟨a.as.base⟩
      naturality := fun {a b} g =>
        (Cat.Hom.isoMk (liftIso ρ β L hid hres htop hgrp g.as)).symm
      naturality_naturality := by
        intro a b f g η
        obtain rfl := LocallyDiscrete.eq_of_hom η
        have : η = 𝟙 f := Subsingleton.elim _ _
        subst this
        erw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight,
          Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      naturality_id := by
        intro a
        obtain ⟨x⟩ := a
        apply Cat.Hom₂.ext
        ext z
        exact liftFiber_id ρ β L hid hres htop hpull hgrp x z
      naturality_comp := by
        intro a b c f g
        obtain ⟨x⟩ := a
        obtain ⟨y⟩ := b
        obtain ⟨t⟩ := c
        obtain ⟨g'⟩ := f
        obtain ⟨k⟩ := g
        apply Cat.Hom₂.ext
        ext z
        exact liftFiber_comp ρ β L hid hres htop hZ hgrp g' k z }

include hid hres in
private theorem liftTrans_label
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hpull : ∀ {U V : C} (f : V ⟶ U) (z : Z.obj ⟨op U⟩),
      HEq ((β.naturality f.op.toLoc).inv.toNatTrans.app z)
        (((L U).obj z).map (fixedLabelPullback H f)).fiber)
    (hZ : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (z : Z.obj a),
      ∃ h, (Z.mapComp f g).hom.toNatTrans.app z = eqToHom h)
    {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) (z : Z.obj ⟨x.base⟩) :
    HEq (((liftTrans ρ β L hid hres hgrp htop hpull hZ).naturality g.toLoc).inv.toNatTrans.app z)
      (((L x.base.unop).obj z).map (fixedLabelPullback H g.base.unop ≫
        (changeFixedLabels (𝟙 H) g.base.unop).map
          (fixedLabelLoop H y.base.unop (show H.obj y.base from g.fiber)))).fiber := by
  have key : HEq (liftFiber ρ β L hid hres htop g z) (liftArrow ρ β L hid hres g z).fiber :=
    eqToHom_comp_heq _ _
  exact key.trans (groth_conj_fiber_heq _ _ _)

include hid hres in
private theorem liftTrans_section
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hpull : ∀ {U V : C} (f : V ⟶ U) (z : Z.obj ⟨op U⟩),
      HEq ((β.naturality f.op.toLoc).inv.toNatTrans.app z)
        (((L U).obj z).map (fixedLabelPullback H f)).fiber)
    (hZ : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (z : Z.obj a),
      ∃ h, (Z.mapComp f g).hom.toNatTrans.app z = eqToHom h)
    {U V : Cᵒᵖ} (f : U ⟶ V) (z : Z.obj ⟨U⟩) :
    HEq (((liftTrans ρ β L hid hres hgrp htop hpull hZ).naturality
        (H.singleObjSection.toFunctor.map f).toLoc).inv.toNatTrans.app z)
      ((β.naturality f.toLoc).inv.toNatTrans.app z) := by
  have key : HEq (liftFiber ρ β L hid hres htop (x := H.singleObjSection.toFunctor.obj U)
        (y := H.singleObjSection.toFunctor.obj V) (H.singleObjSection.toFunctor.map f) z)
      (liftArrow ρ β L hid hres (x := H.singleObjSection.toFunctor.obj U)
        (y := H.singleObjSection.toFunctor.obj V) (H.singleObjSection.toFunctor.map f) z).fiber :=
    eqToHom_comp_heq _ _
  exact key.trans (liftArrow_fiber_section ρ β L hid hres hpull f z)

include hid hres in
private theorem liftTrans_loop
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hpull : ∀ {U V : C} (f : V ⟶ U) (z : Z.obj ⟨op U⟩),
      HEq ((β.naturality f.op.toLoc).inv.toNatTrans.app z)
        (((L U).obj z).map (fixedLabelPullback H f)).fiber)
    (hZ : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (z : Z.obj a),
      ∃ h, (Z.mapComp f g).hom.toNatTrans.app z = eqToHom h)
    (U : C) (t : H.obj (op U)) (z : Z.obj ⟨op U⟩) :
    HEq (((liftTrans ρ β L hid hres hgrp htop hpull hZ).naturality (Quiver.Hom.toLoc (⟨𝟙 (op U), t⟩ :
          H.singleObjSection.toFunctor.obj (op U) ⟶
            H.singleObjSection.toFunctor.obj (op U)))).inv.toNatTrans.app z)
      (((L U).obj z).map (fixedLabelLoop H U t)).fiber := by
  refine (liftTrans_label ρ β L hid hres hgrp htop hpull hZ
    (x := H.singleObjSection.toFunctor.obj (op U))
    (y := H.singleObjSection.toFunctor.obj (op U)) _ z).trans ?_
  obtain ⟨a, b, e⟩ := labelArrow_loop (H := H) (op U) t
  have e' := congrArg ((L U).obj z).map e
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at e'
  exact (congr_arg_heq (fun φ => φ.fiber) e').trans (groth_conj_fiber_heq _ _ _)

/-- Coherent lifts of the label functors to the total category of an action make the
underlying transformation equivariant: its inverse naturality at an arrow of the delooping is
the fibre of the lift of the corresponding label arrow. -/
@[blueprint "HodgeAtoms.exists_strongTrans_of_labelLifts"]
theorem exists_strongTrans_of_labelLifts
    (hgrp : ∀ V : C, IsGroupoid (act.obj ⟨G.singleObjSection.toFunctor.obj (op V)⟩))
    (htop : ∀ (U : C) (z : Z.obj ⟨op U⟩),
      (L U).obj z ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction ρ U)
    (hid : ∀ U : C, L U ⋙ (CategoryTheory.evaluation _ _).obj (fixedLabelIdentity H U) =
      (β.app ⟨op U⟩).toFunctor ⋙
        actionFiberInclusion (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act)
          ⟨act, rfl⟩ U)
    (hres : ∀ {U V : C} (f : V ⟶ U), (Z.map f.op.toLoc).toFunctor ⋙ L V =
      L U ⋙ (Functor.whiskeringLeft _ _ _).obj (changeFixedLabels (𝟙 H) f))
    (hpull : ∀ {U V : C} (f : V ⟶ U) (z : Z.obj ⟨op U⟩),
      HEq ((β.naturality f.op.toLoc).inv.toNatTrans.app z)
        (((L U).obj z).map (fixedLabelPullback H f)).fiber)
    (hZ : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (z : Z.obj a),
      ∃ h, (Z.mapComp f g).hom.toNatTrans.app z = eqToHom h) :
    ∃ α : (Grothendieck.forget (deloopedPresheaf H)).toPseudofunctor.comp Z ⟶
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp act,
      (∀ x, α.app ⟨x⟩ = β.app ⟨x.base⟩) ∧
      (∀ {x y : Grothendieck (deloopedPresheaf H)} (g : x ⟶ y) (z : Z.obj ⟨x.base⟩),
        HEq ((α.naturality g.toLoc).inv.toNatTrans.app z)
          (((L x.base.unop).obj z).map (fixedLabelPullback H g.base.unop ≫
            (changeFixedLabels (𝟙 H) g.base.unop).map
              (fixedLabelLoop H y.base.unop (show H.obj y.base from g.fiber)))).fiber) ∧
      (∀ {U V : Cᵒᵖ} (f : U ⟶ V) (z : Z.obj ⟨U⟩),
        HEq ((α.naturality (H.singleObjSection.toFunctor.map f).toLoc).inv.toNatTrans.app z)
          ((β.naturality f.toLoc).inv.toNatTrans.app z)) ∧
      ∀ (U : C) (t : H.obj (op U)) (z : Z.obj ⟨op U⟩),
        HEq ((α.naturality (Quiver.Hom.toLoc (⟨𝟙 (op U), t⟩ :
            H.singleObjSection.toFunctor.obj (op U) ⟶
              H.singleObjSection.toFunctor.obj (op U)))).inv.toNatTrans.app z)
          (((L U).obj z).map (fixedLabelLoop H U t)).fiber := by
  exact ⟨liftTrans ρ β L hid hres hgrp htop hpull hZ, fun _ => rfl,
    fun g z => liftTrans_label ρ β L hid hres hgrp htop hpull hZ g z,
    fun f z => liftTrans_section ρ β L hid hres hgrp htop hpull hZ f z,
    fun U t z => liftTrans_loop ρ β L hid hres hgrp htop hpull hZ U t z⟩

end HodgeAtoms
