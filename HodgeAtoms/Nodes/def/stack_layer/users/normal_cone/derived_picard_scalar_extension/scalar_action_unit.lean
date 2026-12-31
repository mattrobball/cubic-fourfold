module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data

public noncomputable section

universe w v u v₁ u₁

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

section ScalarActionUnit

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w})
  (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}) (D : ScalarAction O P)

/-- The inverse restriction comparison at the scalar `1` carries the unit comparison of the
upper fibre to that of the lower fibre, after any morphism. -/
theorem scalarAction_rhoInv_one {c₀ c₁ : C} (γ : c₁ ⟶ c₀) {A x : P.obj ⟨op c₀⟩} (m : A ⟶ x) :
    (D.rho γ 1).inv.app A ≫
      (scalarActionRestr P γ).map ((D.scal c₀ 1).map m ≫ (D.one c₀).hom.app x) =
    (D.scal c₁ (O.map γ.op 1)).map ((scalarActionRestr P γ).map m) ≫
      eqToHom (congrArg (fun a => (D.scal c₁ a).obj ((scalarActionRestr P γ).obj x))
        (map_one (O.map γ.op).hom)) ≫
      (D.one c₁).hom.app ((scalarActionRestr P γ).obj x) := by
  have hn := (D.rho γ 1).inv.naturality m
  simp only [Functor.comp_map] at hn
  rw [Functor.map_comp, ← D.rho_one γ x, ← Category.assoc, ← hn, Category.assoc,
    Iso.inv_hom_id_app_assoc]

private theorem scalarAction_mul_one_of_eq {c : C} (t a : O.obj (op c)) (ha : a = 1)
    (y : P.obj ⟨op c⟩) :
    (D.mul c t a).hom.app y ≫ (D.scal c t).map
      (eqToHom (congrArg (fun b => (D.scal c b).obj y) ha) ≫ (D.one c).hom.app y) =
    eqToHom (congrArg (fun b => (D.scal c b).obj y) (by rw [ha, _root_.mul_one])) := by
  subst ha
  rw [eqToHom_refl, Category.id_comp]
  exact D.mul_one c t y

private theorem scalarAction_left_core {c₀ c₁ : C} (γ : c₁ ⟶ c₀) (t : O.obj (op c₁))
    {A x : P.obj ⟨op c₀⟩} (m : A ⟶ x) {Z : P.obj ⟨op c₁⟩}
    (k : Z ⟶ (scalarActionRestr P γ).obj A) (e : Z = (scalarActionRestr P γ).obj x)
    (hk : k ≫ (scalarActionRestr P γ).map m = eqToHom e) :
    (D.scal c₁ (t * O.map γ.op 1)).map k ≫
      (D.mul c₁ t (O.map γ.op 1)).hom.app ((scalarActionRestr P γ).obj A) ≫
      (D.scal c₁ t).map ((D.rho γ 1).inv.app A) ≫
      (D.scal c₁ t).map ((scalarActionRestr P γ).map
        ((D.scal c₀ 1).map m ≫ (D.one c₀).hom.app x)) =
    eqToHom (congrArg₂ (fun a b => (D.scal c₁ a).obj b)
      (by rw [map_one, _root_.mul_one]) e) := by
  subst e
  have hn := (D.mul c₁ t (O.map γ.op 1)).hom.naturality ((scalarActionRestr P γ).map m)
  simp only [Functor.comp_map] at hn
  rw [← Functor.map_comp, scalarAction_rhoInv_one, Functor.map_comp,
    ← Category.assoc (((D.mul c₁ t _).hom.app _)),
    ← hn, Category.assoc, scalarAction_mul_one_of_eq O P D t _ (map_one (O.map γ.op).hom),
    ← Category.assoc, ← Functor.map_comp, hk, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.id_comp]

private theorem scalarAction_right_core {c : C} (t t' : O.obj (op c)) (ht : t' = t)
    {Z W y V : P.obj ⟨op c⟩} (k : Z ⟶ W) (n : W ⟶ y) (e : Z = y) (hk : k ≫ n = eqToHom e)
    (r : (D.scal c t').obj W ⟶ V) (N : V ⟶ (D.scal c t).obj y)
    (hN : r ≫ N = eqToHom (congrArg (fun a => (D.scal c a).obj W) ht) ≫ (D.scal c t).map n) :
    (D.scal c (1 * t')).map k ≫ (D.mul c 1 t').hom.app W ≫ (D.scal c 1).map r ≫
      (D.scal c 1).map N ≫ (D.one c).hom.app ((D.scal c t).obj y) =
    eqToHom (congrArg₂ (fun a b => (D.scal c a).obj b) (by rw [ht, _root_.one_mul]) e) := by
  subst ht
  subst e
  have h1 := (D.one c).hom.naturality (r ≫ N)
  simp only [Functor.id_map] at h1
  have h2 : ∀ {a b : O.obj (op c)} (h : a = b),
      (D.scal c a).map k ≫ eqToHom (congrArg (fun z => (D.scal c z).obj W) h) =
        eqToHom (congrArg (fun z => (D.scal c z).obj Z) h) ≫ (D.scal c b).map k := by
    intro a b h
    subst h
    simp
  rw [← Functor.map_comp_assoc, h1, ← Category.assoc ((D.mul c 1 t').hom.app W), D.one_mul, hN,
    eqToHom_refl, Category.id_comp, ← Category.assoc, h2 (_root_.one_mul t'), Category.assoc,
    ← Functor.map_comp, hk, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem eqToHom_bracket_left {E : Type*} [Category E] {a b c d e f g : E} (h1 : a = b)
    (p : b ⟶ c) (q : c ⟶ d) (r : d ⟶ e) (s : e ⟶ f) (h2 : b = f) (h3 : f = g)
    (hw : p ≫ q ≫ r ≫ s = eqToHom h2) :
    (eqToHom h1 ≫ p ≫ q ≫ r) ≫ s ≫ eqToHom h3 = eqToHom (h1.trans (h2.trans h3)) := by
  subst h1 h2 h3
  simpa using hw

private theorem eqToHom_bracket_right {E : Type*} [Category E] {a b c d e e' f g : E} (h1 : a = b)
    (p : b ⟶ c) (q : c ⟶ d) (r : d ⟶ e) (s : e ⟶ e') (s' : e' ⟶ f) (h2 : b = f) (h3 : f = g)
    (hw : p ≫ q ≫ r ≫ s ≫ s' = eqToHom h2) :
    (eqToHom h1 ≫ p ≫ q ≫ r) ≫ (s ≫ s') ≫ eqToHom h3 = eqToHom (h1.trans (h2.trans h3)) := by
  subst h1 h2 h3
  simpa using hw

/-- Left unit coherence for the abstract scalar diagram transitions. -/
theorem scalarActionDiagram_left {X Y : scalarActionGroth O} (f : X ⟶ Y) :
    (Cat.Hom.isoMk (scalarActionTcomp O P D (𝟙 X) f)).hom ≫
      Bicategory.whiskerRight (Cat.Hom.isoMk (scalarActionTid O P D X)).hom
        (scalarActionT O P D f).toCatHom ≫
      (Bicategory.leftUnitor (scalarActionT O P D f).toCatHom).hom = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  simp only [scalarActionTid_hom_app, scalarActionTcomp_hom_app, cat_isoMk_hom_app',
    Cat.leftUnitor_hom_app, Cat.whiskerRight_app, Cat.Hom₂.comp_app, Cat.eqToHom_app,
    Functor.comp_obj, Functor.toCatHom_toFunctor,
    Category.comp_id, Category.id_comp]
  have key := scalarAction_left_core O P D f.base.unop f.fiber
    (A := (scalarActionRestr P (𝟙 X.base.unop)).obj x) (x := x)
    ((P.mapId ⟨op X.base.unop⟩).hom.toNatTrans.app x)
    ((P.mapComp (𝟙 X.base.unop).op.toLoc f.base.unop.op.toLoc).hom.toNatTrans.app x)
    (congrArg (fun a => (scalarActionRestr P a).obj x) (Category.comp_id f.base.unop))
    (scalarActionRestr_left_unit f.base.unop x)
  exact eqToHom_bracket_left _ _ _ _ _ _ _ key

/-- Right unit coherence for the abstract scalar diagram transitions. -/
theorem scalarActionDiagram_right {X Y : scalarActionGroth O} (f : X ⟶ Y) :
    (Cat.Hom.isoMk (scalarActionTcomp O P D f (𝟙 Y))).hom ≫
      Bicategory.whiskerLeft (scalarActionT O P D f).toCatHom
        (Cat.Hom.isoMk (scalarActionTid O P D Y)).hom ≫
      (Bicategory.rightUnitor (scalarActionT O P D f).toCatHom).hom = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  simp only [scalarActionTid_hom_app, scalarActionTcomp_hom_app, cat_isoMk_hom_app',
    Cat.rightUnitor_hom_app, Cat.whiskerLeft_app, Cat.Hom₂.comp_app, Cat.eqToHom_app,
    Functor.comp_obj, Functor.toCatHom_toFunctor,
    Category.comp_id, Category.id_comp]
  have hr := D.rho_id Y.base.unop f.fiber ((scalarActionRestr P f.base.unop).obj x)
  have key := scalarAction_right_core O P D f.fiber (O.map (𝟙 Y.base.unop).op f.fiber)
    (O.map_id_apply _ _)
    (y := (scalarActionRestr P f.base.unop).obj x)
    ((P.mapComp f.base.unop.op.toLoc (𝟙 Y.base.unop).op.toLoc).hom.toNatTrans.app x)
    ((P.mapId ⟨op Y.base.unop⟩).hom.toNatTrans.app ((scalarActionRestr P f.base.unop).obj x))
    (congrArg (fun a => (scalarActionRestr P a).obj x) (Category.id_comp f.base.unop))
    (scalarActionRestr_right_unit f.base.unop x)
    ((D.rho (𝟙 Y.base.unop) f.fiber).inv.app ((scalarActionRestr P f.base.unop).obj x))
    ((P.mapId ⟨op Y.base.unop⟩).hom.toNatTrans.app
      ((D.scal Y.base.unop f.fiber).obj ((scalarActionRestr P f.base.unop).obj x)))
    (by rw [← hr, Iso.inv_hom_id_app_assoc])
  exact eqToHom_bracket_right _ _ _ _ _ _ _ _ key

end ScalarActionUnit

end HodgeAtoms.Stack
