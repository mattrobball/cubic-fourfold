module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

public section

open CategoryTheory Opposite Pseudofunctor
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w w'

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
  {M M₁ M₂ M₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- The naturality of an isomorphism of squares of pseudofunctors, at an object. -/
private theorem modification_app_naturality (k : M ⟶ M₁) (r : M ⟶ M₂) (q : M₁ ⟶ M₀)
    (t : M₂ ⟶ M₀) (ε : k ≫ q ≅ r ≫ t) {a a' : C} (b : a ⟶ a') (w : M.obj ⟨op a'⟩) :
    (ε.hom.as.app ⟨op a⟩).toNatTrans.app ((M.map b.op.toLoc).toFunctor.obj w) ≫
        (t.app ⟨op a⟩).toFunctor.map ((r.naturality b.op.toLoc).hom.toNatTrans.app w) ≫
          (t.naturality b.op.toLoc).hom.toNatTrans.app ((r.app ⟨op a'⟩).toFunctor.obj w) =
      (q.app ⟨op a⟩).toFunctor.map ((k.naturality b.op.toLoc).hom.toNatTrans.app w) ≫
        (q.naturality b.op.toLoc).hom.toNatTrans.app ((k.app ⟨op a'⟩).toFunctor.obj w) ≫
          (M₀.map b.op.toLoc).toFunctor.map ((ε.hom.as.app ⟨op a'⟩).toNatTrans.app w) := by
  have h := congrArg (fun τ => τ.toNatTrans.app w) (ε.hom.as.naturality b.op.toLoc)
  have h' : (ε.hom.as.app ⟨op a⟩).toNatTrans.app ((M.map b.op.toLoc).toFunctor.obj w) ≫ 𝟙 _ ≫
        (t.app ⟨op a⟩).toFunctor.map ((r.naturality b.op.toLoc).hom.toNatTrans.app w) ≫ 𝟙 _ ≫
          (t.naturality b.op.toLoc).hom.toNatTrans.app ((r.app ⟨op a'⟩).toFunctor.obj w) ≫ 𝟙 _ =
      (𝟙 _ ≫ (q.app ⟨op a⟩).toFunctor.map ((k.naturality b.op.toLoc).hom.toNatTrans.app w) ≫ 𝟙 _ ≫
        (q.naturality b.op.toLoc).hom.toNatTrans.app ((k.app ⟨op a'⟩).toFunctor.obj w) ≫ 𝟙 _) ≫
          (M₀.map b.op.toLoc).toFunctor.map ((ε.hom.as.app ⟨op a'⟩).toNatTrans.app w) := h
  simp only [Category.id_comp, Category.comp_id, Category.assoc] at h'
  exact h'

/-- A square of pseudofunctors commuting up to a modification which is a 2-pullback in every
fibre gives a 2-pullback square of total categories, commuting up to a vertical isomorphism. -/
theorem exists_coGrothendieck_pullback (k : M ⟶ M₁) (r : M ⟶ M₂) (q : M₁ ⟶ M₀) (t : M₂ ⟶ M₀)
    (ε : k ≫ q ≅ r ≫ t)
    (full : ∀ (j : C) {x y : M.obj ⟨op j⟩}
      (n : (k.app ⟨op j⟩).toFunctor.obj x ⟶ (k.app ⟨op j⟩).toFunctor.obj y)
      (g : (r.app ⟨op j⟩).toFunctor.obj x ⟶ (r.app ⟨op j⟩).toFunctor.obj y),
      (q.app ⟨op j⟩).toFunctor.map n ≫ (ε.hom.as.app ⟨op j⟩).toNatTrans.app y =
        (ε.hom.as.app ⟨op j⟩).toNatTrans.app x ≫ (t.app ⟨op j⟩).toFunctor.map g →
      ∃! h : x ⟶ y, (k.app ⟨op j⟩).toFunctor.map h = n ∧ (r.app ⟨op j⟩).toFunctor.map h = g)
    (ess : ∀ (j : C) (y : M₁.obj ⟨op j⟩) (c : M₂.obj ⟨op j⟩)
      (ζ : (q.app ⟨op j⟩).toFunctor.obj y ≅ (t.app ⟨op j⟩).toFunctor.obj c),
      ∃ (z : M.obj ⟨op j⟩) (a : y ≅ (k.app ⟨op j⟩).toFunctor.obj z)
        (b : c ≅ (r.app ⟨op j⟩).toFunctor.obj z),
        (q.app ⟨op j⟩).toFunctor.map a.hom ≫ (ε.hom.as.app ⟨op j⟩).toNatTrans.app z =
          ζ.hom ≫ (t.app ⟨op j⟩).toFunctor.map b.hom) :
    ∃ E : CoGrothendieck.map k ⋙ CoGrothendieck.map q ≅
        CoGrothendieck.map r ⋙ CoGrothendieck.map t,
      (∀ x, (CoGrothendieck.forget M₀).map (E.hom.app x) = 𝟙 x.base) ∧
      (∀ {x y : M.CoGrothendieck}
        (n : (CoGrothendieck.map k).obj x ⟶ (CoGrothendieck.map k).obj y)
        (g : (CoGrothendieck.map r).obj x ⟶ (CoGrothendieck.map r).obj y),
        (CoGrothendieck.map q).map n ≫ E.hom.app y = E.hom.app x ≫ (CoGrothendieck.map t).map g →
          ∃! h : x ⟶ y, (CoGrothendieck.map k).map h = n ∧ (CoGrothendieck.map r).map h = g) ∧
      ∀ (y : M₁.CoGrothendieck) (c : M₂.CoGrothendieck)
        (ζ : (CoGrothendieck.map q).obj y ≅ (CoGrothendieck.map t).obj c),
        ∃ (z : M.CoGrothendieck) (a : y ≅ (CoGrothendieck.map k).obj z)
          (b : c ≅ (CoGrothendieck.map r).obj z),
          (CoGrothendieck.map q).map a.hom ≫ E.hom.app z =
            ζ.hom ≫ (CoGrothendieck.map t).map b.hom := by
  let E₀ : CoGrothendieck.map (k ≫ q) ≅ CoGrothendieck.map (r ≫ t) :=
    NatIso.ofComponents (totalModificationComponent ε)
      (fun f => totalModificationComponent_naturality ε f)
  let E : CoGrothendieck.map k ⋙ CoGrothendieck.map q ≅
      CoGrothendieck.map r ⋙ CoGrothendieck.map t :=
    (CoGrothendieck.mapCompIso k q).symm ≪≫ E₀ ≪≫ CoGrothendieck.mapCompIso r t
  have hE : ∀ x : M.CoGrothendieck, E.hom.app x = (CoGrothendieck.ι M₀ x.base).map
      ((ε.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) := fun x => by
    refine Eq.trans ?_ (totalModificationComponent_hom ε x)
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hvert : ∀ x, (CoGrothendieck.forget M₀).map (E.hom.app x) = 𝟙 x.base := fun x => by
    rw [hE]
    rfl
  have faith : ∀ (j : C) {x y : M.obj ⟨op j⟩} (m m' : x ⟶ y),
      (k.app ⟨op j⟩).toFunctor.map m = (k.app ⟨op j⟩).toFunctor.map m' →
      (r.app ⟨op j⟩).toFunctor.map m = (r.app ⟨op j⟩).toFunctor.map m' → m = m' := by
    intro j x y m m' e₁ e₂
    exact (full j _ _ ((ε.hom.as.app ⟨op j⟩).toNatTrans.naturality m')).unique
      ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  refine ⟨E, hvert, fun {x y} n g hsq => ?_, fun y c ζ => ?_⟩
  · obtain ⟨b, φ⟩ := n
    obtain ⟨b', ψ⟩ := g
    have hb : b = b' := by
      have h := congrArg CoGrothendieck.Hom.base hsq
      change b ≫ (E.hom.app y).base = (E.hom.app x).base ≫ b' at h
      have hy : (E.hom.app y).base = 𝟙 y.base := hvert y
      have hx : (E.hom.app x).base = 𝟙 x.base := hvert x
      rw [hy, hx] at h
      exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
    subst hb
    let ik := (Cat.Hom.toNatIso (k.naturality b.op.toLoc)).app y.fiber
    let ir := (Cat.Hom.toNatIso (r.naturality b.op.toLoc)).app y.fiber
    let n₁ := φ ≫ ik.inv
    let g₁ := ψ ≫ ir.inv
    have hn₁ : n₁ ≫ ik.hom = φ :=
      (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) ik.inv_hom_id).trans (Category.comp_id _))
    have hg₁ : g₁ ≫ ir.hom = ψ :=
      (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) ir.inv_hom_id).trans (Category.comp_id _))
    have key : ∀ h : x.fiber ⟶ (M.map b.op.toLoc).toFunctor.obj y.fiber,
        (CoGrothendieck.map k).map (⟨b, h⟩ : x ⟶ y) = ⟨b, φ⟩ ↔
          (k.app ⟨op x.base⟩).toFunctor.map h = n₁ := by
      intro h
      constructor
      · intro e
        have e' : (k.app ⟨op x.base⟩).toFunctor.map h ≫ ik.hom = φ :=
          (CoGrothendieck.Hom.congr e).trans (Category.comp_id _)
        exact (cancel_mono ik.hom).1 (e'.trans hn₁.symm)
      · intro e
        refine CoGrothendieck.Hom.ext _ _ rfl ?_
        refine Eq.trans ?_ (Category.comp_id _).symm
        change (k.app ⟨op x.base⟩).toFunctor.map h ≫ ik.hom = φ
        rw [e]
        exact hn₁
    have key' : ∀ h : x.fiber ⟶ (M.map b.op.toLoc).toFunctor.obj y.fiber,
        (CoGrothendieck.map r).map (⟨b, h⟩ : x ⟶ y) = ⟨b, ψ⟩ ↔
          (r.app ⟨op x.base⟩).toFunctor.map h = g₁ := by
      intro h
      constructor
      · intro e
        have e' : (r.app ⟨op x.base⟩).toFunctor.map h ≫ ir.hom = ψ :=
          (CoGrothendieck.Hom.congr e).trans (Category.comp_id _)
        exact (cancel_mono ir.hom).1 (e'.trans hg₁.symm)
      · intro e
        refine CoGrothendieck.Hom.ext _ _ rfl ?_
        refine Eq.trans ?_ (Category.comp_id _).symm
        change (r.app ⟨op x.base⟩).toFunctor.map h ≫ ir.hom = ψ
        rw [e]
        exact hg₁
    have sq : (q.app ⟨op x.base⟩).toFunctor.map n₁ ≫
          (ε.hom.as.app ⟨op x.base⟩).toNatTrans.app
            ((M.map b.op.toLoc).toFunctor.obj y.fiber) =
        (ε.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
          (t.app ⟨op x.base⟩).toFunctor.map g₁ := by
      let iq := (Cat.Hom.toNatIso (q.naturality b.op.toLoc)).app
        ((k.app ⟨op y.base⟩).toFunctor.obj y.fiber)
      let it := (Cat.Hom.toNatIso (t.naturality b.op.toLoc)).app
        ((r.app ⟨op y.base⟩).toFunctor.obj y.fiber)
      have hmod := modification_app_naturality k r q t ε b y.fiber
      have hL : (CoGrothendieck.map q).map (⟨b, φ⟩ : (CoGrothendieck.map k).obj x ⟶
              (CoGrothendieck.map k).obj y) ≫ E.hom.app y =
          (⟨b, ((q.app ⟨op x.base⟩).toFunctor.map φ ≫ iq.hom) ≫
              (M₀.map b.op.toLoc).toFunctor.map
                ((ε.hom.as.app ⟨op y.base⟩).toNatTrans.app y.fiber)⟩ :
            (CoGrothendieck.map q).obj ((CoGrothendieck.map k).obj x) ⟶
              (CoGrothendieck.map t).obj ((CoGrothendieck.map r).obj y)) := by
        rw [hE y]
        exact comp_ι_map_eq _ _
      have hR : E.hom.app x ≫ (CoGrothendieck.map t).map (⟨b, ψ⟩ : (CoGrothendieck.map r).obj x ⟶
              (CoGrothendieck.map r).obj y) =
          (⟨b, (ε.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
              (t.app ⟨op x.base⟩).toFunctor.map ψ ≫ it.hom⟩ :
            (CoGrothendieck.map q).obj ((CoGrothendieck.map k).obj x) ⟶
              (CoGrothendieck.map t).obj ((CoGrothendieck.map r).obj y)) := by
        rw [hE x]
        exact ι_map_comp_eq _ _
      have hf : ((q.app ⟨op x.base⟩).toFunctor.map φ ≫ iq.hom) ≫
            (M₀.map b.op.toLoc).toFunctor.map
              ((ε.hom.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) =
          (ε.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
            (t.app ⟨op x.base⟩).toFunctor.map ψ ≫ it.hom :=
        (CoGrothendieck.Hom.congr (hL.symm.trans (hsq.trans hR))).trans (Category.comp_id _)
      have eq_q : (q.app ⟨op x.base⟩).toFunctor.map φ =
          (q.app ⟨op x.base⟩).toFunctor.map n₁ ≫ (q.app ⟨op x.base⟩).toFunctor.map ik.hom :=
        (congrArg (q.app ⟨op x.base⟩).toFunctor.map hn₁.symm).trans
          ((q.app ⟨op x.base⟩).toFunctor.map_comp _ _)
      have eq_t : (t.app ⟨op x.base⟩).toFunctor.map ψ =
          (t.app ⟨op x.base⟩).toFunctor.map g₁ ≫ (t.app ⟨op x.base⟩).toFunctor.map ir.hom :=
        (congrArg (t.app ⟨op x.base⟩).toFunctor.map hg₁.symm).trans
          ((t.app ⟨op x.base⟩).toFunctor.map_comp _ _)
      refine (Iso.cancel_iso_hom_right _ _ ((t.app ⟨op x.base⟩).toFunctor.mapIso ir ≪≫ it)).1 ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((q.app ⟨op x.base⟩).toFunctor.map n₁ ≫ ·) hmod).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (fun z => (z ≫ iq.hom) ≫ (M₀.map b.op.toLoc).toFunctor.map
        ((ε.hom.as.app ⟨op y.base⟩).toNatTrans.app y.fiber)) eq_q.symm).trans ?_
      refine hf.trans ?_
      refine (congrArg (fun z => (ε.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫ z ≫ it.hom)
        eq_t).trans ?_
      refine (congrArg ((ε.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫ ·)
        (Category.assoc _ _ _)).trans ?_
      exact (Category.assoc _ _ _).symm
    obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := full x.base n₁ g₁ sq
    refine ⟨⟨b, h⟩, ⟨(key h).2 h₁, (key' h).2 h₂⟩, ?_⟩
    rintro ⟨b'', h'⟩ ⟨e₁, e₂⟩
    have hb'' : b'' = b := congrArg CoGrothendieck.Hom.base e₁
    subst hb''
    obtain rfl := hu h' ⟨(key h').1 e₁, (key' h').1 e₂⟩
    rfl
  · haveI : IsIso ζ.hom.base := ((CoGrothendieck.forget M₀).mapIso ζ).isIso_hom
    haveI : IsIso ζ.hom.fiber := isIso_fiber_of_isIso ζ.hom
    let h : y.base ⟶ c.base := ζ.hom.base
    let it := (Cat.Hom.toNatIso (t.naturality h.op.toLoc)).app c.fiber
    let f₀ := asIso ζ.hom.fiber
    let ζ₀ : (q.app ⟨op y.base⟩).toFunctor.obj y.fiber ≅
        (t.app ⟨op y.base⟩).toFunctor.obj ((M₂.map h.op.toLoc).toFunctor.obj c.fiber) :=
      f₀ ≪≫ it.symm
    obtain ⟨z, a, β, hz⟩ := ess y.base y.fiber _ ζ₀
    let c' : M₂.CoGrothendieck := ⟨y.base, (M₂.map h.op.toLoc).toFunctor.obj c.fiber⟩
    let lift : c' ⟶ c := ⟨h, 𝟙 _⟩
    haveI : IsIso lift.base := inferInstanceAs (IsIso ζ.hom.base)
    haveI : IsIso lift.fiber := inferInstanceAs (IsIso (𝟙 _))
    haveI : IsIso lift :=
      isIso_of_isIso_base_of_isIso_fiber lift inferInstance inferInstance
    let A := (CoGrothendieck.ι M₁ y.base).mapIso a
    let B : c ≅ (CoGrothendieck.map r).obj ⟨y.base, z⟩ :=
      (asIso lift).symm ≪≫ (CoGrothendieck.ι M₂ y.base).mapIso β
    refine ⟨⟨y.base, z⟩, A, B, ?_⟩
    have hζ : (CoGrothendieck.ι M₀ y.base).map ζ₀.hom ≫ (CoGrothendieck.map t).map lift =
        ζ.hom := by
      refine (ι_map_comp_eq _ _).trans ?_
      refine CoGrothendieck.Hom.ext _ _ rfl ?_
      refine Eq.trans ?_ (Category.comp_id _).symm
      change (ζ.hom.fiber ≫ it.inv) ≫ (t.app ⟨op y.base⟩).toFunctor.map (𝟙 _) ≫ it.hom =
        ζ.hom.fiber
      refine (congrArg (fun m => (ζ.hom.fiber ≫ it.inv) ≫ m ≫ it.hom)
        ((t.app ⟨op y.base⟩).toFunctor.map_id _)).trans ?_
      refine (congrArg ((ζ.hom.fiber ≫ it.inv) ≫ ·) (Category.id_comp _)).trans ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (ζ.hom.fiber ≫ ·) it.inv_hom_id).trans (Category.comp_id _))
    have hA : (CoGrothendieck.map q).map A.hom =
        (CoGrothendieck.ι M₀ y.base).map ((q.app ⟨op y.base⟩).toFunctor.map a.hom) :=
      cgMap_ι_map q a.hom
    have hβ : (CoGrothendieck.map t).map ((CoGrothendieck.ι M₂ y.base).map β.hom) =
        (CoGrothendieck.ι M₀ y.base).map ((t.app ⟨op y.base⟩).toFunctor.map β.hom) :=
      cgMap_ι_map t β.hom
    have hB : lift ≫ B.hom = (CoGrothendieck.ι M₂ y.base).map β.hom :=
      (asIso lift).hom_inv_id_assoc _
    have hleft : (CoGrothendieck.map q).map A.hom ≫ E.hom.app ⟨y.base, z⟩ =
        (CoGrothendieck.ι M₀ y.base).map ζ₀.hom ≫
          (CoGrothendieck.ι M₀ y.base).map ((t.app ⟨op y.base⟩).toFunctor.map β.hom) := by
      refine (congrArg₂ (· ≫ ·) hA (hE ⟨y.base, z⟩)).trans ?_
      refine ((CoGrothendieck.ι M₀ y.base).map_comp _ _).symm.trans ?_
      exact (congrArg (CoGrothendieck.ι M₀ y.base).map hz).trans
        ((CoGrothendieck.ι M₀ y.base).map_comp _ _)
    refine hleft.trans ?_
    refine (congrArg ((CoGrothendieck.ι M₀ y.base).map ζ₀.hom ≫ ·) (hβ.symm.trans
      ((congrArg (CoGrothendieck.map t).map hB.symm).trans
        ((CoGrothendieck.map t).map_comp _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (CoGrothendieck.map t).map B.hom) hζ)

/-- The 2-pullback square of total categories, restated for any functors equal to the maps of
total categories and any projection factoring through the base of the total category. -/
theorem exists_coGrothendieck_pullback_of_eq (k : M ⟶ M₁) (r : M ⟶ M₂) (q : M₁ ⟶ M₀)
    (t : M₂ ⟶ M₀) (ε : k ≫ q ≅ r ≫ t)
    (full : ∀ (j : C) {x y : M.obj ⟨op j⟩}
      (n : (k.app ⟨op j⟩).toFunctor.obj x ⟶ (k.app ⟨op j⟩).toFunctor.obj y)
      (g : (r.app ⟨op j⟩).toFunctor.obj x ⟶ (r.app ⟨op j⟩).toFunctor.obj y),
      (q.app ⟨op j⟩).toFunctor.map n ≫ (ε.hom.as.app ⟨op j⟩).toNatTrans.app y =
        (ε.hom.as.app ⟨op j⟩).toNatTrans.app x ≫ (t.app ⟨op j⟩).toFunctor.map g →
      ∃! h : x ⟶ y, (k.app ⟨op j⟩).toFunctor.map h = n ∧ (r.app ⟨op j⟩).toFunctor.map h = g)
    (ess : ∀ (j : C) (y : M₁.obj ⟨op j⟩) (c : M₂.obj ⟨op j⟩)
      (ζ : (q.app ⟨op j⟩).toFunctor.obj y ≅ (t.app ⟨op j⟩).toFunctor.obj c),
      ∃ (z : M.obj ⟨op j⟩) (a : y ≅ (k.app ⟨op j⟩).toFunctor.obj z)
        (b : c ≅ (r.app ⟨op j⟩).toFunctor.obj z),
        (q.app ⟨op j⟩).toFunctor.map a.hom ≫ (ε.hom.as.app ⟨op j⟩).toNatTrans.app z =
          ζ.hom ≫ (t.app ⟨op j⟩).toFunctor.map b.hom)
    {D : Type*} [Category* D] (K : M.CoGrothendieck ⥤ M₁.CoGrothendieck)
    (R : M.CoGrothendieck ⥤ M₂.CoGrothendieck) (Q : M₁.CoGrothendieck ⥤ M₀.CoGrothendieck)
    (T : M₂.CoGrothendieck ⥤ M₀.CoGrothendieck) (L : C ⥤ D) (π : M₀.CoGrothendieck ⥤ D)
    (hK : K = CoGrothendieck.map k) (hR : R = CoGrothendieck.map r)
    (hQ : Q = CoGrothendieck.map q) (hT : T = CoGrothendieck.map t)
    (hπ : π = CoGrothendieck.forget M₀ ⋙ L) :
    ∃ E : K ⋙ Q ≅ R ⋙ T,
      (∀ x, ∃ h, π.map (E.hom.app x) = eqToHom h) ∧
      (∀ {x y : M.CoGrothendieck} (n : K.obj x ⟶ K.obj y) (g : R.obj x ⟶ R.obj y),
        Q.map n ≫ E.hom.app y = E.hom.app x ≫ T.map g →
          ∃! h : x ⟶ y, K.map h = n ∧ R.map h = g) ∧
      ∀ (y : M₁.CoGrothendieck) (c : M₂.CoGrothendieck) (ζ : Q.obj y ≅ T.obj c),
        ∃ (z : M.CoGrothendieck) (a : y ≅ K.obj z) (b : c ≅ R.obj z),
          Q.map a.hom ≫ E.hom.app z = ζ.hom ≫ T.map b.hom := by
  subst K R Q T π
  obtain ⟨E, hvert, tfull, tess⟩ := exists_coGrothendieck_pullback k r q t ε full ess
  refine ⟨E, fun x => ⟨congrArg L.obj ?_, ?_⟩, tfull, tess⟩
  · rfl
  · rw [Functor.comp_map, hvert]
    exact L.map_id _

end HodgeAtoms.Stack
