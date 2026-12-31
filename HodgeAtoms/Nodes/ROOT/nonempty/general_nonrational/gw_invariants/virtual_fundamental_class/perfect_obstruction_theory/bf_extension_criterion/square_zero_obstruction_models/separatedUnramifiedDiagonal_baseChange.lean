module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import StacksFrontier.CategoryTheory.TwoFibreProduct.DiagonalBaseChange
import StacksFrontier.CategoryTheory.TwoFibreProduct.InducedFunctor
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonProjections
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
universe v₁ v₂ v₃ u₁ u₂ u₃

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map `(X ×_S W) ×_W (X ×_S W) ⟶ X ×_S X` induced by the first projection
on both factors, with its two projection identifications and compatibility. -/
private theorem diagonalBaseChangeMapExists {X S W : SchPseudofunctor.{u}}
    (p : X.StrongTrans S) (h : W.StrongTrans S) :
    ∃ (φ : TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} p p)
      (e₁ : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h)
      (e₂ : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h),
      ∀ (b : Scheme.{u}ᵒᵖ)
        (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)).obj ⟨b⟩),
        (p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
          (z.fst.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map z.iso.hom ≫ z.snd.iso.inv) =
        ((φ.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
          (p.app ⟨b⟩).toFunctor.map ((e₂.hom.as.app ⟨b⟩).toNatTrans.app z) := by
  let q := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h
  let π₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h
  let θ : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≫ π₁) ≫ p) ≅
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≫ π₁) ≫ p) :=
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (twoFibreProductComm p h) ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm q q) h ≪≫
      (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (twoFibreProductComm p h).symm ≪≫
      (α_ _ _ _).symm
  obtain ⟨φ, e₁, e₂, hcompat⟩ :=
    (twoFibreProduct_universal.{u, u + 1} p p (TauCeti.Stack.twoFiberProduct q q)).1 _ _ θ
  refine ⟨φ, e₁, e₂, fun b z => ?_⟩
  have hpt := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z) hcompat
  simp [θ, twoFibreProductComm, TauCeti.Stack.twoFiberProduct.fst,
    TauCeti.Stack.twoFiberProduct.snd] at hpt
  exact hpt

/-- For objects `a` and `b` of a categorical pullback and a fixed isomorphism `d` of their
second components, isomorphisms `a ≅ b` whose second component is `d` correspond to
isomorphisms of first components compatible with `d` over the comparison isomorphisms. -/
private theorem categoricalPullback_isoEquiv_fixedSnd
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    {F : A ⥤ C} {G : B ⥤ C}
    {a b : CategoryTheory.Limits.CategoricalPullback F G}
    (d : a.snd ≅ b.snd) :
    Nonempty (∃ E : { e : a ≅ b // e.hom.snd = d.hom } ≃
        { i : a.fst ≅ b.fst //
          F.map i.hom = a.iso.hom ≫ G.map d.hom ≫ b.iso.inv },
      ∀ x : { e : a ≅ b // e.hom.snd = d.hom }, (E x).1.hom = x.1.hom.fst) := by
  have hw_of : ∀ y : { i : a.fst ≅ b.fst //
        F.map i.hom = a.iso.hom ≫ G.map d.hom ≫ b.iso.inv },
      F.map y.1.hom ≫ b.iso.hom = a.iso.hom ≫ G.map d.hom := by
    intro y
    calc F.map y.1.hom ≫ b.iso.hom
        = (a.iso.hom ≫ G.map d.hom ≫ b.iso.inv) ≫ b.iso.hom := by rw [y.2]
      _ = a.iso.hom ≫ G.map d.hom := by simp [Category.assoc]
  have hcond : ∀ x : { e : a ≅ b // e.hom.snd = d.hom },
      F.map ((CategoryTheory.Limits.CategoricalPullback.π₁ F G).mapIso x.1).hom =
        a.iso.hom ≫ G.map d.hom ≫ b.iso.inv := by
    intro x
    have hw := x.1.hom.w
    rw [x.2] at hw
    simp only [CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Limits.CategoricalPullback.π₁_map]
    calc F.map x.1.hom.fst
        = (F.map x.1.hom.fst ≫ b.iso.hom) ≫ b.iso.inv := by
          simp [Category.assoc]
      _ = a.iso.hom ≫ G.map d.hom ≫ b.iso.inv := by
          rw [hw, Category.assoc]
  refine ⟨⟨⟨fun x => ⟨(CategoryTheory.Limits.CategoricalPullback.π₁ F G).mapIso x.1,
      hcond x⟩,
    fun y => ⟨CategoryTheory.Limits.CategoricalPullback.mkIso y.1 d (hw_of y), by
      simp [CategoryTheory.Limits.CategoricalPullback.mkIso_hom_snd]⟩, ?_, ?_⟩,
    fun x => ?_⟩⟩
  · intro x
    apply Subtype.ext
    apply Iso.ext
    refine CategoryTheory.Limits.CategoricalPullback.hom_ext ?_ ?_
    · exact (CategoryTheory.Limits.CategoricalPullback.mkIso_hom_fst
        ((CategoryTheory.Limits.CategoricalPullback.π₁ F G).mapIso x.1) d
        (hw_of ⟨(CategoryTheory.Limits.CategoricalPullback.π₁ F G).mapIso x.1,
          hcond x⟩)).trans
        (by simp only [CategoryTheory.Functor.mapIso_hom,
          CategoryTheory.Limits.CategoricalPullback.π₁_map])
    · exact (CategoryTheory.Limits.CategoricalPullback.mkIso_hom_snd
        ((CategoryTheory.Limits.CategoricalPullback.π₁ F G).mapIso x.1) d
        (hw_of ⟨(CategoryTheory.Limits.CategoricalPullback.π₁ F G).mapIso x.1,
          hcond x⟩)).trans x.2.symm
  · intro y
    apply Subtype.ext
    apply Iso.ext
    simp
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- K: the β-compatibility identity over S, transported along φ. -/
private theorem diagonalBaseChange_betaCompat {X S W : SchPseudofunctor.{u}}
    (p : X.StrongTrans S) (h : W.StrongTrans S)
    {φ : TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} p p}
    {e₁ : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h}
    {e₂ : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h}
    (hcompat : ∀ (b : Scheme.{u}ᵒᵖ)
        (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)).obj ⟨b⟩),
        (p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
          (z.fst.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map z.iso.hom ≫ z.snd.iso.inv) =
        ((φ.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
          (p.app ⟨b⟩).toFunctor.map ((e₂.hom.as.app ⟨b⟩).toNatTrans.app z))
    {eA : relativeStackDiagonal.{u, u + 1} p ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅ 𝟙 X}
    {eB : relativeStackDiagonal.{u, u + 1} p ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅ 𝟙 X}
    (hΔcompat : eA.hom ▷ p =
      (α_ (relativeStackDiagonal.{u, u + 1} p)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p).hom ≫
        (relativeStackDiagonal.{u, u + 1} p) ◁ (twoFibreProductComm.{u, u + 1} p p).hom ≫
        (α_ (relativeStackDiagonal.{u, u + 1} p)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).inv ≫ eB.hom ▷ p)
    {b : Scheme.{u}ᵒᵖ} {x : X.obj ⟨b⟩}
    {z : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)).obj ⟨b⟩}
    (β : ((relativeStackDiagonal.{u, u + 1} p).app ⟨b⟩).toFunctor.obj x ≅
      (φ.app ⟨b⟩).toFunctor.obj z) :
    (p.app ⟨b⟩).toFunctor.map
        ((eB.inv.as.app ⟨b⟩).toNatTrans.app x ≫ β.hom.snd ≫
          (e₂.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
        z.snd.iso.hom =
      (p.app ⟨b⟩).toFunctor.map
          ((eA.inv.as.app ⟨b⟩).toNatTrans.app x ≫ β.hom.fst ≫
            (e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
        z.fst.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map z.iso.hom := by
  let eA_iso : ∀ W : Scheme.{u}ᵒᵖ,
      ((relativeStackDiagonal.{u, u + 1} p ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p).app ⟨W⟩ ≅
        Pseudofunctor.StrongTrans.app (𝟙 X) ⟨W⟩) := fun W =>
    { hom := eA.hom.as.app ⟨W⟩
      inv := eA.inv.as.app ⟨W⟩
      hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) eA.hom_inv_id
      inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) eA.inv_hom_id }
  let eB_iso : ∀ W : Scheme.{u}ᵒᵖ,
      ((relativeStackDiagonal.{u, u + 1} p ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p).app ⟨W⟩ ≅
        Pseudofunctor.StrongTrans.app (𝟙 X) ⟨W⟩) := fun W =>
    { hom := eB.hom.as.app ⟨W⟩
      inv := eB.inv.as.app ⟨W⟩
      hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) eB.hom_inv_id
      inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) eB.inv_hom_id }
  have hΔ : (p.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app x) =
      (((relativeStackDiagonal.{u, u + 1} p).app ⟨b⟩).toFunctor.obj x).iso.hom ≫
        (p.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app x) := by
    have hh := congrArg
      (fun (η : ((relativeStackDiagonal.{u, u + 1} p ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) ≫ p ⟶ 𝟙 X ≫ p)) =>
        (η.as.app ⟨b⟩).toNatTrans.app x) hΔcompat
    change (p.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app x) =
      𝟙 _ ≫ (((relativeStackDiagonal.{u, u + 1} p).app ⟨b⟩).toFunctor.obj x).iso.hom ≫
        𝟙 _ ≫ (p.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app x) at hh
    simpa only [Category.id_comp] using hh
  have hAiAh : (p.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
      (p.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app x) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp,
      Cat.Hom.inv_hom_id_toNatTrans_app (eA_iso b) x]
    exact CategoryTheory.Functor.map_id _ _
  have hBhBi : (p.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
      (p.app ⟨b⟩).toFunctor.map ((eB.inv.as.app ⟨b⟩).toNatTrans.app x) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp,
      Cat.Hom.hom_inv_id_toNatTrans_app (eB_iso b) x]
    exact CategoryTheory.Functor.map_id _ _
  have hβw : (p.app ⟨b⟩).toFunctor.map β.hom.fst ≫
        ((φ.app ⟨b⟩).toFunctor.obj z).iso.hom =
      (((relativeStackDiagonal.{u, u + 1} p).app ⟨b⟩).toFunctor.obj x).iso.hom ≫
        (p.app ⟨b⟩).toFunctor.map β.hom.snd := β.hom.w
  have haux : ∀ {C : Type (u + 1)} [Category.{u} C]
      {o1 o2 o3 o4 o5 o6 o7 o8 o9 : C}
      (Ai : o1 ⟶ o2) (Ah : o2 ⟶ o1) (Δiso : o2 ⟶ o3) (Bh : o3 ⟶ o1) (Bi : o1 ⟶ o3)
      (βf : o2 ⟶ o4) (φiso : o4 ⟶ o5) (βs : o3 ⟶ o5) (E1 : o4 ⟶ o6) (E2 : o5 ⟶ o9)
      (zfst : o6 ⟶ o7) (hz : o7 ⟶ o8) (zsndinv : o8 ⟶ o9) (zsnd : o9 ⟶ o8),
      Ai ≫ Ah = 𝟙 o1 → Bh ≫ Bi = 𝟙 o3 → Ah = Δiso ≫ Bh →
      βf ≫ φiso = Δiso ≫ βs →
      E1 ≫ zfst ≫ hz ≫ zsndinv = φiso ≫ E2 →
      zsndinv ≫ zsnd = 𝟙 o8 →
      Ai ≫ βf ≫ E1 ≫ zfst ≫ hz = Bi ≫ βs ≫ E2 ≫ zsnd := by
    intro C _ o1 o2 o3 o4 o5 o6 o7 o8 o9 Ai Ah Δiso Bh Bi βf φiso βs E1 E2 zfst hz
      zsndinv zsnd hAiAh hBhBi hΔ hβw hφ hzsnd
    have hΔiso : Δiso = Ah ≫ Bi := by
      calc Δiso = Δiso ≫ 𝟙 o3 := (Category.comp_id _).symm
        _ = Δiso ≫ (Bh ≫ Bi) := by rw [hBhBi]
        _ = (Δiso ≫ Bh) ≫ Bi := by rw [Category.assoc]
        _ = Ah ≫ Bi := by rw [← hΔ]
    calc Ai ≫ βf ≫ E1 ≫ zfst ≫ hz
        = (Ai ≫ βf ≫ E1 ≫ zfst ≫ hz) ≫ (zsndinv ≫ zsnd) := by
          rw [hzsnd, Category.comp_id]
      _ = Ai ≫ βf ≫ ((E1 ≫ zfst ≫ hz ≫ zsndinv) ≫ zsnd) := by
          simp only [Category.assoc]
      _ = Ai ≫ βf ≫ ((φiso ≫ E2) ≫ zsnd) := by rw [hφ]
      _ = Ai ≫ (βf ≫ φiso) ≫ E2 ≫ zsnd := by simp only [Category.assoc]
      _ = Ai ≫ Δiso ≫ βs ≫ E2 ≫ zsnd := by rw [hβw]; simp only [Category.assoc]
      _ = Ai ≫ Ah ≫ Bi ≫ βs ≫ E2 ≫ zsnd := by simp only [hΔiso, Category.assoc]
      _ = (Ai ≫ Ah) ≫ Bi ≫ βs ≫ E2 ≫ zsnd := by simp only [Category.assoc]
      _ = Bi ≫ βs ≫ E2 ≫ zsnd := by rw [hAiAh, Category.id_comp]
  have hmain := haux
    ((p.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app x))
    ((p.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app x))
    (((relativeStackDiagonal.{u, u + 1} p).app ⟨b⟩).toFunctor.obj x).iso.hom
    ((p.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app x))
    ((p.app ⟨b⟩).toFunctor.map ((eB.inv.as.app ⟨b⟩).toNatTrans.app x))
    ((p.app ⟨b⟩).toFunctor.map β.hom.fst)
    (((φ.app ⟨b⟩).toFunctor.obj z).iso.hom)
    ((p.app ⟨b⟩).toFunctor.map β.hom.snd)
    ((p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z))
    ((p.app ⟨b⟩).toFunctor.map ((e₂.hom.as.app ⟨b⟩).toNatTrans.app z))
    z.fst.iso.hom ((h.app ⟨b⟩).toFunctor.map z.iso.hom) z.snd.iso.inv z.snd.iso.hom
    hAiAh hBhBi hΔ hβw (hcompat b z) (Iso.inv_hom_id z.snd.iso)
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hmain ⊢
  exact hmain.symm

set_option backward.isDefEq.respectTransparency false in
/-- Essential surjectivity on one fibre: from `β : Δp(x) ≅ φ(z)`, build `y` over `b`
with first leg `x` and second leg `z.fst.snd`, and an isomorphism `Δq(y) ≅ z`. -/
private theorem diagonalBaseChange_fiberLift
    {X S W : SchPseudofunctor.{u}}
    (p : X.StrongTrans S) (h : W.StrongTrans S)
    {φ : TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} p p}
    {e₁ : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h}
    {e₂ : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h}
    (hcompat : ∀ (b : Scheme.{u}ᵒᵖ)
        (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)).obj ⟨b⟩),
        (p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
          (z.fst.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map z.iso.hom ≫ z.snd.iso.inv) =
        ((φ.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
          (p.app ⟨b⟩).toFunctor.map ((e₂.hom.as.app ⟨b⟩).toNatTrans.app z))
    {eA : relativeStackDiagonal.{u, u + 1} p ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅ 𝟙 X}
    {eB : relativeStackDiagonal.{u, u + 1} p ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅ 𝟙 X}
    (hΔcompat : eA.hom ▷ p =
      (α_ (relativeStackDiagonal.{u, u + 1} p)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p).hom ≫
        (relativeStackDiagonal.{u, u + 1} p) ◁ (twoFibreProductComm.{u, u + 1} p p).hom ≫
        (α_ (relativeStackDiagonal.{u, u + 1} p)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).inv ≫ eB.hom ▷ p)
    {b : Scheme.{u}ᵒᵖ} {x : X.obj ⟨b⟩}
    {z : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)).obj ⟨b⟩}
    (β : ((relativeStackDiagonal.{u, u + 1} p).app ⟨b⟩).toFunctor.obj x ≅
      (φ.app ⟨b⟩).toFunctor.obj z) :
    ∃ (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p h).obj ⟨b⟩)
      (_α : ((relativeStackDiagonal.{u, u + 1}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)).app ⟨b⟩).toFunctor.obj y ≅ z),
      y.fst = x ∧ y.snd = z.fst.snd := by
  let q := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h
  let Y := TauCeti.Stack.twoFiberProduct.{u + 1, u} p h
  let dp := relativeStackDiagonal.{u, u + 1} p
  let dq := relativeStackDiagonal.{u, u + 1} q
  let β1hom := (eA.inv.as.app ⟨b⟩).toNatTrans.app x ≫ β.hom.fst ≫
      (e₁.hom.as.app ⟨b⟩).toNatTrans.app z
  let β2hom := (eB.inv.as.app ⟨b⟩).toNatTrans.app x ≫ β.hom.snd ≫
      (e₂.hom.as.app ⟨b⟩).toNatTrans.app z
  let eA_iso : ∀ W : Scheme.{u}ᵒᵖ,
      ((dp ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p).app ⟨W⟩ ≅
        Pseudofunctor.StrongTrans.app (𝟙 X) ⟨W⟩) := fun W =>
    { hom := eA.hom.as.app ⟨W⟩
      inv := eA.inv.as.app ⟨W⟩
      hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) eA.hom_inv_id
      inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) eA.inv_hom_id }
  let eB_iso : ∀ W : Scheme.{u}ᵒᵖ,
      ((dp ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p).app ⟨W⟩ ≅
        Pseudofunctor.StrongTrans.app (𝟙 X) ⟨W⟩) := fun W =>
    { hom := eB.hom.as.app ⟨W⟩
      inv := eB.inv.as.app ⟨W⟩
      hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) eB.hom_inv_id
      inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) eB.inv_hom_id }
  let e1_iso : ∀ W : Scheme.{u}ᵒᵖ,
      ((φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p).app ⟨W⟩ ≅
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h).app ⟨W⟩)) := fun W =>
    { hom := e₁.hom.as.app ⟨W⟩
      inv := e₁.inv.as.app ⟨W⟩
      hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) e₁.hom_inv_id
      inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) e₁.inv_hom_id }
  let e2_iso : ∀ W : Scheme.{u}ᵒᵖ,
      ((φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p).app ⟨W⟩ ≅
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h).app ⟨W⟩)) := fun W =>
    { hom := e₂.hom.as.app ⟨W⟩
      inv := e₂.inv.as.app ⟨W⟩
      hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) e₂.hom_inv_id
      inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) e₂.inv_hom_id }
  let eAcomp : x ≅ ((dp.app ⟨b⟩).toFunctor.obj x).fst :=
    { hom := (eA.inv.as.app ⟨b⟩).toNatTrans.app x
      inv := (eA.hom.as.app ⟨b⟩).toNatTrans.app x
      hom_inv_id := Cat.Hom.inv_hom_id_toNatTrans_app (eA_iso b) x
      inv_hom_id := Cat.Hom.hom_inv_id_toNatTrans_app (eA_iso b) x }
  let eBcomp : x ≅ ((dp.app ⟨b⟩).toFunctor.obj x).snd :=
    { hom := (eB.inv.as.app ⟨b⟩).toNatTrans.app x
      inv := (eB.hom.as.app ⟨b⟩).toNatTrans.app x
      hom_inv_id := Cat.Hom.inv_hom_id_toNatTrans_app (eB_iso b) x
      inv_hom_id := Cat.Hom.hom_inv_id_toNatTrans_app (eB_iso b) x }
  let e1comp : ((φ.app ⟨b⟩).toFunctor.obj z).fst ≅ z.fst.fst :=
    { hom := (e₁.hom.as.app ⟨b⟩).toNatTrans.app z
      inv := (e₁.inv.as.app ⟨b⟩).toNatTrans.app z
      hom_inv_id := Cat.Hom.hom_inv_id_toNatTrans_app (e1_iso b) z
      inv_hom_id := Cat.Hom.inv_hom_id_toNatTrans_app (e1_iso b) z }
  let e2comp : ((φ.app ⟨b⟩).toFunctor.obj z).snd ≅ z.snd.fst :=
    { hom := (e₂.hom.as.app ⟨b⟩).toNatTrans.app z
      inv := (e₂.inv.as.app ⟨b⟩).toNatTrans.app z
      hom_inv_id := Cat.Hom.hom_inv_id_toNatTrans_app (e2_iso b) z
      inv_hom_id := Cat.Hom.inv_hom_id_toNatTrans_app (e2_iso b) z }
  let βfst := (CategoricalPullback.π₁ ((p.app ⟨b⟩).toFunctor) ((p.app ⟨b⟩).toFunctor)).mapIso β
  let βsnd := (CategoricalPullback.π₂ ((p.app ⟨b⟩).toFunctor) ((p.app ⟨b⟩).toFunctor)).mapIso β
  have hβfst : βfst.hom = β.hom.fst := by
    rw [CategoryTheory.Functor.mapIso_hom, CategoricalPullback.π₁_map]
  have hβsnd : βsnd.hom = β.hom.snd := by
    rw [CategoryTheory.Functor.mapIso_hom, CategoricalPullback.π₂_map]
  let β1iso : x ≅ z.fst.fst := eAcomp ≪≫ βfst ≪≫ e1comp
  let β2iso : x ≅ z.snd.fst := eBcomp ≪≫ βsnd ≪≫ e2comp
  have hβ1hom : β1iso.hom = β1hom := by
    change (eAcomp ≪≫ βfst ≪≫ e1comp).hom = _
    rw [Iso.trans_hom, Iso.trans_hom, hβfst]
  have hβ2hom : β2iso.hom = β2hom := by
    change (eBcomp ≪≫ βsnd ≪≫ e2comp).hom = _
    rw [Iso.trans_hom, Iso.trans_hom, hβsnd]
  let yiso := (p.app ⟨b⟩).toFunctor.mapIso β1iso ≪≫ z.fst.iso
  let y : Y.obj ⟨b⟩ := { fst := x, snd := z.fst.snd, iso := yiso }
  have hyfst : y.fst = x := rfl
  have hysnd : y.snd = z.fst.snd := rfl
  have hwfst : (p.app ⟨b⟩).toFunctor.map β1iso.hom ≫ z.fst.iso.hom =
      yiso.hom ≫ (h.app ⟨b⟩).toFunctor.map (𝟙 z.fst.snd) := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  let γfst : y ≅ z.fst := CategoricalPullback.mkIso β1iso (Iso.refl _) hwfst
  have hK := diagonalBaseChange_betaCompat p h hcompat hΔcompat β
  have hwsnd : (p.app ⟨b⟩).toFunctor.map β2iso.hom ≫ z.snd.iso.hom =
      yiso.hom ≫ (h.app ⟨b⟩).toFunctor.map z.iso.hom := by
    rw [hβ2hom]
    have hy : yiso.hom = (p.app ⟨b⟩).toFunctor.map β1hom ≫ z.fst.iso.hom := by
      rw [← hβ1hom]
      rfl
    rw [hy]
    simpa only [Category.assoc] using hK
  let γsnd : y ≅ z.snd := CategoricalPullback.mkIso β2iso z.iso hwsnd
  obtain ⟨eAq, eBq, hcohq⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} q q Y).1 (𝟙 Y) (𝟙 Y) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at hcohq
  have hqΔ : (q.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y) =
      ((dq.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
        (q.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y) := by
    have hh := congrArg
      (fun (η : ((dq ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q) ≫ q ⟶ 𝟙 Y ≫ q)) =>
        (η.as.app ⟨b⟩).toNatTrans.app y) hcohq
    change (q.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y) =
      𝟙 _ ≫ ((dq.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
        𝟙 _ ≫ (q.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y) at hh
    simpa only [Category.id_comp] using hh
  let eAq_fun : ∀ W : Scheme.{u}ᵒᵖ,
      ((dq ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q).app ⟨W⟩ ≅
        Pseudofunctor.StrongTrans.app (𝟙 Y) ⟨W⟩) := fun W =>
    { hom := eAq.hom.as.app ⟨W⟩
      inv := eAq.inv.as.app ⟨W⟩
      hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) eAq.hom_inv_id
      inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) eAq.inv_hom_id }
  let eBq_fun : ∀ W : Scheme.{u}ᵒᵖ,
      ((dq ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q).app ⟨W⟩ ≅
        Pseudofunctor.StrongTrans.app (𝟙 Y) ⟨W⟩) := fun W =>
    { hom := eBq.hom.as.app ⟨W⟩
      inv := eBq.inv.as.app ⟨W⟩
      hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) eBq.hom_inv_id
      inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) eBq.inv_hom_id }
  let eAq_y : ((dq.app ⟨b⟩).toFunctor.obj y).fst ≅ y :=
    { hom := (eAq.hom.as.app ⟨b⟩).toNatTrans.app y
      inv := (eAq.inv.as.app ⟨b⟩).toNatTrans.app y
      hom_inv_id := Cat.Hom.hom_inv_id_toNatTrans_app (eAq_fun b) y
      inv_hom_id := Cat.Hom.inv_hom_id_toNatTrans_app (eAq_fun b) y }
  let eBq_y : ((dq.app ⟨b⟩).toFunctor.obj y).snd ≅ y :=
    { hom := (eBq.hom.as.app ⟨b⟩).toNatTrans.app y
      inv := (eBq.inv.as.app ⟨b⟩).toNatTrans.app y
      hom_inv_id := Cat.Hom.hom_inv_id_toNatTrans_app (eBq_fun b) y
      inv_hom_id := Cat.Hom.inv_hom_id_toNatTrans_app (eBq_fun b) y }
  have hγfst_snd : (q.app ⟨b⟩).toFunctor.map γfst.hom = 𝟙 z.fst.snd := by
    change (CategoricalPullback.π₂ ((p.app ⟨b⟩).toFunctor) ((h.app ⟨b⟩).toFunctor)).map γfst.hom = _
    rw [CategoricalPullback.π₂_map]
    rfl
  have hγsnd_snd : (q.app ⟨b⟩).toFunctor.map γsnd.hom = z.iso.hom := by
    change (CategoricalPullback.π₂ ((p.app ⟨b⟩).toFunctor) ((h.app ⟨b⟩).toFunctor)).map γsnd.hom = _
    rw [CategoricalPullback.π₂_map]
    rfl
  have hwα : (q.app ⟨b⟩).toFunctor.map (eAq_y.hom ≫ γfst.hom) ≫ z.iso.hom =
      ((dq.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
        (q.app ⟨b⟩).toFunctor.map (eBq_y.hom ≫ γsnd.hom) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hqΔ,
      hγfst_snd, hγsnd_snd]
    erw [Category.comp_id, Category.assoc]
  exact ⟨y, CategoricalPullback.mkIso (eAq_y ≪≫ γfst) (eBq_y ≪≫ γsnd) hwα, hyfst, hysnd⟩

/-- On one fibre, the composite of the second projection of the pullback of `D` and `U` with
the first projection is an equivalence, once `D` and `U` are identified with the relative
diagonal and the induced diagonal functor. -/
private theorem diagonalBaseChange_sndFst_isEquivalence
    {A B C : Type*} [Category A] [Category B] [Category C]
    (p : A ⥤ B) (h : C ⥤ B)
    {D : A ⥤ CategoricalPullback p p}
    {U : CategoricalPullback (CategoricalPullback.π₂ p h) (CategoricalPullback.π₂ p h) ⥤
      CategoricalPullback p p}
    (αp : D ≅ Stacks.CategoryTheory.Limits.CategoricalPullback.relativeDiagonal p)
    (β : U ≅ Stacks.CategoryTheory.Limits.CategoricalPullback.mapDiag p h) :
    (CategoricalPullback.π₂ D U ⋙ CategoricalPullback.π₁
      (CategoricalPullback.π₂ p h) (CategoricalPullback.π₂ p h)).IsEquivalence := by
  let F := Stacks.CategoryTheory.Limits.CategoricalPullback.relativeDiagonal p
  let G := Stacks.CategoryTheory.Limits.CategoricalPullback.mapDiag p h
  let a := Functor.leftUnitor G ≪≫ β.symm ≪≫ (Functor.rightUnitor U).symm
  let c := Functor.rightUnitor D ≪≫ αp ≪≫ (Functor.leftUnitor F).symm
  let T := Stacks.CategoryTheory.Limits.CategoricalPullback.map D U (𝟭 A) (𝟭 _) (𝟭 _) F G a c
  haveI : T.IsEquivalence :=
    Stacks.CategoryTheory.induced_isEquivalence_of_isEquivalence (𝟭 A) (𝟭 _) (𝟭 _) a c
  haveI : (Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalComparison p h).IsEquivalence :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_baseChangeDiagonalComparison p h
  haveI : ((Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalComparison p h) ⋙
      (Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalInverse p h)).IsEquivalence := by
    rw [Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalComparison_comp_inverse]
    infer_instance
  haveI : (Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalInverse p h).IsEquivalence :=
    Functor.isEquivalence_of_comp_left (Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalComparison p h)
      (Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalInverse p h)
  have hTI : (T ⋙ Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalInverse p h).IsEquivalence := by
    infer_instance
  have h2 : T ⋙ CategoricalPullback.π₂ F G =
      CategoricalPullback.π₂ D U ⋙ (𝟭 _) :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.map_comp_π₂ D U (𝟭 A) (𝟭 _) (𝟭 _) F G a c
  have hTIeq : T ⋙ Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalInverse p h =
      CategoricalPullback.π₂ D U ⋙ CategoricalPullback.π₁
        (CategoricalPullback.π₂ p h) (CategoricalPullback.π₂ p h) := by
    calc T ⋙ Stacks.CategoryTheory.Limits.CategoricalPullback.baseChangeDiagonalInverse p h
        = (T ⋙ CategoricalPullback.π₂ F G) ⋙ CategoricalPullback.π₁
            (CategoricalPullback.π₂ p h) (CategoricalPullback.π₂ p h) := rfl
      _ = (CategoricalPullback.π₂ D U ⋙ (𝟭 _)) ⋙ CategoricalPullback.π₁
            (CategoricalPullback.π₂ p h) (CategoricalPullback.π₂ p h) := by rw [h2]
      _ = CategoricalPullback.π₂ D U ⋙ CategoricalPullback.π₁
            (CategoricalPullback.π₂ p h) (CategoricalPullback.π₂ p h) := rfl
  rw [← hTIeq]
  exact hTI

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal of the base-changed morphism composed with the induced map on fibre
products is isomorphic to the first projection composed with the original diagonal, once
the induced map is given with its two projection identifications and compatibility. -/
private theorem diagonalBaseChange_diagCompIsoExists
    {X S W : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X S) (h : StackInGroupoids.Hom W S)
    {φ : TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} p p}
    {e₁ : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h}
    {e₂ : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h}
    (hφcompat : ∀ (b : Scheme.{u}ᵒᵖ)
        (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h)).obj ⟨b⟩),
        (p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
          (z.fst.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map z.iso.hom ≫ z.snd.iso.inv) =
        ((φ.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
          (p.app ⟨b⟩).toFunctor.map ((e₂.hom.as.app ⟨b⟩).toNatTrans.app z)) :
    Nonempty (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u})
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h) ≫ φ ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h ≫
        relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p) := by
  let π₁ : (twoFibreProductStack p h).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h
  let q' : (twoFibreProductStack p h).toSchPseudofunctor ⟶ W.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h
  let dp : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p :=
    relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
  let dq : (twoFibreProductStack p h).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} q' q' :=
    relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q'
  have hproj : ∀ {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G),
      ∃ (eA : relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f ≅ 𝟙 F)
        (eB : relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f ≅ 𝟙 F),
        eA.hom ▷ f =
          (α_ (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f) f).hom ≫
            (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f) ◁
              (twoFibreProductComm.{u, u + 1} f f).hom ≫
            (α_ (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f)
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f) f).inv ≫
              eB.hom ▷ f := by
    intro F G f
    obtain ⟨eA, eB, he⟩ := Classical.choose_spec
      ((twoFibreProduct_universal.{u, u + 1} f f F).1 (𝟙 _) (𝟙 _) (Iso.refl _))
    simp only [Iso.refl_hom, Category.comp_id] at he
    exact ⟨eA, eB, he⟩
  obtain ⟨eAp, eBp, hcohp⟩ := hproj p
  obtain ⟨eAq, eBq, hcohq⟩ := hproj q'
  let μA : (dq ≫ φ) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅
      (π₁ ≫ dp) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p :=
    (α_ dq φ _) ≪≫ Bicategory.whiskerLeftIso dq e₁ ≪≫ (α_ dq _ π₁).symm ≪≫
      Bicategory.whiskerRightIso eAq π₁ ≪≫ (λ_ π₁) ≪≫ (ρ_ π₁).symm ≪≫
      Bicategory.whiskerLeftIso π₁ eAp.symm ≪≫
      (α_ π₁ dp _).symm
  let μB : (dq ≫ φ) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅
      (π₁ ≫ dp) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p :=
    (α_ dq φ _) ≪≫ Bicategory.whiskerLeftIso dq e₂ ≪≫ (α_ dq _ π₁).symm ≪≫
      Bicategory.whiskerRightIso eBq π₁ ≪≫ (λ_ π₁) ≪≫ (ρ_ π₁).symm ≪≫
      Bicategory.whiskerLeftIso π₁ eBp.symm ≪≫ (α_ π₁ dp _).symm
  have hμA : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : (twoFibreProductStack p h).toSchPseudofunctor.obj ⟨b⟩),
      (μA.hom.as.app ⟨b⟩).toNatTrans.app y =
        (e₁.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y) ≫
          (π₁.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y) ≫
          (eAp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) := by
    intro b y
    show (𝟙 _ ≫ (e₁.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y) ≫ 𝟙 _ ≫
        (π₁.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y) ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (eAp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hμB : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : (twoFibreProductStack p h).toSchPseudofunctor.obj ⟨b⟩),
      (μB.hom.as.app ⟨b⟩).toNatTrans.app y =
        (e₂.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y) ≫
          (π₁.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y) ≫
          (eBp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) := by
    intro b y
    show (𝟙 _ ≫ (e₂.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y) ≫ 𝟙 _ ≫
        (π₁.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y) ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (eBp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hcohp_pt : ∀ (b : Scheme.{u}ᵒᵖ) (x : X.toSchPseudofunctor.obj ⟨b⟩),
      (p.app ⟨b⟩).toFunctor.map ((eAp.hom.as.app ⟨b⟩).toNatTrans.app x) =
        ((dp.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
          (p.app ⟨b⟩).toFunctor.map ((eBp.hom.as.app ⟨b⟩).toNatTrans.app x) := by
    intro b x
    have hh := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) hcohp
    change (p.app ⟨b⟩).toFunctor.map ((eAp.hom.as.app ⟨b⟩).toNatTrans.app x) =
      𝟙 _ ≫ ((dp.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
        (p.app ⟨b⟩).toFunctor.map ((eBp.hom.as.app ⟨b⟩).toNatTrans.app x) at hh
    simpa only [Category.id_comp] using hh
  have hcohq_pt : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : (twoFibreProductStack p h).toSchPseudofunctor.obj ⟨b⟩),
      (q'.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y) =
        ((dq.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
          (q'.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y) := by
    intro b y
    have hh := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app y) hcohq
    change (q'.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y) =
      𝟙 _ ≫ ((dq.app ⟨b⟩).toFunctor.obj y).iso.hom ≫ 𝟙 _ ≫
        (q'.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y) at hh
    simpa only [Category.id_comp] using hh
  have hcommY : ∀ (b : Scheme.{u}ᵒᵖ)
      {v y : (twoFibreProductStack p h).toSchPseudofunctor.obj ⟨b⟩} (α : v ⟶ y),
      (p.app ⟨b⟩).toFunctor.map ((π₁.app ⟨b⟩).toFunctor.map α) ≫ y.iso.hom =
        v.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map ((q'.app ⟨b⟩).toFunctor.map α) := by
    intro b v y α
    have hh := ((twoFibreProductComm.{u, u + 1}
      (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      (h : W.toSchPseudofunctor ⟶ S.toSchPseudofunctor)).hom.as.app ⟨b⟩).toNatTrans.naturality α
    exact hh
  have hμcompat : μA.hom ▷ p ≫ (α_ (π₁ ≫ dp)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p).hom ≫
        (π₁ ≫ dp) ◁ (twoFibreProductComm.{u, u + 1} p p).hom ≫
        (α_ (π₁ ≫ dp) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).inv =
      (α_ (dq ≫ φ) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p).hom ≫
        (dq ≫ φ) ◁ (twoFibreProductComm.{u, u + 1} p p).hom ≫
        (α_ (dq ≫ φ) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).inv ≫
        μB.hom ▷ p := by
    ext ⟨b⟩ y
    show ((μA.hom ▷ p).as.app ⟨b⟩).toNatTrans.app y ≫ 𝟙 _ ≫
          ((dp.app ⟨b⟩).toFunctor.obj ((π₁.app ⟨b⟩).toFunctor.obj y)).iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ ((φ.app ⟨b⟩).toFunctor.obj ((dq.app ⟨b⟩).toFunctor.obj y)).iso.hom ≫ 𝟙 _ ≫
          ((μB.hom ▷ p).as.app ⟨b⟩).toNatTrans.app y
    have hμAp : ∀ (b : Scheme.{u}ᵒᵖ)
        (y : (twoFibreProductStack p h).toSchPseudofunctor.obj ⟨b⟩),
        ((μA.hom ▷ p).as.app ⟨b⟩).toNatTrans.app y =
          (p.app ⟨b⟩).toFunctor.map ((μA.hom.as.app ⟨b⟩).toNatTrans.app y) := by
      intro b y
      rfl
    have hμBp : ∀ (b : Scheme.{u}ᵒᵖ)
        (y : (twoFibreProductStack p h).toSchPseudofunctor.obj ⟨b⟩),
        ((μB.hom ▷ p).as.app ⟨b⟩).toNatTrans.app y =
          (p.app ⟨b⟩).toFunctor.map ((μB.hom.as.app ⟨b⟩).toNatTrans.app y) := by
      intro b y
      rfl
    rw [hμAp, hμBp, hμA, hμB]
    simp only [Category.id_comp, Category.comp_id]
    have hAp_hi : (eAp.hom.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) ≫
        (eAp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) = 𝟙 _ :=
      congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y))
        eAp.hom_inv_id
    have hAp_ih : (eAp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) ≫
        (eAp.hom.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) = 𝟙 _ :=
      congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y))
        eAp.inv_hom_id
    have hBp_hi : (eBp.hom.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) ≫
        (eBp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y) = 𝟙 _ :=
      congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y))
        eBp.hom_inv_id
    have hAinv : (p.app ⟨b⟩).toFunctor.map
          ((eAp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y)) ≫
          ((dp.app ⟨b⟩).toFunctor.obj ((π₁.app ⟨b⟩).toFunctor.obj y)).iso.hom =
        (p.app ⟨b⟩).toFunctor.map
          ((eBp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y)) := by
      have h1 : ((dp.app ⟨b⟩).toFunctor.obj ((π₁.app ⟨b⟩).toFunctor.obj y)).iso.hom =
          (p.app ⟨b⟩).toFunctor.map
              ((eAp.hom.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y)) ≫
            (p.app ⟨b⟩).toFunctor.map
              ((eBp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y)) := by
        rw [hcohp_pt b ((π₁.app ⟨b⟩).toFunctor.obj y), Category.assoc,
          ← CategoryTheory.Functor.map_comp, hBp_hi]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rw [h1, ← Category.assoc, ← CategoryTheory.Functor.map_comp, hAp_ih,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hθeq : (p.app ⟨b⟩).toFunctor.map
          ((π₁.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y)) =
        (((dq.app ⟨b⟩).toFunctor.obj y).fst.iso.hom ≫
          (h.app ⟨b⟩).toFunctor.map ((dq.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
          ((dq.app ⟨b⟩).toFunctor.obj y).snd.iso.inv) ≫
          (p.app ⟨b⟩).toFunctor.map
            ((π₁.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y)) := by
      have h2' : (p.app ⟨b⟩).toFunctor.map
            ((π₁.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y)) ≫ y.iso.hom =
          ((dq.app ⟨b⟩).toFunctor.obj y).snd.iso.hom ≫
            (h.app ⟨b⟩).toFunctor.map ((q'.app ⟨b⟩).toFunctor.map
              ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y)) :=
        hcommY b ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y)
      apply (cancel_mono y.iso.hom).mp
      calc (p.app ⟨b⟩).toFunctor.map
              ((π₁.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y)) ≫
            y.iso.hom
          = ((dq.app ⟨b⟩).toFunctor.obj y).fst.iso.hom ≫
              (h.app ⟨b⟩).toFunctor.map
                ((q'.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y)) :=
            hcommY b ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y)
        _ = ((dq.app ⟨b⟩).toFunctor.obj y).fst.iso.hom ≫
              ((h.app ⟨b⟩).toFunctor.map ((dq.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
                (h.app ⟨b⟩).toFunctor.map
                  ((q'.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y))) := by
            congr 1
            have hh := congrArg (h.app ⟨b⟩).toFunctor.map (hcohq_pt b y)
            simpa only [CategoryTheory.Functor.map_comp] using hh
        _ = ((((dq.app ⟨b⟩).toFunctor.obj y).fst.iso.hom ≫
              (h.app ⟨b⟩).toFunctor.map ((dq.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
              ((dq.app ⟨b⟩).toFunctor.obj y).snd.iso.inv) ≫
              (p.app ⟨b⟩).toFunctor.map
                ((π₁.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y))) ≫
            y.iso.hom := by
            simp only [Category.assoc, h2', Iso.inv_hom_id_assoc]
    have hmain : (p.app ⟨b⟩).toFunctor.map
          ((e₁.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y)) ≫
          (p.app ⟨b⟩).toFunctor.map
            ((π₁.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y)) =
        ((φ.app ⟨b⟩).toFunctor.obj ((dq.app ⟨b⟩).toFunctor.obj y)).iso.hom ≫
          (p.app ⟨b⟩).toFunctor.map
            ((e₂.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y)) ≫
          (p.app ⟨b⟩).toFunctor.map
            ((π₁.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y)) := by
      rw [hθeq, ← Category.assoc, hφcompat b ((dq.app ⟨b⟩).toFunctor.obj y),
        Category.assoc]
    calc (p.app ⟨b⟩).toFunctor.map
            ((e₁.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y) ≫
              (π₁.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y) ≫
              (eAp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y)) ≫
            ((dp.app ⟨b⟩).toFunctor.obj ((π₁.app ⟨b⟩).toFunctor.obj y)).iso.hom
        = ((p.app ⟨b⟩).toFunctor.map
              ((e₁.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y)) ≫
            (p.app ⟨b⟩).toFunctor.map
              ((π₁.app ⟨b⟩).toFunctor.map ((eAq.hom.as.app ⟨b⟩).toNatTrans.app y))) ≫
            ((p.app ⟨b⟩).toFunctor.map
                ((eAp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y)) ≫
              ((dp.app ⟨b⟩).toFunctor.obj ((π₁.app ⟨b⟩).toFunctor.obj y)).iso.hom) := by
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = ((φ.app ⟨b⟩).toFunctor.obj ((dq.app ⟨b⟩).toFunctor.obj y)).iso.hom ≫
            (p.app ⟨b⟩).toFunctor.map
              ((e₂.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y)) ≫
            (p.app ⟨b⟩).toFunctor.map
              ((π₁.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y)) ≫
            (p.app ⟨b⟩).toFunctor.map
              ((eBp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y)) := by
          rw [hmain, hAinv]; simp only [Category.assoc]
      _ = ((φ.app ⟨b⟩).toFunctor.obj ((dq.app ⟨b⟩).toFunctor.obj y)).iso.hom ≫
            (p.app ⟨b⟩).toFunctor.map
              ((e₂.hom.as.app ⟨b⟩).toNatTrans.app ((dq.app ⟨b⟩).toFunctor.obj y) ≫
                (π₁.app ⟨b⟩).toFunctor.map ((eBq.hom.as.app ⟨b⟩).toNatTrans.app y) ≫
                (eBp.inv.as.app ⟨b⟩).toNatTrans.app ((π₁.app ⟨b⟩).toFunctor.obj y)) := by
          simp only [CategoryTheory.Functor.map_comp]
  obtain ⟨m, -, -⟩ := ((twoFibreProduct_universal.{u, u + 1}
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (twoFibreProductStack p h).toSchPseudofunctor).2 (dq ≫ φ) (π₁ ≫ dp) μA.hom μB.hom
    hμcompat).exists
  letI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, IsGroupoid
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).obj b) :=
    fun b => TauCeti.AlgebraicGeometry.StackInGroupoids.isGroupoid_obj
      (twoFibreProductStack p p) b
  exact ⟨asIso m⟩

/-- Representability with any property of the projections to test schemes is preserved for the
relative diagonal after base change of the morphism. -/
@[blueprint "separated_unramified_diagonal_base_change"]
theorem separatedUnramifiedDiagonal_baseChange
    {X S W : StackInGroupoids.{u}} (P : BaseHomProperty.{u})
    (p : StackInGroupoids.Hom X S) (h : StackInGroupoids.Hom W S)
    (hp : IsRepresentableWith P
      (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) (X := X.toSchPseudofunctor)
        (Y := S.toSchPseudofunctor) p : StackInGroupoids.Hom X (twoFibreProductStack p p))) :
    let Y := twoFibreProductStack p h
    let q : StackInGroupoids.Hom Y W := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h
    let d : StackInGroupoids.Hom Y (twoFibreProductStack q q) :=
      relativeStackDiagonal.{u, u + 1} (C := Scheme.{u})
        (X := Y.toSchPseudofunctor) (Y := W.toSchPseudofunctor) q
    IsRepresentableWith P d := by
  dsimp only
  let Y := twoFibreProductStack p h
  let q : StackInGroupoids.Hom Y W := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h
  let d : StackInGroupoids.Hom Y (twoFibreProductStack q q) :=
    relativeStackDiagonal.{u, u + 1} (C := Scheme.{u})
      (X := Y.toSchPseudofunctor) (Y := W.toSchPseudofunctor) q
  have hbase : IsRepresentableWith P d := by
    let π₁ : (twoFibreProductStack p h).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h
    let q' : (twoFibreProductStack p h).toSchPseudofunctor ⟶ W.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h
    let dp : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p :=
      relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
    let dq : (twoFibreProductStack p h).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} q' q' :=
      relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q'
    obtain ⟨φ, e₁, e₂, hφcompat⟩ := diagonalBaseChangeMapExists p h
    have hproj : ∀ {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G),
        ∃ (eA : relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f ≅ 𝟙 F)
          (eB : relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f ≅ 𝟙 F),
          eA.hom ▷ f =
            (α_ (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f)
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f) f).hom ≫
              (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f) ◁
                (twoFibreProductComm.{u, u + 1} f f).hom ≫
              (α_ (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) f)
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f) f).inv ≫
                eB.hom ▷ f := by
      intro F G f
      obtain ⟨eA, eB, he⟩ := Classical.choose_spec
        ((twoFibreProduct_universal.{u, u + 1} f f F).1 (𝟙 _) (𝟙 _) (Iso.refl _))
      simp only [Iso.refl_hom, Category.comp_id] at he
      exact ⟨eA, eB, he⟩
    obtain ⟨eAp, eBp, hcohp⟩ := hproj p
    obtain ⟨eAq, eBq, hcohq⟩ := hproj q'
    obtain ⟨κ⟩ := diagonalBaseChange_diagCompIsoExists p h hφcompat
    have hcohp_pt : ∀ (b : Scheme.{u}ᵒᵖ) (x : X.toSchPseudofunctor.obj ⟨b⟩),
        (p.app ⟨b⟩).toFunctor.map ((eAp.hom.as.app ⟨b⟩).toNatTrans.app x) =
          ((dp.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
            (p.app ⟨b⟩).toFunctor.map ((eBp.hom.as.app ⟨b⟩).toNatTrans.app x) := by
      intro b x
      have hh := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) hcohp
      change (p.app ⟨b⟩).toFunctor.map ((eAp.hom.as.app ⟨b⟩).toNatTrans.app x) =
        𝟙 _ ≫ ((dp.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
          (p.app ⟨b⟩).toFunctor.map ((eBp.hom.as.app ⟨b⟩).toNatTrans.app x) at hh
      simpa only [Category.id_comp] using hh
    let αp : ∀ b : Scheme.{u}ᵒᵖ, (dp.app ⟨b⟩).toFunctor ≅
        Stacks.CategoryTheory.Limits.CategoricalPullback.relativeDiagonal ((p.app ⟨b⟩).toFunctor) := fun b =>
      NatIso.ofComponents (fun x => CategoricalPullback.mkIso
        ⟨(eAp.hom.as.app ⟨b⟩).toNatTrans.app x, (eAp.inv.as.app ⟨b⟩).toNatTrans.app x,
          congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) eAp.hom_inv_id,
          congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) eAp.inv_hom_id⟩
        ⟨(eBp.hom.as.app ⟨b⟩).toNatTrans.app x, (eBp.inv.as.app ⟨b⟩).toNatTrans.app x,
          congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) eBp.hom_inv_id,
          congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) eBp.inv_hom_id⟩
        (by
          simp only [Stacks.CategoryTheory.Limits.CategoricalPullback.relativeDiagonal_obj_iso, Iso.refl_hom]
          exact (Category.comp_id _).trans (hcohp_pt b x)))
        (by
          intro x y φφ
          apply CategoricalPullback.hom_ext
          · exact (eAp.hom.as.app ⟨b⟩).toNatTrans.naturality φφ
          · exact (eBp.hom.as.app ⟨b⟩).toNatTrans.naturality φφ)
    have hβcompat : ∀ (b : Scheme.{u}ᵒᵖ)
        (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q' q').obj ⟨b⟩),
        (p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
            ((Stacks.CategoryTheory.Limits.CategoricalPullback.mapDiag ((p.app ⟨b⟩).toFunctor)
              ((h.app ⟨b⟩).toFunctor)).obj z).iso.hom =
          ((φ.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
            (p.app ⟨b⟩).toFunctor.map ((e₂.hom.as.app ⟨b⟩).toNatTrans.app z) :=
      set_option backward.isDefEq.respectTransparency false in by
        intro b z
        have h2 := Stacks.CategoryTheory.Limits.CategoricalPullback.mapDiag_iso_compat ((p.app ⟨b⟩).toFunctor)
          ((h.app ⟨b⟩).toFunctor) z
        apply (cancel_mono z.snd.iso.hom).mp
        calc ((p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
                ((Stacks.CategoryTheory.Limits.CategoricalPullback.mapDiag ((p.app ⟨b⟩).toFunctor)
                  ((h.app ⟨b⟩).toFunctor)).obj z).iso.hom) ≫ z.snd.iso.hom
            = (p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
                (z.fst.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map z.iso.hom) := by
              rw [Category.assoc, h2]
          _ = ((p.app ⟨b⟩).toFunctor.map ((e₁.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
                (z.fst.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map z.iso.hom ≫ z.snd.iso.inv)) ≫
                z.snd.iso.hom := by
              simp [Category.assoc]
          _ = (((φ.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
                (p.app ⟨b⟩).toFunctor.map ((e₂.hom.as.app ⟨b⟩).toNatTrans.app z)) ≫
                z.snd.iso.hom := by
              rw [hφcompat b z]
    let β : ∀ b : Scheme.{u}ᵒᵖ, (φ.app ⟨b⟩).toFunctor ≅
        Stacks.CategoryTheory.Limits.CategoricalPullback.mapDiag ((p.app ⟨b⟩).toFunctor)
          ((h.app ⟨b⟩).toFunctor) := fun b =>
      NatIso.ofComponents (fun z => CategoricalPullback.mkIso
        ⟨(e₁.hom.as.app ⟨b⟩).toNatTrans.app z, (e₁.inv.as.app ⟨b⟩).toNatTrans.app z,
          congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z) e₁.hom_inv_id,
          congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z) e₁.inv_hom_id⟩
        ⟨(e₂.hom.as.app ⟨b⟩).toNatTrans.app z, (e₂.inv.as.app ⟨b⟩).toNatTrans.app z,
          congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z) e₂.hom_inv_id,
          congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z) e₂.inv_hom_id⟩
        (hβcompat b z))
        (by
          intro x y φφ
          apply CategoricalPullback.hom_ext
          · exact (e₁.hom.as.app ⟨b⟩).toNatTrans.naturality φφ
          · exact (e₂.hom.as.app ⟨b⟩).toNatTrans.naturality φφ)
    have hRfib : ∀ b : Scheme.{u}ᵒᵖ,
        (CategoricalPullback.π₂ ((dp.app ⟨b⟩).toFunctor) ((φ.app ⟨b⟩).toFunctor) ⋙
          CategoricalPullback.π₁ ((q'.app ⟨b⟩).toFunctor)
            ((q'.app ⟨b⟩).toFunctor)).IsEquivalence :=
      fun b => diagonalBaseChange_sndFst_isEquivalence ((p.app ⟨b⟩).toFunctor)
        ((h.app ⟨b⟩).toFunctor) (αp b) (β b)
    let YW : StackInGroupoids.{u} := twoFibreProductStack
      (X := twoFibreProductStack p h) (Y := W) (Z := twoFibreProductStack p h) q' q'
    let Z : StackInGroupoids.{u} := twoFibreProductStack
      (X := X) (Y := twoFibreProductStack p p) (Z := YW)
      (dp : StackInGroupoids.Hom X (twoFibreProductStack p p))
      (φ : StackInGroupoids.Hom YW (twoFibreProductStack p p))
    let s : Z.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} q' q' :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} dp φ
    let R : Z.toSchPseudofunctor ⟶
        (twoFibreProductStack p h).toSchPseudofunctor :=
      s ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q' q'
    have hR : StackInGroupoids.Hom.IsFiberwiseEquiv R := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      exact hRfib (Opposite.op T)
    have hcancel : ∀ {Y₁ Z₁ B₁ : StackInGroupoids.{u}}
        (L₁ : Y₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor)
        (s₁ : Z₁.toSchPseudofunctor ⟶ B₁.toSchPseudofunctor)
        (t₁ : B₁.toSchPseudofunctor ⟶ Y₁.toSchPseudofunctor)
        (d₁ : Y₁.toSchPseudofunctor ⟶ B₁.toSchPseudofunctor),
        (L₁ ≫ s₁ ≅ d₁) → (d₁ ≫ t₁ ≅ 𝟙 Y₁.toSchPseudofunctor) →
        StackInGroupoids.Hom.IsFiberwiseEquiv (Pseudofunctor.StrongTrans.vcomp s₁ t₁) →
        StackInGroupoids.Hom.IsFiberwiseEquiv L₁ := by
      intro Y₁ Z₁ B₁ L₁ s₁ t₁ d₁ eLs edt hst
      apply StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right hst
      let eLR : L₁ ≫ (s₁ ≫ t₁) ≅ 𝟙 Y₁.toSchPseudofunctor :=
        (α_ L₁ s₁ t₁).symm ≪≫ Bicategory.whiskerRightIso eLs t₁ ≪≫ edt
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      haveI : (Pseudofunctor.StrongTrans.app (𝟙 Y₁.toSchPseudofunctor)
          ⟨Opposite.op T⟩).toFunctor.IsEquivalence :=
        inferInstanceAs (CategoryTheory.Functor.IsEquivalence
          (𝟭 (Y₁.toSchPseudofunctor.obj ⟨Opposite.op T⟩)))
      exact Functor.isEquivalence_of_iso
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eLR ⟨Opposite.op T⟩)).symm
    let L : StackInGroupoids.Hom (twoFibreProductStack p h) Z :=
      TauCeti.Stack.twoFiberProduct.lift dp φ π₁ dq κ.symm
    have hL : StackInGroupoids.Hom.IsFiberwiseEquiv L :=
      hcancel (Y₁ := twoFibreProductStack p h) (Z₁ := Z) (B₁ := YW) L s
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q' q') dq
        (TauCeti.Stack.twoFiberProduct.liftCompSnd dp φ π₁ dq κ.symm) eAq hR
    have hsrep : IsRepresentableWith P s :=
      twoFibreProductSnd_isRepresentableWith (X := X)
        (S := twoFibreProductStack p p) (H := YW) dp φ hp
    have hLsrep : IsRepresentableWith P (L ≫ s) :=
      IsRepresentableWith.precomp_fiberwiseEquiv (Z := YW) L hL s hsrep
    exact isRepresentableWith_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd dp φ π₁ dq κ.symm) hLsrep
  exact hbase

end HodgeAtoms.Stack
