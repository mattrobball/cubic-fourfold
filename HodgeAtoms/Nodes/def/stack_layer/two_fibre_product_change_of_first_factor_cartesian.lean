module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the source of `L` with the pullback of `π₁` along `u`, at every test scheme,
is an equivalence. -/
private theorem changeOfFirstFactor_squareComparison_isEquivalence
    {X Y Z B : StackInGroupoids.{u}}
    (qX : StackInGroupoids.Hom X Z) (qY : StackInGroupoids.Hom Y Z)
    (c : StackInGroupoids.Hom B Z) (u : StackInGroupoids.Hom X Y)
    (θf : Iso (C := (X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)) (u ≫ qY) qX)
    (L : TauCeti.Stack.twoFiberProduct.{u + 1, u} qX c ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qY c)
    (e₁ : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c ≫ u)
    (e₂ : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY c ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX c)
    (hcomm : e₁.hom ▷ qY ≫
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) u qY) ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) θf ≪≫
          twoFibreProductComm.{u, u + 1} qX c).hom =
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c) qY).hom ≫
        L ◁ (twoFibreProductComm.{u, u + 1} qY c).hom ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY c) c).inv ≫
        e₂.hom ▷ c)
    (b : Scheme.{u}ᵒᵖ) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (L.app ⟨b⟩).toFunctor
      (CategoricalPullback.π₁ (qX.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor)
      (CategoricalPullback.π₁ (qY.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor)
      (u.app ⟨b⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨b⟩))).IsEquivalence := by
  let t := LocallyDiscrete.mk b
  let qXt := (qX.app t).toFunctor
  let qYt := (qY.app t).toFunctor
  let ct := (c.app t).toFunctor
  let ut := (u.app t).toFunctor
  let G : CategoricalPullback qXt ct ⥤ CategoricalPullback qYt ct := (L.app t).toFunctor
  let E₁ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ t)
  let E₂ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ t)
  let Θ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θf t)
  let a : ∀ x : CategoricalPullback qXt ct, (G.obj x).fst ≅ ut.obj x.fst := fun x => E₁.app x
  let s : ∀ x : CategoricalPullback qXt ct, (G.obj x).snd ≅ x.snd := fun x => E₂.app x
  let th : ∀ y, qYt.obj (ut.obj y) ≅ qXt.obj y := fun y => Θ.app y
  have ha : ∀ {x x' : CategoricalPullback qXt ct} (h : x ⟶ x'),
      (G.map h).fst ≫ (a x').hom = (a x).hom ≫ ut.map h.fst := fun h => E₁.hom.naturality h
  have hs : ∀ {x x' : CategoricalPullback qXt ct} (h : x ⟶ x'),
      (G.map h).snd ≫ (s x').hom = (s x).hom ≫ h.snd := fun h => E₂.hom.naturality h
  have hth : ∀ {y y'} (g : y ⟶ y'),
      qYt.map (ut.map g) ≫ (th y').hom = (th y).hom ≫ qXt.map g := fun g => Θ.hom.naturality g
  have hc : ∀ x : CategoricalPullback qXt ct,
      qYt.map (a x).hom ≫ (th x.fst).hom ≫ x.iso.hom = (G.obj x).iso.hom ≫ ct.map (s x).hom := by
    intro x
    have hA : (a x).hom = (e₁.hom.as.app t).toNatTrans.app x := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ t)).hom.app x = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hS : (s x).hom = (e₂.hom.as.app t).toNatTrans.app x := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ t)).hom.app x = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hT : (th x.fst).hom = (θf.hom.as.app t).toNatTrans.app x.fst := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θf t)).hom.app x.fst = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rw [hA, hS, hT]
    have h := congrArg (fun m => (m.as.app t).toNatTrans.app x) hcomm
    have h' : qYt.map ((e₁.hom.as.app t).toNatTrans.app x) ≫ 𝟙 _ ≫
          (θf.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom =
        𝟙 _ ≫ (G.obj x).iso.hom ≫ 𝟙 _ ≫ ct.map ((e₂.hom.as.app t).toNatTrans.app x) := h
    simpa only [Category.id_comp] using h'
  let K : CategoricalPullback qXt ct ⥤
      CategoricalPullback (CategoricalPullback.π₁ qYt ct) ut :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      G (CategoricalPullback.π₁ qXt ct) (CategoricalPullback.π₁ qYt ct) ut E₁
  change K.IsEquivalence
  have hfaith : K.Faithful := by
    refine ⟨fun {x x'} h h' hh => ?_⟩
    have h1 : h.fst = h'.fst := congrArg (fun m => m.snd) hh
    have h2 : G.map h = G.map h' := congrArg (fun m => m.fst) hh
    refine CategoricalPullback.hom_ext h1 ((cancel_epi (s x).hom).1 ?_)
    rw [← hs h, ← hs h', h2]
  have hfull : K.Full := by
    refine ⟨fun {x x'} φ => ?_⟩
    let g : x.fst ⟶ x'.fst := φ.snd
    let f : G.obj x ⟶ G.obj x' := φ.fst
    have hφ : f.fst ≫ (a x').hom = (a x).hom ≫ ut.map g := φ.w
    have hf : qYt.map f.fst ≫ (G.obj x').iso.hom = (G.obj x).iso.hom ≫ ct.map f.snd := f.w
    have hw : qXt.map g ≫ x'.iso.hom =
        x.iso.hom ≫ ct.map ((s x).inv ≫ f.snd ≫ (s x').hom) := by
      refine (cancel_epi (qYt.map (a x).hom ≫ (th x.fst).hom)).1 ?_
      have h1 : (qYt.map (a x).hom ≫ (th x.fst).hom) ≫ qXt.map g ≫ x'.iso.hom =
          (G.obj x).iso.hom ≫ ct.map f.snd ≫ ct.map (s x').hom := by
        calc (qYt.map (a x).hom ≫ (th x.fst).hom) ≫ qXt.map g ≫ x'.iso.hom
            = qYt.map (a x).hom ≫ ((th x.fst).hom ≫ qXt.map g) ≫ x'.iso.hom := by
              simp only [Category.assoc]
          _ = qYt.map ((a x).hom ≫ ut.map g) ≫ (th x'.fst).hom ≫ x'.iso.hom := by
              rw [← hth g, Functor.map_comp]
              simp only [Category.assoc]
          _ = qYt.map f.fst ≫ qYt.map (a x').hom ≫ (th x'.fst).hom ≫ x'.iso.hom := by
              rw [← hφ, Functor.map_comp]
              simp only [Category.assoc]
          _ = (qYt.map f.fst ≫ (G.obj x').iso.hom) ≫ ct.map (s x').hom := by
              rw [hc x', Category.assoc]
          _ = (G.obj x).iso.hom ≫ ct.map f.snd ≫ ct.map (s x').hom := by
              rw [hf, Category.assoc]
      have h2 : (qYt.map (a x).hom ≫ (th x.fst).hom) ≫
          x.iso.hom ≫ ct.map ((s x).inv ≫ f.snd ≫ (s x').hom) =
          (G.obj x).iso.hom ≫ ct.map f.snd ≫ ct.map (s x').hom := by
        have h3 : (qYt.map (a x).hom ≫ (th x.fst).hom) ≫ x.iso.hom =
            (G.obj x).iso.hom ≫ ct.map (s x).hom := (Category.assoc _ _ _).trans (hc x)
        rw [← Category.assoc, h3, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc,
          Functor.map_comp]
      exact h1.trans h2.symm
    let h : x ⟶ x' := { fst := g, snd := (s x).inv ≫ f.snd ≫ (s x').hom, w := hw }
    have hG : G.map h = f := by
      refine CategoricalPullback.hom_ext ((cancel_mono (a x').hom).1 ?_)
        ((cancel_mono (s x').hom).1 ?_)
      · exact (ha h).trans hφ.symm
      · refine (hs h).trans ?_
        exact Iso.hom_inv_id_assoc (s x) (f.snd ≫ (s x').hom)
    exact ⟨h, CategoricalPullback.hom_ext hG rfl⟩
  have hsurj : K.EssSurj := by
    refine ⟨fun W => ?_⟩
    let y : CategoricalPullback qYt ct := W.fst
    let k : y.fst ≅ ut.obj W.snd := W.iso
    let z : CategoricalPullback qXt ct :=
      { fst := W.snd
        snd := y.snd
        iso := (th W.snd).symm ≪≫ qYt.mapIso k.symm ≪≫ y.iso }
    have hz : qYt.map (a z ≪≫ k.symm).hom ≫ y.iso.hom =
        (G.obj z).iso.hom ≫ ct.map (s z).hom := by
      have h := hc z
      have hi : (th z.fst).hom ≫ z.iso.hom = qYt.map k.inv ≫ y.iso.hom :=
        Iso.hom_inv_id_assoc (th W.snd) (qYt.map k.inv ≫ y.iso.hom)
      rw [hi] at h
      rw [Iso.trans_hom, Functor.map_comp, Category.assoc]
      exact h
    let i : G.obj z ≅ y := CategoricalPullback.mkIso (a z ≪≫ k.symm) (s z) hz
    refine ⟨z, ⟨CategoricalPullback.mkIso i (Iso.refl W.snd) ?_⟩⟩
    change ((a z).hom ≫ k.inv) ≫ k.hom = (a z).hom ≫ ut.map (𝟙 W.snd)
    rw [Category.assoc, k.inv_hom_id, CategoryTheory.Functor.map_id]
  exact { faithful := hfaith, full := hfull, essSurj := hsurj }

set_option backward.isDefEq.respectTransparency false in
/-- Let `qX : X → Z`, `qY : Y → Z`, `c : B → Z` and `u : X → Y` be morphisms of stacks with an
invertible 2-cell `θf` from `u ≫ qY` to `qX`. A morphism `L : X ×_Z B → Y ×_Z B` with projection
cells `e₁ : L ≫ π₁ ≅ π₁ ≫ u` and `e₂ : L ≫ π₂ ≅ π₂` compatible with `θf` and the commutation
modifications forms, with the first projections, a 2-Cartesian square over `u`. -/
@[blueprint "two_fibre_product_change_of_first_factor_cartesian"]
theorem twoFibreProduct_changeOfFirstFactor_isTwoCartesian {X Y Z B : StackInGroupoids.{u}}
    (qX : StackInGroupoids.Hom X Z) (qY : StackInGroupoids.Hom Y Z)
    (c : StackInGroupoids.Hom B Z) (u : StackInGroupoids.Hom X Y)
    (θf : Iso (C := (X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)) (u ≫ qY) qX)
    (L : TauCeti.Stack.twoFiberProduct.{u + 1, u} qX c ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qY c)
    (e₁ : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c ≫ u)
    (e₂ : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY c ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX c)
    (hcomm : e₁.hom ▷ qY ≫
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) u qY) ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) θf ≪≫
          twoFibreProductComm.{u, u + 1} qX c).hom =
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c) qY).hom ≫
        L ◁ (twoFibreProductComm.{u, u + 1} qY c).hom ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY c) c).inv ≫
        e₂.hom ▷ c) :
    @IsTwoCartesian (twoFibreProductStack qX c) (twoFibreProductStack qY c) X Y L
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c) u := by
  refine ⟨{
    isGroupoidValued_source := fun T => StackInGroupoids.isGroupoid _ T
    isGroupoidValued_target := fun T => StackInGroupoids.isGroupoid _ T
    isGroupoidValued_base := fun T => StackInGroupoids.isGroupoid _ T
    apex := (twoFibreProductStack qX c).toSchPseudofunctor
    fst := L
    snd := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c
    comm := e₁
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  exact changeOfFirstFactor_squareComparison_isEquivalence qX qY c u θf L e₁ e₂ hcomm b

set_option backward.isDefEq.respectTransparency false in
/-- The square of `twoFibreProduct_changeOfFirstFactor_isTwoCartesian` is 2-Cartesian with the
given cell: the lift of the two edges out of the source with the inverse of `e₁` is an equivalence
on every test scheme. -/
theorem twoFibreProduct_changeOfFirstFactor_lift_isEquivalence
    {X Y Z B : StackInGroupoids.{u}}
    (qX : StackInGroupoids.Hom X Z) (qY : StackInGroupoids.Hom Y Z)
    (c : StackInGroupoids.Hom B Z) (u : StackInGroupoids.Hom X Y)
    (θf : Iso (C := (X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)) (u ≫ qY) qX)
    (L : TauCeti.Stack.twoFiberProduct.{u + 1, u} qX c ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qY c)
    (e₁ : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c ≫ u)
    (e₂ : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY c ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX c)
    (hcomm : e₁.hom ▷ qY ≫
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) u qY) ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) θf ≪≫
          twoFibreProductComm.{u, u + 1} qX c).hom =
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c) qY).hom ≫
        L ◁ (twoFibreProductComm.{u, u + 1} qY c).hom ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY c) c).inv ≫
        e₂.hom ▷ c)
    (b : Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} u
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) L e₁.symm).app
        ⟨b⟩).toFunctor.IsEquivalence := by
  have hK := changeOfFirstFactor_squareComparison_isEquivalence qX qY c u θf L e₁ e₂ hcomm b
  set K := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
    (L.app ⟨b⟩).toFunctor
    (CategoricalPullback.π₁ (qX.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor)
    (CategoricalPullback.π₁ (qY.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor)
    (u.app ⟨b⟩).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨b⟩)) with hKdef
  set Φ := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} u
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) L e₁.symm).app ⟨b⟩).toFunctor with hΦdef
  have hiso : ∀ x, (Φ.obj x).iso.hom = (K.obj x).iso.inv := fun x => by
    have h1 : (K.obj x).iso = (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp e₁ ⟨b⟩)).app x := rfl
    rw [h1, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    rfl
  have hfaith : Φ.Faithful := ⟨fun {x y} h h' hh => by
    refine K.map_injective (CategoricalPullback.hom_ext ?_ ?_)
    · exact congrArg (fun m => m.snd) hh
    · exact congrArg (fun m => m.fst) hh⟩
  have hfull : Φ.Full := ⟨fun {x y} φ => by
    have w : (CategoricalPullback.π₁ (qY.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor).map φ.snd ≫
        (K.obj y).iso.hom = (K.obj x).iso.hom ≫ (u.app ⟨b⟩).toFunctor.map φ.fst := by
      have h := φ.w
      rw [hiso, hiso] at h
      rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
      exact h.symm
    obtain ⟨h, hh⟩ := K.map_surjective (X := x) (Y := y) ⟨φ.snd, φ.fst, w⟩
    exact ⟨h, CategoricalPullback.hom_ext (congrArg (fun m => m.snd) hh)
      (congrArg (fun m => m.fst) hh)⟩⟩
  have hsurj : Φ.EssSurj := ⟨fun y => by
    let y' : CategoricalPullback
        (CategoricalPullback.π₁ (qY.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor)
        (u.app ⟨b⟩).toFunctor := ⟨y.snd, y.fst, y.iso.symm⟩
    let x := K.objPreimage y'
    let i : K.obj x ≅ y' := K.objObjPreimageIso y'
    refine ⟨x, ⟨CategoricalPullback.mkIso
      ((CategoricalPullback.π₂ _ _).mapIso i) ((CategoricalPullback.π₁ _ _).mapIso i) ?_⟩⟩
    rw [hiso]
    have h : (CategoricalPullback.π₁ (qY.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor).map i.hom.fst ≫
        y.iso.inv = (K.obj x).iso.hom ≫ (u.app ⟨b⟩).toFunctor.map i.hom.snd := i.hom.w
    exact (Iso.eq_inv_comp _).2
      (((Iso.comp_inv_eq _).1 h).trans (Category.assoc _ _ _)).symm⟩
  exact { faithful := hfaith, full := hfull, essSurj := hsurj }

end HodgeAtoms.Stack
