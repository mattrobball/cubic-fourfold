module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

/-! # Squares of pseudofunctors and squares of total categories

An isomorphism over the base between the functors of total categories comes from an isomorphism of
strong transformations. A square of pseudofunctors in groupoids whose square of total categories is
a 2-pullback of categories is 2-Cartesian. -/

public section

open CategoryTheory Opposite Limits Pseudofunctor
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v w w'

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {F G H Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

private theorem exists_ι_map {T : C} {x y : G.obj ⟨op T⟩}
    (m : (CoGrothendieck.ι G T).obj x ⟶ (CoGrothendieck.ι G T).obj y) (hm : m.base = 𝟙 T) :
    ∃ φ : x ⟶ y, (CoGrothendieck.ι G T).map φ = m := by
  obtain ⟨b, f⟩ := m
  obtain rfl : b = 𝟙 T := hm
  refine ⟨f ≫ (G.mapId ⟨op T⟩).hom.toNatTrans.app y, ?_⟩
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (f ≫ ·) (Cat.Hom.hom_inv_id_toNatTrans_app (G.mapId ⟨op T⟩) y)).trans
    (Category.comp_id _)

private theorem ι_map_injective {T : C} {x y : G.obj ⟨op T⟩} {φ ψ : x ⟶ y}
    (h : (CoGrothendieck.ι G T).map φ = (CoGrothendieck.ι G T).map ψ) : φ = ψ :=
  (ι_faithful (F := G) T).map_injective h

private theorem eq_of_mk_eq {a b : G.CoGrothendieck} {s : a.base ⟶ b.base}
    {φ ψ : a.fiber ⟶ (G.map s.op.toLoc).toFunctor.obj b.fiber}
    (h : (⟨s, φ⟩ : a ⟶ b) = ⟨s, ψ⟩) : φ = ψ :=
  eq_of_heq (CoGrothendieck.Hom.mk.inj h).2

/-- An isomorphism between the functors of total categories of two strong transformations, over the
identity of the base, is induced by an isomorphism of the strong transformations. -/
@[blueprint "strong_transformation_iso_of_total_iso"]
theorem exists_strongTransIso_of_total (α β : F ⟶ G)
    (η : CoGrothendieck.map α ≅ CoGrothendieck.map β)
    (hη : ∀ x, (η.hom.app x).base = 𝟙 x.base) :
    ∃ i : α ≅ β, ∀ (T : C) (y : F.obj ⟨op T⟩),
      (CoGrothendieck.ι G T).map ((i.hom.as.app ⟨op T⟩).toNatTrans.app y) =
        η.hom.app ⟨T, y⟩ := by
  have hη' : ∀ x, (η.inv.app x).base = 𝟙 x.base := fun x => by
    have h : (η.hom.app x).base ≫ (η.inv.app x).base = 𝟙 x.base :=
      congrArg CoGrothendieck.Hom.base (η.hom_inv_id_app x)
    rw [hη x] at h
    exact (Category.id_comp _).symm.trans h
  choose a ha using fun (T : C) (y : F.obj ⟨op T⟩) =>
    exists_ι_map (G := G) (x := (α.app ⟨op T⟩).toFunctor.obj y)
      (y := (β.app ⟨op T⟩).toFunctor.obj y) (η.hom.app ⟨T, y⟩) (hη ⟨T, y⟩)
  choose b hb using fun (T : C) (y : F.obj ⟨op T⟩) =>
    exists_ι_map (G := G) (x := (β.app ⟨op T⟩).toFunctor.obj y)
      (y := (α.app ⟨op T⟩).toFunctor.obj y) (η.inv.app ⟨T, y⟩) (hη' ⟨T, y⟩)
  have hab : ∀ T y, a T y ≫ b T y = 𝟙 _ := fun T y => ι_map_injective (by
    rw [Functor.map_comp, ha, hb]
    exact (η.hom_inv_id_app ⟨T, y⟩).trans ((CoGrothendieck.ι G T).map_id _).symm)
  have hba : ∀ T y, b T y ≫ a T y = 𝟙 _ := fun T y => ι_map_injective (by
    rw [Functor.map_comp, ha, hb]
    exact (η.inv_hom_id_app ⟨T, y⟩).trans ((CoGrothendieck.ι G T).map_id _).symm)
  have hnat : ∀ (T : C) {y y' : F.obj ⟨op T⟩} (φ : y ⟶ y'),
      (α.app ⟨op T⟩).toFunctor.map φ ≫ a T y' = a T y ≫ (β.app ⟨op T⟩).toFunctor.map φ :=
    fun T y y' φ => ι_map_injective (by
      rw [Functor.map_comp, Functor.map_comp, ha, ha, ← map_ι, ← map_ι]
      exact η.hom.naturality ((CoGrothendieck.ι F T).map φ))
  have hmod : ∀ {T T' : C} (s : T' ⟶ T) (y : F.obj ⟨op T⟩),
      a T' ((F.map s.op.toLoc).toFunctor.obj y) ≫ (β.naturality s.op.toLoc).hom.toNatTrans.app y =
        (α.naturality s.op.toLoc).hom.toNatTrans.app y ≫
          (G.map s.op.toLoc).toFunctor.map (a T y) := by
    intro T T' s y
    have h := η.hom.naturality (CoGrothendieck.cartesianLift y s)
    have h₁ := comp_ι_map_eq (F := G) (a T y)
      ((CoGrothendieck.map α).map (CoGrothendieck.cartesianLift y s))
    have h₂ := ι_map_comp_eq (F := G) (a T' ((F.map s.op.toLoc).toFunctor.obj y))
      ((CoGrothendieck.map β).map (CoGrothendieck.cartesianLift y s))
    rw [ha] at h₁ h₂
    have h₃ := eq_of_mk_eq (h₁.symm.trans (h.trans h₂))
    rw [CoGrothendieck.map_map_cartesianLift_fiber, CoGrothendieck.map_map_cartesianLift_fiber] at h₃
    exact h₃.symm
  refine ⟨StrongTrans.isoMk
    (fun X => Cat.Hom.isoMk (NatIso.ofComponents
      (fun y => ⟨a X.as.unop y, b X.as.unop y, hab _ _, hba _ _⟩) (hnat X.as.unop)))
    (fun {X X'} s => ?_), fun T y => ha T y⟩
  apply Cat.Hom₂.ext
  ext y
  exact hmod s.as.unop y

private theorem exists_vertical (k : Y ⟶ F) {T : C} {x : F.obj ⟨op T⟩} {a : Y.CoGrothendieck}
    (m : (CoGrothendieck.ι F T).obj x ⟶ (CoGrothendieck.map k).obj a) (s : T ⟶ a.base)
    (hs : m.base = s) :
    ∃ φ : x ⟶ (k.app ⟨op T⟩).toFunctor.obj ((Y.map s.op.toLoc).toFunctor.obj a.fiber),
      (CoGrothendieck.ι F T).map φ ≫
        (CoGrothendieck.map k).map (CoGrothendieck.cartesianLift a.fiber s) = m := by
  subst hs
  refine ⟨m.fiber ≫ (k.naturality m.base.op.toLoc).inv.toNatTrans.app a.fiber, ?_⟩
  refine (ι_map_comp_eq _ _).trans (CoGrothendieck.Hom.ext _ _ rfl ?_)
  refine Eq.trans ?_ (Category.comp_id _).symm
  dsimp only
  rw [CoGrothendieck.map_map_cartesianLift_fiber]
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (m.fiber ≫ ·) (Cat.Hom.inv_hom_id_toNatTrans_app (k.naturality _) _)).trans
    (Category.comp_id _)

private theorem eq_of_comp_eq (hG : IsGroupoidValued G) {T : C} {x y : G.obj ⟨op T⟩} {φ ψ : x ⟶ y}
    {b : G.CoGrothendieck} (m : (CoGrothendieck.ι G T).obj y ⟶ b)
    (h : (CoGrothendieck.ι G T).map φ ≫ m = (CoGrothendieck.ι G T).map ψ ≫ m) : φ = ψ := by
  rw [ι_map_comp_eq, ι_map_comp_eq] at h
  have := (hG T).all_isIso m.fiber
  exact (cancel_mono m.fiber).1 (eq_of_mk_eq h)

/-- A square of pseudofunctors in groupoids with a given 2-cell is 2-Cartesian if its square of
total categories is a 2-pullback of categories: compatible pairs of arrows come from exactly one
arrow, and compatible pairs of objects come from an object. -/
@[blueprint "two_cartesian_square_of_total"]
theorem exists_twoCartesianSquareAt_of_total (f : F ⟶ G) (g : H ⟶ G) (k : Y ⟶ F) (p : Y ⟶ H)
    (hF : IsGroupoidValued F) (hG : IsGroupoidValued G) (hH : IsGroupoidValued H)
    (cell : k ≫ f ≅ p ≫ g)
    (η : CoGrothendieck.map k ⋙ CoGrothendieck.map f ≅
      CoGrothendieck.map p ⋙ CoGrothendieck.map g)
    (hη : ∀ (T : C) (y : Y.obj ⟨op T⟩),
      (CoGrothendieck.ι G T).map ((cell.hom.as.app ⟨op T⟩).toNatTrans.app y) =
        η.hom.app ⟨T, y⟩)
    (full : ∀ {x y : Y.CoGrothendieck}
      (β : (CoGrothendieck.map k).obj x ⟶ (CoGrothendieck.map k).obj y)
      (γ : (CoGrothendieck.map p).obj x ⟶ (CoGrothendieck.map p).obj y),
      (CoGrothendieck.map f).map β ≫ η.hom.app y = η.hom.app x ≫ (CoGrothendieck.map g).map γ →
        ∃! m : x ⟶ y, (CoGrothendieck.map k).map m = β ∧ (CoGrothendieck.map p).map m = γ)
    (ess : ∀ (b : F.CoGrothendieck) (c : H.CoGrothendieck)
      (ι : (CoGrothendieck.map f).obj b ≅ (CoGrothendieck.map g).obj c),
      ∃ (a : Y.CoGrothendieck) (β : b ≅ (CoGrothendieck.map k).obj a)
        (γ : c ≅ (CoGrothendieck.map p).obj a),
        (CoGrothendieck.map f).map β.hom ≫ η.hom.app a =
          ι.hom ≫ (CoGrothendieck.map g).map γ.hom) :
    ∃ sq : TwoCartesianSquareAt f g k p, sq.comm = cell := by
  have hbase : ∀ x, (η.hom.app x).base = 𝟙 x.base := fun x =>
    (congrArg CoGrothendieck.Hom.base (hη x.base x.fiber)).symm
  have key : ∀ (T : C) (j : (k ≫ f).app ⟨op T⟩ ≅ (p ≫ g).app ⟨op T⟩),
      (∀ y, (CoGrothendieck.ι G T).map (j.hom.toNatTrans.app y) = η.hom.app ⟨T, y⟩) →
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (g.app ⟨op T⟩).toFunctor (Y.obj ⟨op T⟩)).obj
        ({ fst := (k.app ⟨op T⟩).toFunctor
           snd := (p.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso j } :
          CategoricalPullback.CatCommSqOver (f.app ⟨op T⟩).toFunctor (g.app ⟨op T⟩).toFunctor
            (Y.obj ⟨op T⟩))).IsEquivalence := by
    intro T j hj
    have compat : ∀ {a a' : Y.obj ⟨op T⟩}
        (β : (k.app ⟨op T⟩).toFunctor.obj a ⟶ (k.app ⟨op T⟩).toFunctor.obj a')
        (γ : (p.app ⟨op T⟩).toFunctor.obj a ⟶ (p.app ⟨op T⟩).toFunctor.obj a'),
        (f.app ⟨op T⟩).toFunctor.map β ≫ j.hom.toNatTrans.app a' =
          j.hom.toNatTrans.app a ≫ (g.app ⟨op T⟩).toFunctor.map γ →
        ∃! m : (⟨T, a⟩ : Y.CoGrothendieck) ⟶ ⟨T, a'⟩,
          (CoGrothendieck.map k).map m = (CoGrothendieck.ι F T).map β ∧
            (CoGrothendieck.map p).map m = (CoGrothendieck.ι H T).map γ := by
      intro a a' β γ h
      refine full (x := ⟨T, a⟩) (y := ⟨T, a'⟩) _ _ ?_
      rw [map_ι, map_ι, ← hj, ← hj]
      exact ((CoGrothendieck.ι G T).map_comp _ _).symm.trans
        ((congrArg _ h).trans ((CoGrothendieck.ι G T).map_comp _ _))
    refine @Functor.IsEquivalence.mk _ _ _ _ _ ⟨?_⟩ ⟨?_⟩ ⟨?_⟩
    · intro a a' m m' h
      have h₁ : (k.app ⟨op T⟩).toFunctor.map m = (k.app ⟨op T⟩).toFunctor.map m' :=
        congrArg CategoricalPullback.Hom.fst h
      have h₂ : (p.app ⟨op T⟩).toFunctor.map m = (p.app ⟨op T⟩).toFunctor.map m' :=
        congrArg CategoricalPullback.Hom.snd h
      refine ι_map_injective ((compat _ _
        (j.hom.toNatTrans.naturality m)).unique
          ⟨map_ι k T m, map_ι p T m⟩ ⟨?_, ?_⟩)
      · exact (map_ι k T m').trans (congrArg _ h₁.symm)
      · exact (map_ι p T m').trans (congrArg _ h₂.symm)
    · intro a a' h
      obtain ⟨m, ⟨h₁, h₂⟩, -⟩ := compat h.fst h.snd h.w
      obtain ⟨φ, rfl⟩ := exists_ι_map (G := Y) (x := a) (y := a') m
        (congrArg CoGrothendieck.Hom.base h₁)
      refine ⟨φ, CategoricalPullback.hom_ext ?_ ?_⟩
      · exact ι_map_injective ((map_ι k T φ).symm.trans h₁)
      · exact ι_map_injective ((map_ι p T φ).symm.trans h₂)
    · intro z
      obtain ⟨a, β, γ, h⟩ := ess ⟨T, z.fst⟩ ⟨T, z.snd⟩ ((CoGrothendieck.ι G T).mapIso z.iso)
      have hs : γ.hom.base = β.hom.base := by
        have h' : β.hom.base ≫ (η.hom.app a).base = 𝟙 T ≫ γ.hom.base :=
          congrArg CoGrothendieck.Hom.base h
        rw [hbase] at h'
        exact (Category.id_comp _).symm.trans (h'.symm.trans (Category.comp_id _))
      obtain ⟨φ, hφ⟩ := exists_vertical k β.hom _ rfl
      obtain ⟨ψ, hψ⟩ := exists_vertical p γ.hom _ hs
      have := (hF T).all_isIso φ
      have := (hH T).all_isIso ψ
      refine ⟨(Y.map β.hom.base.op.toLoc).toFunctor.obj a.fiber,
        ⟨(CategoricalPullback.mkIso (asIso φ) (asIso ψ) ?_).symm⟩⟩
      change (f.app ⟨op T⟩).toFunctor.map φ ≫ j.hom.toNatTrans.app _ =
        z.iso.hom ≫ (g.app ⟨op T⟩).toFunctor.map ψ
      refine eq_of_comp_eq hG ((CoGrothendieck.map g).map ((CoGrothendieck.map p).map
        (CoGrothendieck.cartesianLift a.fiber β.hom.base))) ?_
      have e₁ := η.hom.naturality (CoGrothendieck.cartesianLift a.fiber β.hom.base)
      have e₂ := map_ι f T φ
      have e₃ := map_ι g T ψ
      have e₄ := hj ((Y.map β.hom.base.op.toLoc).toFunctor.obj a.fiber)
      calc _ = ((CoGrothendieck.map f).map ((CoGrothendieck.ι F T).map φ) ≫
              η.hom.app (CoGrothendieck.domainCartesianLift a.fiber β.hom.base)) ≫
            (CoGrothendieck.map g).map ((CoGrothendieck.map p).map
              (CoGrothendieck.cartesianLift a.fiber β.hom.base)) := by
            refine congrArg (· ≫ _) (((CoGrothendieck.ι G T).map_comp _ _).trans ?_)
            exact congrArg₂ (· ≫ ·) e₂.symm e₄
        _ = (CoGrothendieck.map f).map β.hom ≫ η.hom.app a := by
            refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁.symm).trans ?_)
            refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.hom.app a) ?_)
            exact ((CoGrothendieck.map f).map_comp _ _).symm.trans
              (congrArg (CoGrothendieck.map f).map hφ)
        _ = _ := by
            refine h.trans ((congrArg (_ ≫ ·) ((congrArg (CoGrothendieck.map g).map hψ.symm).trans
              ((CoGrothendieck.map g).map_comp _ _))).trans ?_)
            refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
            exact (congrArg (_ ≫ ·) e₃).trans ((CoGrothendieck.ι G T).map_comp _ _).symm
  refine ⟨TwoCartesianSquareAt.mk
    { isGroupoidValued_source := hF
      isGroupoidValued_target := hG
      isGroupoidValued_base := hH
      apex := Y
      fst := k
      snd := p
      comm := cell
      isEquivalence := fun T => key T.unop _ fun y =>
        (congrArg (fun m => (CoGrothendieck.ι G T.unop).map (m.toNatTrans.app y))
          (StrongTrans.isoApp_hom cell ⟨T⟩)).trans (hη T.unop y) } rfl HEq.rfl HEq.rfl, ?_⟩
  exact TwoCartesianSquareAt.comm_mk_self _ _ _ _

end HodgeAtoms.Stack
