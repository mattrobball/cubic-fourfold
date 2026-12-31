module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "mapT" => Pseudofunctor.CoGrothendieck.map
local notation "incl" => Pseudofunctor.CoGrothendieck.ι

set_option backward.isDefEq.respectTransparency false in
/-- On total categories a Cartesian square lifts vertical comparisons and
vertical arrows, with the comparison equation preserved. -/
theorem IsTwoCartesian.exists_vertical_fibre_lifts {A B C D : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom A B} {p : StackInGroupoids.Hom A C}
    {q : StackInGroupoids.Hom B D} {t : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian k p q t) :
    ∃ N : mapT k ⋙ mapT q ≅ mapT p ⋙ mapT t,
      (∀ x, (N.hom.app x).base = 𝟙 _) ∧
      (∀ (d : B.toSchPseudofunctor.CoGrothendieck)
        (z : C.toSchPseudofunctor.obj ⟨op d.base⟩)
        (e : (mapT q).obj d ⟶ (mapT t).obj ⟨d.base, z⟩), e.base = 𝟙 d.base →
        ∃ (x : A.toSchPseudofunctor.obj ⟨op d.base⟩)
          (a : d ⟶ (mapT k).obj ⟨d.base, x⟩)
          (b : (⟨d.base, z⟩ : C.toSchPseudofunctor.CoGrothendieck) ⟶ (mapT p).obj ⟨d.base, x⟩),
          a.base = 𝟙 d.base ∧ b.base = 𝟙 d.base ∧
          (mapT q).map a ≫ N.hom.app ⟨d.base, x⟩ = e ≫ (mapT t).map b) ∧
      ∀ (V : Scheme.{u}) (x y : A.toSchPseudofunctor.obj ⟨op V⟩)
        (a : (mapT k).obj ⟨V,x⟩ ⟶ (mapT k).obj ⟨V,y⟩)
        (b : (mapT p).obj ⟨V,x⟩ ⟶ (mapT p).obj ⟨V,y⟩),
        a.base = 𝟙 V → b.base = 𝟙 V →
        (mapT q).map a ≫ N.hom.app ⟨V,y⟩ = N.hom.app ⟨V,x⟩ ≫ (mapT t).map b →
        ∃ f : (⟨V,x⟩ : A.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨V,y⟩,
          f.base = 𝟙 V ∧ (mapT k).map f = a := by
  obtain ⟨cell, hcell⟩ := h.exists_lift_isEquivalence
  obtain ⟨N, hn⟩ := exists_iso_map_comp k q p t cell
  refine ⟨N, fun x => congrArg (fun f => f.base) (hn x), ?_, ?_⟩
  · intro d z e he
    obtain ⟨e', rfl⟩ := exists_ι_map_of_base_eq_id e he
    have := D.isGroupoid d.base
    let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q t k p cell).app
      ⟨op d.base⟩).toFunctor
    have : L.IsEquivalence := hcell (op d.base)
    let y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} q t (op d.base) :=
      ⟨d.fiber, z, asIso e'⟩
    let i := (L.objObjPreimageIso y).inv
    refine ⟨L.objPreimage y, (incl B.toSchPseudofunctor d.base).map i.fst,
      (incl C.toSchPseudofunctor d.base).map i.snd, rfl, rfl, ?_⟩
    have h₁ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι q d.base i.fst
    have h₂ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t d.base i.snd
    refine (congrArg₂ (· ≫ ·) h₁ (hn ⟨d.base, L.objPreimage y⟩)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) h₂.symm))
    exact ((incl D.toSchPseudofunctor d.base).map_comp _ _).symm.trans
      ((congrArg (incl D.toSchPseudofunctor d.base).map i.w).trans
        ((incl D.toSchPseudofunctor d.base).map_comp _ _))
  · intro V x y a b ha hb hw
    obtain ⟨a', rfl⟩ := exists_ι_map_of_base_eq_id a ha
    obtain ⟨b', rfl⟩ := exists_ι_map_of_base_eq_id b hb
    let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q t k p cell).app
      ⟨op V⟩).toFunctor
    have : L.IsEquivalence := hcell (op V)
    have h₁ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι q V a'
    have h₂ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t V b'
    have he : (q.app ⟨op V⟩).toFunctor.map a' ≫ (cell.hom.as.app ⟨op V⟩).toNatTrans.app y =
        (cell.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (t.app ⟨op V⟩).toFunctor.map b' := by
      apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
        (F := D.toSchPseudofunctor) V).map_injective
      refine ((incl D.toSchPseudofunctor V).map_comp _ _).trans
        (Eq.trans ?_ ((incl D.toSchPseudofunctor V).map_comp _ _).symm)
      exact (congrArg₂ (· ≫ ·) h₁ (hn ⟨V,y⟩)).symm.trans
        (hw.trans (congrArg₂ (· ≫ ·) (hn ⟨V,x⟩) h₂))
    let m : L.obj x ⟶ L.obj y :=
      ({ fst := a', snd := b', w := he } : Limits.CategoricalPullback.Hom _ _)
    obtain ⟨g, hg⟩ := L.map_surjective m
    have hfst : (k.app ⟨op V⟩).toFunctor.map g = a' :=
      congrArg Limits.CategoricalPullback.Hom.fst hg
    exact ⟨(incl A.toSchPseudofunctor V).map g, rfl,
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι k V g).trans
        (congrArg (incl B.toSchPseudofunctor V).map hfst)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A base change along a scheme point marks each object by an arrow to that
point. Every marking occurs up to vertical comparison, and a vertical arrow
preserving markings lifts to the base change. -/
theorem IsTwoCartesian.exists_trivialization_arrows {S : Scheme.{u}}
    {A B D : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom A B} {p : StackInGroupoids.Hom A (schemeStack S)}
    {q : StackInGroupoids.Hom B D} {t : StackInGroupoids.Hom (schemeStack S) D}
    (h : IsTwoCartesian k p q t) :
    ∃ φ : ∀ x : A.toSchPseudofunctor.CoGrothendieck,
      (mapT q).obj ((mapT k).obj x) ⟶ schemePointObject t,
      (∀ {x y : A.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
        (mapT q).map ((mapT k).map f) ≫ φ y = φ x) ∧
      (∀ (d : B.toSchPseudofunctor.CoGrothendieck)
        (e : (mapT q).obj d ⟶ schemePointObject t),
        ∃ (x : A.toSchPseudofunctor.obj ⟨op d.base⟩) (a : d ⟶ (mapT k).obj ⟨d.base,x⟩),
          a.base = 𝟙 d.base ∧ (mapT q).map a ≫ φ ⟨d.base,x⟩ = e) ∧
      ∀ (V : Scheme.{u}) (x y : A.toSchPseudofunctor.obj ⟨op V⟩)
        (a : (mapT k).obj ⟨V,x⟩ ⟶ (mapT k).obj ⟨V,y⟩),
        a.base = 𝟙 V → (mapT q).map a ≫ φ ⟨V,y⟩ = φ ⟨V,x⟩ →
        ∃ f : (⟨V,x⟩ : A.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨V,y⟩,
          f.base = 𝟙 V ∧ (mapT k).map f = a := by
  obtain ⟨N,hN,ho,ha⟩ := h.exists_vertical_fibre_lifts
  let top : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨S, ⟨⟨𝟙 S⟩⟩⟩
  let μ : ∀ z : (schemeStack S).toSchPseudofunctor.CoGrothendieck, z ⟶ top :=
    fun z => ⟨z.fiber.down.as, ⟨(Category.comp_id _).symm⟩⟩
  have hμ {x y : (schemeStack S).toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y) :
      a ≫ μ y = μ x := schemeStack_arrow_ext _ _ a.fiber.eq.symm
  let φ := fun x => N.hom.app x ≫ (mapT t).map (μ ((mapT p).obj x))
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y f
    have hn : (mapT q).map ((mapT k).map f) ≫ N.hom.app y =
        N.hom.app x ≫ (mapT t).map ((mapT p).map f) := N.hom.naturality f
    dsimp only [φ]
    rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, hμ]
  · intro d e
    let z : (schemeStack S).toSchPseudofunctor.obj ⟨op d.base⟩ := ⟨⟨e.base⟩⟩
    obtain ⟨m, hm, he⟩ := StackBigFlatSite.factor_over _ D.isGroupoid e
      ((mapT t).map (μ ⟨d.base,z⟩)) (𝟙 d.base) (Category.id_comp _)
    obtain ⟨x,a,b,hb,_,hw⟩ := ho d z m hm
    refine ⟨x,a,hb,?_⟩
    dsimp only [φ]
    rw [← Category.assoc, hw, Category.assoc, ← Functor.map_comp, hμ]
    exact he
  · intro V x y a ha' he
    have hbase : ∀ z, (φ z).base = ((mapT p).obj z).fiber.down.as := by
      intro z
      change (N.hom.app z).base ≫ ((mapT p).obj z).fiber.down.as = _
      rw [hN, Category.id_comp]
    have hb := congrArg (fun f => f.base) he
    change a.base ≫ (φ ⟨V,y⟩).base = (φ ⟨V,x⟩).base at hb
    rw [ha', hbase, hbase] at hb
    let b : (mapT p).obj ⟨V,x⟩ ⟶ (mapT p).obj ⟨V,y⟩ := ⟨𝟙 V, ⟨hb.symm⟩⟩
    refine ha V x y a b ha' rfl ?_
    apply eq_of_comp_eq_of_base_eq _ D.isGroupoid _ _ ((mapT t).map (μ ((mapT p).obj ⟨V,y⟩)))
    · change a.base ≫ (N.hom.app ⟨V,y⟩).base = (N.hom.app ⟨V,x⟩).base ≫ 𝟙 V
      rw [ha', hN, hN]
      rfl
    · rw [Category.assoc, Category.assoc, ← Functor.map_comp, hμ]
      exact he

end HodgeAtoms.Stack
