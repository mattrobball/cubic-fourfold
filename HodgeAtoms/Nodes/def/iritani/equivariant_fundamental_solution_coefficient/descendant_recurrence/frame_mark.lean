module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "M" => Pseudofunctor.CoGrothendieck.map
variable {U Q D : StackInGroupoids.{u}}
  (j : StackInGroupoids.Hom U Q) (P : StackFiniteLocallyFreeModule Q)
  (s : ∀ x : U.toSchPseudofunctor.CoGrothendieck, P.carrier.val.obj (op ((M j).obj x)))
  (hs : ∀ {x y : U.toSchPseudofunctor.CoGrothendieck} (b : x ⟶ y), P.carrier.val.map ((M j).map b).op (s y) = s x)

include hs in
/-- A frame nonvanishing on field objects stays nonzero when pulled along
an arbitrary field arrow in the ambient stack. -/
theorem frame_pullback_ne_zero
    (hn : ∀ (K : Type u) [Field K]
      (x : U.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      s ⟨Spec (CommRingCat.of K),x⟩ ≠ 0)
    {F : Type u} [Field F]
    (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩)
    (y : U.toSchPseudofunctor.CoGrothendieck) (f : (⟨Spec (CommRingCat.of F),z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ (M j).obj y) :
    P.carrier.val.map f.op (s y) ≠ 0 := by
  let V := Spec (CommRingCat.of F)
  let x := (U.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj y.fiber
  let a : (⟨V,x⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ y := ⟨f.base, 𝟙 _⟩
  obtain ⟨b,_,hb⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid ((M j).map a) f
    (𝟙 V) (Category.id_comp _)
  intro he
  apply hn F x
  have hh := hs a
  rw [← hb] at hh
  have hc : P.carrier.val.map (b ≫ f).op (s y) =
      P.carrier.val.map b.op (P.carrier.val.map f.op (s y)) :=
    ConcreteCategory.congr_hom (P.carrier.val.presheaf.map_comp f.op b.op) (s y)
  rw [hc,he] at hh
  exact hh.symm.trans (map_zero (P.carrier.val.presheaf.map b.op).hom)

include hs in
/-- If all vertical comparisons respecting a marking lift to the framed
stack, pullbacks of the frame agree whenever the induced markings do. -/
theorem frame_eq_of_marking_eq (q : StackInGroupoids.Hom Q D) (d : D.toSchPseudofunctor.CoGrothendieck)
    (φ : ∀ x : U.toSchPseudofunctor.CoGrothendieck, (M q).obj ((M j).obj x) ⟶ d)
    (hφ : ∀ {x y : U.toSchPseudofunctor.CoGrothendieck} (b : x ⟶ y), (M q).map ((M j).map b) ≫ φ y = φ x)
    (lift : ∀ (V : Scheme.{u}) (x y : U.toSchPseudofunctor.obj ⟨op V⟩)
      (a : (M j).obj ⟨V,x⟩ ⟶ (M j).obj ⟨V,y⟩),
      a.base = 𝟙 V → (M q).map a ≫ φ ⟨V,y⟩ = φ ⟨V,x⟩ →
      ∃ b : (⟨V,x⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨V,y⟩, (M j).map b = a)
    (y : U.toSchPseudofunctor.CoGrothendieck) (z : Q.toSchPseudofunctor.CoGrothendieck) (f g : z ⟶ (M j).obj y)
    (he : (M q).map f ≫ φ y = (M q).map g ≫ φ y) :
    P.carrier.val.map f.op (s y) = P.carrier.val.map g.op (s y) := by
  let V := z.base
  let x := (U.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj y.fiber
  let x' := (U.toSchPseudofunctor.map g.base.op.toLoc).toFunctor.obj y.fiber
  let a : (⟨V,x⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ y := ⟨f.base, 𝟙 _⟩
  let a' : (⟨V,x'⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ y := ⟨g.base, 𝟙 _⟩
  obtain ⟨b,hb,eb⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid ((M j).map a) f
    (𝟙 V) (Category.id_comp _)
  obtain ⟨c,hc,ec⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid (b ≫ g) ((M j).map a')
    (𝟙 V) (by change 𝟙 V ≫ g.base = b.base ≫ g.base; rw [hb]; rfl)
  have hm : (M q).map c ≫ φ ⟨V,x'⟩ = φ ⟨V,x⟩ := by
    rw [← hφ a', ← Category.assoc, ← Functor.map_comp, ec, Functor.map_comp,
      Category.assoc, ← he, ← Category.assoc, ← Functor.map_comp, eb, hφ]
  obtain ⟨u,hu⟩ := lift V x x' c hc hm
  have eu : b ≫ g = (M j).map (u ≫ a') := by rw [Functor.map_comp,hu,ec]
  obtain ⟨r,_,er⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid (𝟙 z) b
    (𝟙 V) (by change 𝟙 V ≫ b.base = 𝟙 V; rw [hb, Category.id_comp])
  have aux (p : z ⟶ (M j).obj y) (t : (⟨V,x⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ y)
      (h : b ≫ p = (M j).map t) :
      P.carrier.val.map p.op (s y) = P.carrier.val.map r.op (s ⟨V,x⟩) := by
    have hp : p = r ≫ (M j).map t := by rw [← h, ← Category.assoc, er, Category.id_comp]
    rw [hp]
    exact (ConcreteCategory.congr_hom (P.carrier.val.presheaf.map_comp
      ((M j).map t).op r.op) (s y)).trans (congrArg (P.carrier.val.map r.op) (hs t))
  exact (aux f a eb).trans (aux g (u ≫ a') eu).symm

end HodgeAtoms.Stack
