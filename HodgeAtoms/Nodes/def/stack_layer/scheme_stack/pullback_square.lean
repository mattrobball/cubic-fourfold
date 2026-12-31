module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal

/-! # The square of stacks given by a Cartesian square of schemes -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)
local notation "h[" S "]" => StackInGroupoids.toSchPseudofunctor (schemeStack S)

/-- A Cartesian square of schemes is a 2-Cartesian square of the stacks they represent. -/
theorem nonempty_twoCartesianSquareAt_schemeStackMap {W A B S : Scheme.{0}} {a : W ⟶ A}
    {b : W ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (h : IsPullback a b f g) :
    Nonempty (TwoCartesianSquareAt (schemeStackMap f) (schemeStackMap g)
      (schemeStackMap a) (schemeStackMap b)) := by
  have hom {X : Scheme.{0}} {T : Scheme.{0}} (x y : h[X].obj ⟨op T⟩)
      (e : x.down.as = y.down.as) : Nonempty (x ⟶ y) := by
    obtain ⟨⟨x⟩⟩ := x
    obtain ⟨⟨y⟩⟩ := y
    obtain rfl : x = y := e
    exact ⟨𝟙 _⟩
  have hinv {X : Scheme.{0}} {T : Scheme.{0}} (x y : h[X].obj ⟨op T⟩) (e : x ⟶ y) :
      IsIso e := ((schemeStack X).isGroupoid T).all_isIso e
  have thin {X : Scheme.{0}} {T : Scheme.{0}} {x y : h[X].obj ⟨op T⟩} (k l : x ⟶ y) : k = l :=
    hom_schemeFibre_eq k l
  let σ : (schemeStackMap a ≫ schemeStackMap f : h[W] ⟶ h[S]) ≅
      schemeStackMap b ≫ schemeStackMap g :=
    strongTransIsoSchemeStackOfObjEq fun T x =>
      show (x.down.as ≫ a) ≫ f = (x.down.as ≫ b) ≫ g by
        rw [Category.assoc, Category.assoc, h.w]
  refine ⟨TwoCartesianSquareAt.mk
    { isGroupoidValued_source := (schemeStack A).isGroupoid
      isGroupoidValued_target := (schemeStack S).isGroupoid
      isGroupoidValued_base := (schemeStack B).isGroupoid
      apex := h[W]
      fst := schemeStackMap a
      snd := schemeStackMap b
      comm := σ
      isEquivalence := fun T => ?_ } rfl HEq.rfl HEq.rfl⟩
  change (squareComparison fib[schemeStackMap a,⟨T⟩] fib[schemeStackMap b,⟨T⟩]
    fib[schemeStackMap f,⟨T⟩] fib[schemeStackMap g,⟨T⟩] cell[σ,⟨T⟩]).IsEquivalence
  obtain ⟨T⟩ := T
  refine { faithful := ⟨fun _ => thin _ _⟩, full := ⟨fun {x y} m => ?_⟩, essSurj := ⟨fun z => ?_⟩ }
  · have h1 : x.down.as ≫ a = y.down.as ≫ a := Discrete.eq_of_hom m.fst
    have h2 : x.down.as ≫ b = y.down.as ≫ b := Discrete.eq_of_hom m.snd
    obtain ⟨k⟩ := hom x y (h.hom_ext h1 h2)
    exact ⟨k, CategoryTheory.Limits.CategoricalPullback.hom_ext (thin _ _) (thin _ _)⟩
  · have hz : z.fst.down.as ≫ f = z.snd.down.as ≫ g := Discrete.eq_of_hom z.iso.hom
    let x : h[W].obj ⟨op T⟩ := ⟨⟨h.lift z.fst.down.as z.snd.down.as hz⟩⟩
    obtain ⟨k⟩ := hom (fib[schemeStackMap a,⟨op T⟩].obj x) z.fst (h.lift_fst _ _ hz)
    obtain ⟨l⟩ := hom (fib[schemeStackMap b,⟨op T⟩].obj x) z.snd (h.lift_snd _ _ hz)
    have := hinv _ _ k
    have := hinv _ _ l
    exact ⟨x, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso (asIso k) (asIso l) (thin _ _)⟩⟩

end HodgeAtoms
