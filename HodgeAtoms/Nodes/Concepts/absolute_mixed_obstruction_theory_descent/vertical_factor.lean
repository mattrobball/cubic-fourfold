module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import StacksFrontier.CategoryTheory.Sites.Simplicial.TotalContinuousMorphism
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι)
namespace HodgeAtoms.Stack

universe u

/-- Arrows to a common target over the same test map differ by a
unique comparison in the source fibre, also after a full faithful functor. -/
theorem verticalFactorThroughTest {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    {D : Type*} [Category* D] (J : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [J.Full] [J.Faithful]
    {x y : X.toSchPseudofunctor.obj ⟨op T⟩}
    {z : X.toSchPseudofunctor.CoGrothendieck}
    (f : J.obj ⟨T, x⟩ ⟶ J.obj z) (g : J.obj ⟨T, y⟩ ⟶ J.obj z)
    (h : (J.preimage f).base = (J.preimage g).base) :
    ∃! k : x ⟶ y, J.map ((ι X.toSchPseudofunctor T).map k) ≫ g = f := by
  let F := X.toSchPseudofunctor
  have vf (a : (⟨T, x⟩ : F.CoGrothendieck) ⟶ z)
      (b : (⟨T, y⟩ : F.CoGrothendieck) ⟶ z) (hb : a.base = b.base) :
      ∃ k : x ⟶ y, (ι F T).map k ≫ b = a := by
    obtain ⟨p, r⟩ := a
    obtain ⟨q, s⟩ := b
    obtain rfl : p = q := hb
    have := X.isGroupoid T
    have : IsIso s := inferInstance
    refine ⟨r ≫ inv s, ?_⟩
    exact (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_mk
      (F := F) T (r ≫ inv s) (Y := z) p s).trans
      (congrArg (fun l => (⟨p, l⟩ : (⟨T, x⟩ : F.CoGrothendieck) ⟶ z)) ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (IsIso.inv_hom_id s)).trans (Category.comp_id r))))
  obtain ⟨k, hk⟩ := vf (J.preimage f) (J.preimage g) h
  have hJ (l : x ⟶ y) : J.map ((ι F T).map l ≫ J.preimage g) = J.map ((ι F T).map l) ≫ g :=
    (J.map_comp _ _).trans (congrArg (_ ≫ ·) (J.map_preimage g))
  refine ⟨k, (hJ k).symm.trans ((congrArg J.map hk).trans (J.map_preimage f)), ?_⟩
  intro l hl
  have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := F) T
  apply (ι F T).map_injective
  apply eq_of_comp_eq_of_base_eq F X.isGroupoid ((ι F T).map l) ((ι F T).map k) (J.preimage g) rfl
  exact (J.map_injective ((hJ l).trans (hl.trans (J.map_preimage f).symm))).trans hk.symm

end HodgeAtoms.Stack
