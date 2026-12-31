module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition


public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- Proper pushforward along a composite computed through a 2-isomorphism of composites. -/
theorem chowProperPushforward_comp_eq_of_cell {A B D E : StackOver S₀}
    (hA : IsSeparatedDMFiniteType A) (hB : IsSeparatedDMFiniteType B)
    (hD : IsSeparatedDMFiniteType D) (hE : IsSeparatedDMFiniteType E)
    {q : StackOver.Hom A B} {d : StackOver.Hom B D} {e : StackOver.Hom A E} {f : StackOver.Hom E D}
    (hq : IsProperMorphismDMStacks hA hB q) (hd : IsProperMorphismDMStacks hB hD d)
    (he : IsProperMorphismDMStacks hA hE e) (hf : IsProperMorphismDMStacks hE hD f)
    (hcell : Cell(A,D;q.left.vcomp d.left,e.left.vcomp f.left))
    (k : ℤ) (w : rationalChowGroup A.X k) :
    chowProperPushforward ℂ k hB hD d hd (chowProperPushforward ℂ k hA hB q hq w)
      = chowProperPushforward ℂ k hE hD f hf (chowProperPushforward ℂ k hA hE e he w) := by
  have hcomp2 : IsProperMorphismDMStacks hA hD cmp(e,f;A,D) :=
    dmStackProperComposition hA hE hD e f he hf
  have c1 := LinearMap.congr_fun
    (chowProperPushforward_comp_eq_of_iso hA hB hD q d cmp(e,f;A,D) hq hd hcomp2 hcell k) w
  have c2 := LinearMap.congr_fun
    (chowProperPushforward_comp_eq_of_iso hA hE hD e f cmp(e,f;A,D) he hf hcomp2 ⟨Iso.refl _⟩ k) w
  rw [LinearMap.comp_apply] at c1 c2
  exact c1.symm.trans c2

end HodgeAtoms.Stack
