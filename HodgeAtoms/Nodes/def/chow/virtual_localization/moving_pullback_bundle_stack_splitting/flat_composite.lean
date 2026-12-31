module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas

public section

open CategoryTheory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compose a flat pullback with a class already identified, up to degree transport,
as a flat pullback. The composite and its relative dimension may be given separately. -/
theorem flatPullback_comp_of_heq
    {K : Type u} [Field K] {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z) (p : StackOver.Hom X Z)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (hp : IsFlatMorphismDMStacks p.left) (r s t : ℕ)
    (df : IsPureRelativeDimensionDMStacks f.left r)
    (dg : IsPureRelativeDimensionDMStacks g.left s)
    (dp : IsPureRelativeDimensionDMStacks p.left t)
    (hcomp : f.left.vcomp g.left = p.left) (hd : s + r = t)
    (i j : ℤ) (hj : i + (s : ℤ) = j) (x : rationalChowGroup Z.X i)
    (y : rationalChowGroup Y.X j) (hy : HEq (rationalChowFlatPullback hY hZ g hg s dg i x) y) :
    HEq (rationalChowFlatPullback hX hY f hf r df j y)
      (rationalChowFlatPullback hX hZ p hp t dp i x) := by
  subst j t
  have e : (Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f]) :
      StackOver.Hom X Z) = p := Over.OverMorphism.ext hcomp
  subst p
  obtain ⟨_, _, h⟩ := rationalChowFlatPullback_comp hX hY hZ f g hf hg r s df dg i
  rw [← eq_of_heq hy, ← h x]
  exact rationalChowReindex_heq _ _

end HodgeAtoms.Stack
