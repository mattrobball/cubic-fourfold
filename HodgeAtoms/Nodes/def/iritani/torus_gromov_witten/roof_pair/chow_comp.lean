module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback_comp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Bijectivity of rational Chow pullback is preserved under composition. -/
theorem rationalChowFlatPullback_bijective_comp
    {K : Type u} [Field K] {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (r s : ℕ)
    (df : IsPureRelativeDimensionDMStacks f.left r)
    (dg : IsPureRelativeDimensionDMStacks g.left s)
    (bf : ∀ k, Function.Bijective (rationalChowFlatPullback hX hY f hf r df k))
    (bg : ∀ k, Function.Bijective (rationalChowFlatPullback hY hZ g hg s dg k)) :
    let fg : StackOver.Hom X Z :=
      Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f])
    ∃ (h : IsFlatMorphismDMStacks fg.left) (d : IsPureRelativeDimensionDMStacks fg.left (s + r)),
      ∀ k, Function.Bijective (rationalChowFlatPullback hX hZ fg h (s + r) d k) := by
  intro fg
  obtain ⟨h,d,_⟩ := rationalChowFlatPullback_comp hX hY hZ f g hf hg r s df dg 0
  refine ⟨h,d,fun k => ?_⟩
  obtain ⟨_,_,hc⟩ := rationalChowFlatPullback_comp hX hY hZ f g hf hg r s df dg k
  let j := LinearEquiv.cast (R := ℚ) (M := rationalChowGroup X.X)
    (show k + ((s + r : ℕ) : ℤ) = k + s + r by omega)
  constructor
  · intro x y hxy
    apply (bg k).1
    apply (bf (k + s)).1
    rw [← hc, ← hc, hxy]
  · intro z
    obtain ⟨y,hy⟩ := (bf (k + s)).2 (j z)
    obtain ⟨x,hx⟩ := (bg k).2 y
    refine ⟨x,j.injective ?_⟩
    exact (hc x).trans ((congrArg (rationalChowFlatPullback hX hY f hf r df (k + s)) hx).trans hy)

end HodgeAtoms.Stack
