module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Compose flat pullbacks when the first morphism has relative dimension zero. -/
@[blueprint "stack_rational_flat_pullback_comp_zero"]
theorem rationalChowFlatPullback_comp_zero
    {K : Type u} [Field K] {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (s : ℕ) (hfd : IsPureRelativeDimensionDMStacks f.left 0)
    (hgd : IsPureRelativeDimensionDMStacks g.left s) :
    let fg : StackOver.Hom X Z :=
      Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f])
    ∃ (hfg : IsFlatMorphismDMStacks fg.left)
      (hfgd : IsPureRelativeDimensionDMStacks fg.left s),
      ∀ (k : ℤ) (z : rationalChowGroup Z.X k),
        rationalChowFlatPullback hX hZ fg hfg s hfgd k z =
          rationalChowReindex (X := X.X) (Int.add_zero (k + (s : ℤ)))
            (rationalChowFlatPullback hX hY f hf 0 hfd (k + (s : ℤ))
              (rationalChowFlatPullback hY hZ g hg s hgd k z)) := by
  have hComp (k : ℤ) := rationalChowFlatPullback_comp hX hY hZ f g hf hg 0 s hfd hgd k
  obtain ⟨hfg, hfgd, _⟩ := hComp 0
  refine ⟨hfg, hfgd, fun k z => ?_⟩
  obtain ⟨_, _, h⟩ := hComp k
  have cancel {a b : ℤ} (e : a = b) (x : rationalChowGroup X.X a) :
      rationalChowReindex (X := X.X) e.symm (rationalChowReindex e x) = x := by
    subst b
    rfl
  let shift := Int.add_zero (k + (s : ℤ))
  exact (cancel shift.symm _).symm.trans
    (congrArg (rationalChowReindex (X := X.X) shift) (h z))

end HodgeAtoms.Stack
