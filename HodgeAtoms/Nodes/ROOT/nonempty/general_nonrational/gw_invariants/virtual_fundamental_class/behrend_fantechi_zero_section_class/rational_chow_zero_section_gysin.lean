module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The inverse of flat pullback along the projection of the given rank-`r` vector bundle. -/
@[blueprint "dm_rational_chow_zero_section_gysin"]
def rationalChowZeroSectionGysin
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (_hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (_hf : IsFlatMorphismDMStacks π.left) (_hr : IsPureRelativeDimensionDMStacks π.left r)
      (d : ℤ),
        rationalChowGroup V.X (d + (r : ℤ)) →ₗ[ℚ] rationalChowGroup X.X d := by
  intro V π hV hf hr d
  exact (LinearEquiv.ofBijective (rationalChowFlatPullback hV hX π hf r hr d)
    (private_decl% (rationalChowVectorBundleHomotopy X hX r E bundle hV hf hr d))).symm.toLinearMap

end HodgeAtoms.Stack
