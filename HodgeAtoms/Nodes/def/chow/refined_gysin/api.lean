module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import all HodgeAtoms.Nodes.«def».chow.refined_gysin

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The refined Gysin maps of a regular closed immersion for a test map are, in every degree, the
virtual pullbacks of one refined Gysin diagram. -/
theorem refinedGysin_eq_gysin {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left) :
    ∃ F : RefinedGysinGeometry i g d (twoFibreProduct_dmFiniteType hY' hY hZ i g),
      ∀ a : ℤ, refinedGysin hY' hY hZ i g d hi a =
        normalConeBundleVirtualPullback F.toNormalConeEmbeddingInBundle hZ a :=
  ⟨_, fun _ => by rfl⟩

end HodgeAtoms.Stack
