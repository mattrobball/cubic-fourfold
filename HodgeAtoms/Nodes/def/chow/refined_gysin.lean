module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_normal_cone_embedding
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The normal-cone bundle virtual pullback of the cone embedding carried by a refined Gysin
diagram. -/
def RefinedGysinGeometry.gysin {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (F : RefinedGysinGeometry i g d hW) (hZ : IsSeparatedDMFiniteType Z) (a : ℤ) :
    rationalChowGroup Z.X a →ₗ[ℚ]
      rationalChowGroup (StackOver.twoFibreProduct g i).X (a - (d : ℤ)) :=
  normalConeBundleVirtualPullback F.toNormalConeEmbeddingInBundle hZ a

/-- Refined Gysin pullback on rational Chow groups for the test map `g`.
The three factors are deformation specialization, the conormal-induced cone embedding's
proper pushforward into the pulled-back normal bundle (pinned on étale charts by
`RefinedGysinGeometry.chartConormalCompatibility` and `pullbackBundleUniversal`), and
the inverse of vector-bundle flat pullback. -/
@[blueprint "chow_refined_gysin", no_expose]
def refinedGysin {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left) (a : ℤ) :
    rationalChowGroup Z.X a →ₗ[ℚ]
      rationalChowGroup (StackOver.twoFibreProduct g i).X (a - (d : ℤ)) :=
  (Classical.choice (private_decl% (refinedGysinGeometry_nonempty hY' hY hZ i g d hi))).gysin hZ a

end HodgeAtoms.Stack
