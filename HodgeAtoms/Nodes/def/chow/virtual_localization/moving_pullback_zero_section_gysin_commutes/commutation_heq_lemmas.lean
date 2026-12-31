module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

/-- A rational Chow class is homogeneously equal to its reindexing along any equality of
degrees. -/
theorem rationalChowReindex_heq {X : StackInGroupoids.{u}} {m n : ℤ} (h : m = n)
    (x : rationalChowGroup X m) : HEq (rationalChowReindex h x) x := by
  subst h
  rw [rationalChowReindex_rfl]

/-- Homogeneous equality of inputs and of degrees gives homogeneous equality of the
normal-cone virtual pullbacks. -/
theorem normalConeBundleVirtualPullback_heq {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (hZ : IsSeparatedDMFiniteType Z)
    {a a' : ℤ} (h : a = a')
    {x : rationalChowGroup Z.X a} {x' : rationalChowGroup Z.X a'} (hx : HEq x x') :
    HEq (normalConeBundleVirtualPullback G hZ a x)
      (normalConeBundleVirtualPullback G hZ a' x') := by
  subst h
  rw [eq_of_heq hx]

end HodgeAtoms
