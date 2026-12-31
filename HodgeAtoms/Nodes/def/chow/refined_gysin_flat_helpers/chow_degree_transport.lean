module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback of rational Chow classes does not depend on the chosen natural number for the
pure relative dimension, up to the reindexing that identifies the output degrees. -/
theorem rationalChowFlatPullback_dimension_transport {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    {m n : ℕ} (h : m = n)
    (hm : IsPureRelativeDimensionDMStacks f.left m)
    (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (x : rationalChowGroup Y.X k) :
    rationalChowReindex (X := X.X) (show k + (m : ℤ) = k + (n : ℤ) by rw [h])
        (rationalChowFlatPullback hX hY f hf m hm k x) =
      rationalChowFlatPullback hX hY f hf n hn k x := by
  subst h
  rfl

end HodgeAtoms.Stack
