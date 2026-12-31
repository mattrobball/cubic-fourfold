module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiFinite
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.InvariantAffineOpenQuasiFinite
import StacksFrontier.AlgebraicGeometry.Groupoids.More.Properties.FiniteGroupoidThickening
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Scheme-level invariant affine open for a groupoid scheme: for a groupoid scheme `G` over `S`
with finite locally free source and target, where its object scheme has a separated locally
quasi-finite morphism of locally finite type to an affine scheme, the image point of a field
point of the object scheme has an invariant affine open neighbourhood (Stacks Project Tags 07S0
and 03JE, in the groupoid form, not only for equivalence relations). -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_scheme"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openScheme
    {S Y : Scheme.{u}} [IsAffine Y] (G : Stacks.Groupoids.GroupoidScheme S)
    [Stacks.Morphisms.IsFiniteLocallyFree G.source.left]
    [Stacks.Morphisms.IsFiniteLocallyFree G.target.left]
    (f : G.objects.left ⟶ Y) [IsSeparated f] [LocallyQuasiFinite f] [LocallyOfFiniteType f]
    {κ' : Scheme.{u}} (hκ' : IsSpecOfField κ') (z : κ' ⟶ G.objects.left) :
    ∃ W : G.objects.left.Opens, IsAffineOpen W ∧ (∀ y : κ', z.base y ∈ W) ∧
      ∀ r : G.arrows.left, G.source.left.base r ∈ W ↔ G.target.left.base r ∈ W := by
  obtain ⟨hsub, ⟨y0⟩⟩ := isSpecOfField_subsingleton hκ'
  haveI := hsub
  obtain ⟨W, hWinv, hWaff, hxW⟩ :=
    Stacks.AlgebraicGeometry.GroupoidScheme.exists_isInvariantOpen_isAffineOpen_mem_of_quasiFinite
      G f (z.base y0)
  refine ⟨W, hWaff, fun y => ?_, fun r =>
    Stacks.AlgebraicGeometry.mem_invariantSet_source_iff_target G hWinv r⟩
  have hy : y = y0 := Subsingleton.elim y y0
  rw [hy]
  exact hxW

end HodgeAtoms.Stack
