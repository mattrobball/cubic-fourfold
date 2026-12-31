module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UniversallyInjectiveEtaleCriterion
import StacksFrontier.Topology.Connected.ContractedLocus

/-!
# The fibre over a nonclosed point is universally injective

Let `p : T ⟶ X` be proper with geometrically connected fibres, `T` Noetherian of
topological Krull dimension at most one, and `η` a nonclosed point of `X`. The
fibre morphism `pullback.snd p (X.fromSpecResidueField η) : pullback p _ ⟶ Spec κ(η)`
is universally injective: it is geometrically connected (base change of `p`), and
locally quasi-finite, because its points correspond to the points of `T` over `η`,
each of which is nonclosed in `T` (closedness of `p`), hence a generic point of an
irreducible component of `T` (dimension at most one), and there are finitely many
of those (`T` Noetherian). Then
`AlgebraicGeometry.universallyInjective_of_locallyQuasiFinite_of_geometricallyConnected`
applies. Note `p` itself is not quasi-finite in general, and no finiteness over
closed points is claimed.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The fibre morphism over a nonclosed point of a proper morphism with
geometrically connected fibres, from a Noetherian source of dimension at most
one, is universally injective. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.generic_fibre_universally_injective"]
theorem universallyInjective_pullback_snd_of_isProper_of_nonclosed
    {T X : Scheme.{u}} {p : T ⟶ X} [IsProper p] [GeometricallyConnected p]
    [AlgebraicGeometry.IsNoetherian T] (hdim : topologicalKrullDim ↥T ≤ 1)
    {η : ↥X} (hη : ¬ IsClosed ({η} : Set ↥X)) :
    UniversallyInjective (pullback.snd p (X.fromSpecResidueField η)) := by
  -- A point over `η` is nonclosed in `T`: otherwise its image `{η}` would be closed.
  have hnonclosed : ∀ a : ↥T, p a = η → ¬ IsClosed ({a} : Set ↥T) := by
    intro a ha hclosed
    apply hη
    have himg : IsClosed (p '' ({a} : Set ↥T)) := p.isClosedMap _ hclosed
    rwa [Set.image_singleton, ha] at himg
  -- Hence, in dimension at most one, each point over `η` is a generic point of `T`.
  have hgen : ∀ a : ↥T, p a = η → a ∈ genericPoints ↥T := by
    intro a ha
    rcases Stacks.isClosed_singleton_or_closure_mem_irreducibleComponents hdim a with h | h
    · exact absurd h (hnonclosed a ha)
    · exact h
  have hfin : (⇑p ⁻¹' {η}).Finite :=
    (genericPoints.finite finite_irreducibleComponents_of_isNoetherian).subset
      (fun a ha => hgen a (Set.mem_singleton_iff.mp ha))
  -- The scheme-theoretic fibre has finitely many points, via the fibre homeomorphism.
  have : Finite ↥(⇑p ⁻¹' {η}) := Set.finite_coe_iff.mpr hfin
  have : Finite ↥(pullback p (X.fromSpecResidueField η)) :=
    Finite.of_equiv _ (Scheme.Hom.fiberHomeo p η).toEquiv.symm
  -- The fibre morphism to `Spec κ(η)` is locally quasi-finite: the target has one
  -- point, so every fibre is the whole (finite) fibre scheme.
  have : LocallyQuasiFinite (pullback.snd p (X.fromSpecResidueField η)) := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton _ (fun y => ?_)
    have huniv : ⇑(pullback.snd p (X.fromSpecResidueField η)) ⁻¹' {y} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact Subsingleton.elim _ _
    rw [huniv]
    exact Set.finite_univ
  exact Stacks.AlgebraicGeometry.universallyInjective_of_locallyQuasiFinite_of_geometricallyConnected _

end HodgeAtoms.Stack
