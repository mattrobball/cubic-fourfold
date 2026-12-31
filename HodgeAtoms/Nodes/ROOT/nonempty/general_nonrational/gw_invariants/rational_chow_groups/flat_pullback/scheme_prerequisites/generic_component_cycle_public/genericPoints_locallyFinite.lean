module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Topology.Sober
@[expose] public section
open AlgebraicGeometry
namespace SchemeFundamentalCyclePreparation
/-- On a locally Noetherian scheme the generic points of the irreducible components form a locally
finite set: an affine open neighbourhood is a Noetherian space, so it contains only finitely many
of them. -/
theorem genericPoints_locallyFinite (T : Scheme) [IsLocallyNoetherian T] (z : T) :
    ∃ t ∈ nhds z, (t ∩ genericPoints T).Finite := by
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
  have : IsNoetherianRing Γ(T, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : TopologicalSpace.NoetherianSpace (U : Scheme) := noetherianSpace_of_isAffineOpen U hU
  have hfin : (genericPoints (U : Scheme)).Finite :=
    genericPoints.finite (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents)
  refine ⟨U, U.2.mem_nhds hzU, (hfin.image U.ι).subset ?_⟩
  rintro x ⟨hxU, hx⟩
  obtain ⟨x', rfl⟩ : x ∈ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  refine ⟨x', ?_, rfl⟩
  rw [TauCeti.mem_genericPoints_iff] at hx ⊢
  intro y hy
  exact U.ι.isOpenEmbedding.injective (hx _ (hy.map U.ι.continuous))
end SchemeFundamentalCyclePreparation
