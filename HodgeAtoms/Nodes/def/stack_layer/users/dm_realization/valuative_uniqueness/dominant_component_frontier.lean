module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.InvariantOpenBetween
import StacksFrontier.Topology.Connected.ContractedLocus
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.dominant_component_injective

/-!
# The frontier of a fibre over a closed point has at most one point

Let `r : W ⟶ E` be as in `exists_unique_dominant_irreducibleComponent_injective`, with
`E` also of topological Krull dimension at most one. Over a closed point `x` of `E`, the
frontier of the fibre `r ⁻¹' {x}` is a subsingleton.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The frontier of the fibre of `r` over a closed point of `E` is a subsingleton. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.dominant_component_frontier"]
theorem subsingleton_frontier_preimage_singleton
    {K : Type u} [Field K] {W E : Scheme.{u}} {r : W ⟶ E}
    (g : E ⟶ Spec (.of K))
    [IsProper r] [Surjective r] [GeometricallyConnected r]
    [AlgebraicGeometry.IsNoetherian W] (hdimW : topologicalKrullDim ↥W ≤ 1)
    [Smooth g] [TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 g]
    [AlgebraicGeometry.IsIntegral E] (hdimE : topologicalKrullDim ↥E ≤ 1)
    (hη : ¬ IsClosed ({genericPoint ↥E} : Set ↥E))
    {x : ↥E} (hx : IsClosed ({x} : Set ↥E)) :
    (frontier (r ⁻¹' {x})).Subsingleton := by
  classical
  obtain ⟨T, hT, _himg, hinj, huniq⟩ :=
    exists_unique_dominant_irreducibleComponent_injective (r := r) g hdimW hη
  set F : Set ↥W := r ⁻¹' {x} with hFdef
  have hFclosed : IsClosed F := hx.preimage r.continuous
  have hmemF : ∀ z : ↥W, z ∈ frontier F → z ∈ F := by
    intro z hz
    have hzcl := frontier_subset_closure hz
    rwa [hFclosed.closure_eq] at hzcl
  -- Every frontier point lies in the dominant component `T`.
  have hmemT : ∀ z : ↥W, z ∈ frontier F → z ∈ T := by
    intro z hz
    have hzF : z ∈ F := hmemF z hz
    have hrz : r z = x := Set.mem_singleton_iff.mp hzF
    have hzcompl : z ∈ closure Fᶜ := by
      have h2 : z ∈ frontier Fᶜ := by rwa [frontier_compl]
      exact frontier_subset_closure h2
    let U : W.Opens := ⟨Fᶜ, hFclosed.isOpen_compl⟩
    have hzrange : z ∈ closure (Set.range ⇑U.ι) := by
      rw [Scheme.Opens.range_ι]
      exact hzcompl
    obtain ⟨v, hv⟩ := Stacks.AlgebraicGeometry.exists_specializes_of_mem_closure_range U.ι hzrange
    set u : ↥W := U.ι v with hu
    have hu_notF : u ∉ F := v.2
    have hspec : r u ⤳ x := by
      have h := hv.map r.continuous
      rwa [hrz] at h
    have hru_ne : r u ≠ x := fun h => hu_notF (Set.mem_singleton_iff.mpr h)
    have hnotclosed : ¬ IsClosed ({r u} : Set ↥E) := by
      intro hc
      apply hru_ne
      have hxmem : x ∈ closure ({r u} : Set ↥E) :=
        specializes_iff_mem_closure.mp hspec
      rw [hc.closure_eq] at hxmem
      exact (Set.mem_singleton_iff.mp hxmem).symm
    have hC : closure ({r u} : Set ↥E) ∈ irreducibleComponents ↥E := by
      rcases Stacks.isClosed_singleton_or_closure_mem_irreducibleComponents hdimE (r u) with h | h
      · exact absurd h hnotclosed
      · exact h
    have hCuniv : closure ({r u} : Set ↥E) = Set.univ := by
      rw [irreducibleComponents_eq_singleton] at hC
      exact Set.mem_singleton_iff.mp hC
    have huS : u ∈ ⋃₀ irreducibleComponents ↥W := by
      rw [sUnion_irreducibleComponents]
      exact Set.mem_univ u
    obtain ⟨T', hT', huT'⟩ := Set.mem_sUnion.mp huS
    have hdense : Dense (r '' T') := by
      have hclosedimg : IsClosed (r '' T') :=
        r.isClosedMap T' (isClosed_of_mem_irreducibleComponents T' hT')
      have hsub : closure ({r u} : Set ↥E) ⊆ r '' T' :=
        closure_minimal (Set.singleton_subset_iff.mpr ⟨u, huT', rfl⟩) hclosedimg
      rw [hCuniv] at hsub
      have himguniv : r '' T' = Set.univ :=
        le_antisymm (Set.subset_univ _) hsub
      rw [himguniv]
      exact dense_univ
    have hT'eq : T' = T := huniq T' hT' hdense
    have hzcl : z ∈ closure ({u} : Set ↥W) := specializes_iff_mem_closure.mp hv
    have hzT' : z ∈ T' :=
      closure_minimal (Set.singleton_subset_iff.mpr huT')
        (isClosed_of_mem_irreducibleComponents T' hT') hzcl
    rwa [hT'eq] at hzT'
  intro z hz w hw
  have hzT : z ∈ T := hmemT z hz
  have hwT : w ∈ T := hmemT w hw
  have hrz : r z = x := Set.mem_singleton_iff.mp (hmemF z hz)
  have hrw : r w = x := Set.mem_singleton_iff.mp (hmemF w hw)
  exact hinj hzT hwT (hrz.trans hrw.symm)

end HodgeAtoms.Stack
