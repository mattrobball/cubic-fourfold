module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_length
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_range
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import TauCeti.Topology.Sober
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack

open Classical in
/-- The reduced closures taken in the ambient scheme give the component
decomposition of the strict divisor, with its generic length weights. -/
theorem regularSpecialization_strictComponents {A Y : Scheme.{0}}
    [IsLocallyNoetherian A] (i : A ⟶ Y) [IsClosedImmersion i]
    [Fintype (genericPoints A)] :
    let B := fun j : genericPoints A => cycleComponent Y (i j.val)
    ∃ (e : ∀ j, B j ⟶ A) (_ : ∀ j, IsClosedImmersion (e j)),
      (∀ j, e j ≫ i = cycleComponentι Y (i j.val)) ∧
      (∀ j, e j (genericPoint _) = j.val) ∧
      ∀ x ∈ genericPoints A, genericComponentLengthCycle A x =
        ∑ j, genericComponentLengthCycle A j.val * (if x ∈ Set.range (e j).base then 1 else 0) := by
  intro B
  have maps (j : genericPoints A) : ∃ e : B j ⟶ A, e ≫ i = cycleComponentι Y (i j.val) := by
    have h : Set.range (cycleComponentι Y (i j.val)) ⊆ Set.range i := by
      rw [range_cycleComponentι]
      exact closure_minimal (Set.singleton_subset_iff.mpr ⟨j.val, rfl⟩) i.isClosedEmbedding.isClosed_range
    have hk := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset i _ h
    exact ⟨IsClosedImmersion.lift i _ hk, IsClosedImmersion.lift_fac _ _ _⟩
  choose e he using maps
  have gen (j : genericPoints A) : e j (genericPoint _) = j.val := by
    apply i.isClosedEmbedding.injective
    change (e j ≫ i) (genericPoint _) = _
    rw [he]
    exact Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _
  refine ⟨e, fun j => ?_, he, gen, ?_⟩
  · have : IsClosedImmersion (e j ≫ i) := by rw [he]; infer_instance
    exact IsClosedImmersion.of_comp _ i
  intro x hx
  rw [Finset.sum_eq_single (⟨x, hx⟩ : genericPoints A)]
  · rw [ite_eq_left (show x ∈ Set.range (e ⟨x, hx⟩).base from ⟨genericPoint _, gen _⟩), mul_one]
  · intro j _ hj
    rw [ite_eq_right, mul_zero]
    rintro ⟨z, hz⟩
    apply hj
    apply Subtype.ext
    rw [← gen]
    apply (TauCeti.mem_genericPoints_iff.mp hx)
    rw [← hz]
    exact (genericPoint_specializes z).map (e j).continuous
  · simp

end HodgeAtoms.Stack
