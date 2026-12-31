module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_extension_closed
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace HodgeAtoms.Stack

/-- An étale morphism to a closed subscheme extends, near a given point of its source, to an
étale morphism to the ambient scheme, and the source is the inverse image of the subscheme. -/
theorem regularSpecialization_affineEtaleExtension {U P V : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] (h : V ⟶ U) [Etale h] (v : V) :
    ∃ (V₀ P' : Scheme.{u}) (a : V₀ ⟶ V) (i' : V₀ ⟶ P') (r : P' ⟶ P),
      IsOpenImmersion a ∧ v ∈ Set.range a ∧ IsClosedImmersion i' ∧ Etale r ∧
        IsPullback i' (a ≫ h) r i ∧ IsAffine V₀ ∧ IsAffine P' := by
  obtain ⟨W, Y, a, j, r, ha, ⟨w, hw⟩, hj, hr, sq⟩ :=
    exists_etale_extension_of_isClosedImmersion i h v
  obtain ⟨T, hT, hwT, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := j w) (U := ⊤) trivial
  have pb := (isPullback_morphismRestrict j T).paste_vert sq
  rw [← Category.assoc] at pb
  refine ⟨_, _, (j ⁻¹ᵁ T).ι ≫ a, j ∣_ T, T.ι ≫ r, inferInstance,
    ⟨⟨w, hwT⟩, hw⟩, MorphismProperty.of_isPullback pb.flip ‹_›, inferInstance, pb,
    hT.preimage j, hT⟩

end HodgeAtoms.Stack
