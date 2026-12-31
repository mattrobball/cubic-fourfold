module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.incidence_patch_cover

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

/-- A morphism into the incidence target whose image lies in the preimage of the
distinct-pair open lifts along the distinct-pair open immersion, compatibly with the
structure morphism. -/
theorem exists_incidentPairLift {T X : Scheme.{0}}
    (i : X ⟶ pullback incidenceToBaseP5 incidenceToBaseP5)
    (a : T ⟶ (i ⁻¹ᵁ incidenceOpenP5).toScheme)
    (v : T ⟶ X) (hv : v = a ≫ (i ⁻¹ᵁ incidenceOpenP5).ι) :
    ∃ w : T ⟶ Inc, w ≫ openImmP5 = v ≫ i ∧
      w ≫ structureInc = v ≫ i ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 ≫
        incidenceToBaseP5 := by
  have hh : Set.range (v ≫ i) ⊆ Set.range openImmP5 := by
    rw [hv]
    change _ ⊆ Set.range incidenceOpenP5.ι
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact (a y).property
  refine ⟨IsOpenImmersion.lift openImmP5 (v ≫ i) hh,
    IsOpenImmersion.lift_fac openImmP5 (v ≫ i) hh, ?_⟩
  unfold structureInc
  rw [← Category.assoc, IsOpenImmersion.lift_fac openImmP5 (v ≫ i) hh, Category.assoc]

end HodgeAtoms
