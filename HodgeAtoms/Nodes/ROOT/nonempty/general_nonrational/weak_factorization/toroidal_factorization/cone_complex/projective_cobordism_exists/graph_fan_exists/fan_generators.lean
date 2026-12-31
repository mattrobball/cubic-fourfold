module

public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.ray_pair

/-!
# The generators of a regular fan

The primitive lattice vectors whose rays are cones of a regular fan are finitely many. Those in one
cone of the fan span the cone, and every set of them spans a cone of the fan.
-/

public section

namespace HodgeAtoms

open TauCeti TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}
  {σ : PointedCone ℝ V}

/-- A fan has finitely many primitive ray generators. -/
theorem fanGenerators_finite (Φ : Fan i) :
    {a : N | IsPrimitive a ∧ PointedCone.hull ℝ {i a} ∈ Φ.cones}.Finite :=
  Set.Finite.of_injOn (f := fun a => PointedCone.hull ℝ {i a}) (fun _ ha => ha.2)
    (fun _ ha _ hb h => eq_of_hull_singleton_eq Φ.lattice ha.1 hb.1 h) Φ.finite_cones

private theorem fanGenerators_eq_range (hΦ : Φ.IsRegular) (hσ : σ ∈ Φ.cones) :
    {a : N | (IsPrimitive a ∧ PointedCone.hull ℝ {i a} ∈ Φ.cones) ∧ i a ∈ σ} =
      Set.range (primitiveGenerator Φ.lattice (Fan.isRegular_iff.1 hΦ _ hσ).toIsToricCone) := by
  ext a
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact exists_primitiveGenerator_eq hσ h1 h2 h3
  · rintro ⟨ρ, rfl⟩
    refine ⟨⟨primitiveGenerator_isPrimitive _ _ ρ, hull_primitiveGenerator_mem hσ ρ⟩, ?_⟩
    exact ρ.val.isFaceOf.le (primitiveGenerator_mem _ _ ρ)

/-- A cone of a regular fan is spanned by the generators in it. -/
theorem hull_fanGenerators (hΦ : Φ.IsRegular) (hσ : σ ∈ Φ.cones) :
    PointedCone.hull ℝ
      (i '' {a : N | (IsPrimitive a ∧ PointedCone.hull ℝ {i a} ∈ Φ.cones) ∧ i a ∈ σ}) = σ := by
  rw [fanGenerators_eq_range hΦ hσ]
  exact IsToricCone.hull_primitiveGenerator Φ.lattice _

/-- Any set of generators in one cone of a regular fan spans a cone of the fan. -/
theorem hull_mem_of_subset_fanGenerators (hΦ : Φ.IsRegular) (hσ : σ ∈ Φ.cones) {A : Set N}
    (hA : A ⊆ {a : N | (IsPrimitive a ∧ PointedCone.hull ℝ {i a} ∈ Φ.cones) ∧ i a ∈ σ}) :
    PointedCone.hull ℝ (i '' A) ∈ Φ.cones := by
  have hreg := Fan.isRegular_iff.1 hΦ _ hσ
  rw [fanGenerators_eq_range hΦ hσ] at hA
  have h := PointedCone.isFaceOf_hull_image
    (IsRegularCone.linearIndependent_primitiveGenerator Φ.lattice hreg)
    (C := σ) (by
      rw [← Function.comp_def i, Set.range_comp]
      exact (IsToricCone.hull_primitiveGenerator Φ.lattice _).symm)
    (primitiveGenerator Φ.lattice hreg.toIsToricCone ⁻¹' A)
  have h2 : (fun ρ => i (primitiveGenerator Φ.lattice hreg.toIsToricCone ρ)) ''
      (primitiveGenerator Φ.lattice hreg.toIsToricCone ⁻¹' A) = i '' A := by
    rw [← Set.image_image i, Set.image_preimage_eq_of_subset hA]
  rw [← h2]
  exact Φ.mem_of_isFaceOf hσ h

end HodgeAtoms
