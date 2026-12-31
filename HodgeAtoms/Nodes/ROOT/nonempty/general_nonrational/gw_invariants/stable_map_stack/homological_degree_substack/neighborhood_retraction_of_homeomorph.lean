module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.semialgebraic_neighborhood_retraction
public section
open Topology
namespace HodgeAtoms

/-- Transport a neighbourhood deformation retraction from a compact semialgebraic
Euclidean model along a homeomorphism: if `B ⊆ A` is closed semialgebraic and `D`
is the subset of `X` corresponding to `B` under the homeomorphism, then `D` has a
neighbourhood deformation retraction data in `X`. -/
theorem exists_neighborhoodDeformationRetractionData_of_homeomorph_semialgebraic
    {X : Type*} [TopologicalSpace X] {M : ℕ} {A : Set (EuclideanSpace ℝ (Fin M))}
    (e : X ≃ₜ A) (hA : IsCompact A)
    (hsA : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    {B : Set (EuclideanSpace ℝ (Fin M))} (hBA : B ⊆ A)
    (hsB : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' B)) (hB : IsClosed B)
    {D : Set X} (hD : ∀ x, x ∈ D ↔ (e x).val ∈ B) :
    Nonempty (NeighborhoodDeformationRetractionData X D) := by
  obtain ⟨dA⟩ := exists_neighborhoodDeformationRetractionData_of_isSemialgebraic hA hsA hsB hB
  obtain ⟨dX⟩ := exists_neighborhoodDeformationRetractionData_image_homeomorph e.symm dA
  have hset : e.symm '' (Subtype.val ⁻¹' B) = D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hD]
      simpa using hy
    · intro hx
      exact ⟨e x, (hD x).mp hx, by simp⟩
  rw [hset] at dX
  exact ⟨dX⟩

end HodgeAtoms
