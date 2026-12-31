module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_transfer_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_transfer_surjective
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData

public section

open CategoryTheory

namespace HodgeAtoms

/-- A map of topological pairs between compact Hausdorff spaces, surjective on the
subspaces, restricting to a homeomorphism between the complements of the subspaces,
between pairs whose subspaces have strong deformation retractions of neighborhoods,
fixing the subspaces, induces a bijection on rational relative singular cohomology
in every degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_transfer"]
theorem relative_pair_cohomology_complement_transfer
    {X Y : TopCat}
    {A : Set X} {B : Set Y}
    (F : TopPair.ofSubset A ⟶ TopPair.ofSubset B)
    (hAB : ∀ x ∈ A, (TopPair.Hom.fst F) x ∈ B)
    (hBA : ∀ y ∈ B, ∃ x ∈ A, (TopPair.Hom.fst F) x = y)
    (hcompl : ∃ e : ↥Aᶜ ≃ₜ ↥Bᶜ,
      ∀ x : ↥Aᶜ, ((e x : Y) = (TopPair.Hom.fst F) (x : X)))
    (hAclosed : IsClosed A) (hBclosed : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hgA : NeighborhoodDeformationRetractionData X A)
    (hgB : NeighborhoodDeformationRetractionData Y B)
    (hcompX : CompactSpace X) (hcompY : CompactSpace Y)
    (ht2X : T2Space X) (ht2Y : T2Space Y)
    (n : ℕ) :
    Function.Bijective
      (AlgebraicTopology.Singular.relativeCohomologyMap ℚ n F) := by
  have hinj := relative_pair_cohomology_complement_transfer_injective
    F hAB hBA hcompl hAclosed hBclosed hAne hBne hgA hgB hcompX hcompY ht2X ht2Y n
  have hsurj := relative_pair_cohomology_complement_transfer_surjective
    F hAB hBA hcompl hAclosed hBclosed hAne hBne
    hgA.toHomotopyRetractionData hgB.toHomotopyRetractionData hcompX hcompY ht2X ht2Y n
  exact ⟨hinj, hsurj⟩

end HodgeAtoms
