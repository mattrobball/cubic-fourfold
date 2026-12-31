module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_transfer_quotient_homeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.relative_homology_quotient_transfer
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData

public section

open CategoryTheory

namespace HodgeAtoms

/-- Under the complement-transfer hypotheses, with strong deformation
retractions of neighborhoods fixing the subspaces, pullback on rational
relative singular cohomology is injective. -/
@[blueprint "complement_transfer_injective"]
theorem relative_pair_cohomology_complement_transfer_injective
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
    Function.Injective
      (AlgebraicTopology.Singular.relativeCohomologyMap ℚ n F) := by
  have hquot := relative_pair_cohomology_complement_transfer_quotient_homeomorphism
    F hAB hBA hcompl hAclosed hBclosed hAne hBne hcompX hcompY ht2X ht2Y
  have hhom := relative_pair_homology_quotient_transfer
    F hAclosed hBclosed hgA hgB hquot n
  let eX := AlgebraicTopology.Singular.relativeCohomologyEquivDualHomology ℚ
    (TopPair.ofSubset A) n
  let eY := AlgebraicTopology.Singular.relativeCohomologyEquivDualHomology ℚ
    (TopPair.ofSubset B) n
  intro α β h
  apply eY.injective
  apply LinearMap.ext
  intro z
  obtain ⟨x, hx⟩ := hhom z
  have h' := congrArg (fun c => eX c x) h
  simpa [eX, eY, hx] using h'

end HodgeAtoms
