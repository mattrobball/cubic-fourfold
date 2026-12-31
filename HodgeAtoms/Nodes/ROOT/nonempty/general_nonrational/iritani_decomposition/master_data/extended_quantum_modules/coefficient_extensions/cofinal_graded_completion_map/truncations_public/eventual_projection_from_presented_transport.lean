module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.EventualDegreewiseProjection

public section

open CategoryTheory

namespace HodgeAtoms

/-- Transport of an eventual finite-sum formula from a presented algebra equal to
the degreewise completion yields an eventual projection into the completion. -/
@[blueprint "eventual_projection_from_presented_transport"]
theorem eventualProjectionFromPresentedTransport
    {R P A I : Type} [CommRing R] [Ring P] [Algebra R P] [Ring A]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg mul)
    (S : AlgCat R) (eS : S = degreewiseBulkCoordinateCompletion q)
    (terms : A → I → P)
    (h : ∃ F : A →+* S,
      EventualDegreewiseProjection q (fun y => eS ▸ y) terms F) :
    ∃ F : A →+* degreewiseBulkCoordinateCompletion q,
      EventualDegreewiseProjection q id terms F := by
  subst S
  obtain ⟨F, hF⟩ := h
  exact ⟨F, hF⟩

end HodgeAtoms
