module

public import HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing
import all HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing

public section

namespace HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing

/-- Every element of the ring of degree-preserving, parity-even endomorphisms preserves every
homogeneous component. -/
theorem filteredDegreePreservingEvenEndomorphismRing_isHomogeneous
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {Γ σ : Type*} [AddMonoid Γ] [SetLike σ M] [AddSubgroupClass σ M]
    (grading : Γ → σ)
    (filtration : ℕ → Submodule R M) (hfiltration : Antitone filtration)
    (f : (filteredDegreePreservingEvenEndomorphismRing grading filtration hfiltration).1) :
    LinearMap.IsHomogeneous (f : Module.End R M) grading grading 0 :=
  f.2.1

/-- An endomorphism lies in the ring of degree-preserving, parity-even endomorphisms exactly when
it preserves every homogeneous component and every term of the filtration. -/
theorem filteredDegreePreservingEvenEndomorphismRing_mem_iff
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {Γ σ : Type*} [AddMonoid Γ] [SetLike σ M] [AddSubgroupClass σ M]
    (grading : Γ → σ)
    (filtration : ℕ → Submodule R M) (hfiltration : Antitone filtration) (f : Module.End R M) :
    f ∈ (filteredDegreePreservingEvenEndomorphismRing grading filtration hfiltration).1 ↔
      LinearMap.IsHomogeneous f grading grading 0 ∧
        LinearMap.IsHomogeneous f filtration filtration 0 :=
  Iff.rfl

/-- An element of the ring of degree-preserving, parity-even endomorphisms lies in the `p`th
induced filtration level exactly when it carries each filtration term `n` into term `n + p`. -/
theorem filteredDegreePreservingEvenEndomorphismRing_mem_filtration_iff
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {Γ σ : Type*} [AddMonoid Γ] [SetLike σ M] [AddSubgroupClass σ M]
    (grading : Γ → σ)
    (filtration : ℕ → Submodule R M) (hfiltration : Antitone filtration)
    (f : (filteredDegreePreservingEvenEndomorphismRing grading filtration hfiltration).1) (p : ℕ) :
    f ∈ (filteredDegreePreservingEvenEndomorphismRing grading filtration hfiltration).2.1 p ↔
      LinearMap.IsHomogeneous (f : Module.End R M) filtration filtration p :=
  Iff.rfl

end HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing
