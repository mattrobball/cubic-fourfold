module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap

public section

namespace HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing

/-- The ring of degree-preserving, parity-even endomorphisms of a filtered graded module.
Its elements preserve every additive homogeneous component and every
term of the descending filtration. Multiplication is composition. The `p`th induced level
is the additive subgroup of this ring carrying filtration term `n` into term `n + p`.
The induced levels descend, begin with the whole ring, and multiply with additive shifts.
No completeness of the module is assumed. -/
@[blueprint "change.80bf9c945f7357d12e049160"]
def filteredDegreePreservingEvenEndomorphismRing
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {Γ σ : Type*} [AddMonoid Γ] [SetLike σ M] [AddSubgroupClass σ M]
    (grading : Γ → σ)
    (filtration : ℕ → Submodule R M) (hfiltration : Antitone filtration) :
    Σ S : Subring (Module.End R M),
      {F : ℕ → AddSubgroup S // Antitone F ∧ F 0 = ⊤ ∧
        ∀ p q (f : S) (g : S), f ∈ F p → g ∈ F q → f * g ∈ F (p + q)} := by
  let endRing : Subring (Module.End R M) := {
    carrier := {f | LinearMap.IsHomogeneous f grading grading 0 ∧
      LinearMap.IsHomogeneous f filtration filtration 0}
    zero_mem' := by
      constructor
      · exact LinearMap.isHomogeneous_zero grading grading 0
      · exact LinearMap.isHomogeneous_zero filtration filtration 0
    one_mem' := by
      constructor
      · exact LinearMap.isHomogeneous_id grading
      · exact LinearMap.isHomogeneous_id filtration
    add_mem' := by
      intro f g hf hg
      constructor
      · exact hf.1.add hg.1
      · exact hf.2.add hg.2
    mul_mem' := by
      intro f g hf hg
      constructor
      · change LinearMap.IsHomogeneous (f.comp g) grading grading 0
        simpa using hf.1.comp hg.1
      · change LinearMap.IsHomogeneous (f.comp g) filtration filtration 0
        simpa using hf.2.comp hg.2
    neg_mem' := by
      intro f hf
      constructor
      · exact hf.1.neg
      · exact hf.2.neg
  }
  let F : ℕ → AddSubgroup endRing := fun p => {
    carrier := {f | LinearMap.IsHomogeneous f.1 filtration filtration p}
    zero_mem' := by
      exact LinearMap.isHomogeneous_zero filtration filtration p
    add_mem' := by
      intro f g hf hg
      exact hf.add hg
    neg_mem' := by
      intro f hf
      exact hf.neg
  }
  refine ⟨endRing, ⟨F, ?_, ?_, ?_⟩⟩
  · intro p q hpq f hf
    change LinearMap.IsHomogeneous f.1 filtration filtration q at hf
    rw [LinearMap.isHomogeneous_def] at hf
    change LinearMap.IsHomogeneous f.1 filtration filtration p
    rw [LinearMap.isHomogeneous_def]
    intro n x hx
    exact hfiltration (Nat.add_le_add_left hpq n) (hf n x hx)
  · apply top_unique
    intro f hf
    change LinearMap.IsHomogeneous f.1 filtration filtration 0
    rw [LinearMap.isHomogeneous_def]
    intro n x hx
    have h := f.2.2
    rw [LinearMap.isHomogeneous_def] at h
    simpa using h n x hx
  · intro p q f g hf hg
    change LinearMap.IsHomogeneous f.1 filtration filtration p at hf
    change LinearMap.IsHomogeneous g.1 filtration filtration q at hg
    rw [LinearMap.isHomogeneous_def] at hf hg
    change LinearMap.IsHomogeneous (f.1 * g.1) filtration filtration (p + q)
    rw [LinearMap.isHomogeneous_def]
    intro n x hx
    change f.1 (g.1 x) ∈ filtration (n + (p + q))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hf (n + q) (g.1 x) (hg n x hx)

end HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing
