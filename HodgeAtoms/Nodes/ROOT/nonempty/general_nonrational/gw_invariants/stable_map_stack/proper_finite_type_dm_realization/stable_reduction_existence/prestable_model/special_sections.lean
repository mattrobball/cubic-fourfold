module

public import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The sections of `P` over the field `K` which meet a node of `C` or a marking through one of
finitely many finite maps `ν i : P ⟶ C` form a finite injective list. -/
theorem exists_specialSections {K : Type u} [Field K] {C P : Scheme.{u}}
    (toK : C ⟶ Spec (.of K)) [IsProper toK]
    (hnodal : AtWorstNodalOfRelativeDimensionOne toK)
    (toP : P ⟶ Spec (.of K))
    {n m : ℕ} (marking : Fin n → (Spec (.of K) ⟶ C))
    (ν : Fin m → (P ⟶ C)) (hfin : ∀ i, IsFinite (ν i)) :
    ∃ s : ℕ, ∃ p : Fin s → (Spec (.of K) ⟶ P),
      (∀ j, p j ≫ toP = 𝟙 _) ∧
      Function.Injective p ∧
      ∀ (q : Spec (.of K) ⟶ P), q ≫ toP = 𝟙 _ →
        (∃ i, ¬ Set.range (q ≫ ν i) ⊆ toK.smoothLocus ∨ ∃ l, q ≫ ν i = marking l) →
        ∃ j, p j = q := by
  classical
  let : C.Over (Spec (.of K)) := ⟨toK⟩
  have : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper toK)
  have hnodal' : AtWorstNodalOfRelativeDimensionOne (C ↘ Spec (.of K)) := hnodal
  let T : Set P := ⋃ i, ν i ⁻¹' ((toK.smoothLocus : Set C)ᶜ ∪ ⋃ l, Set.range (marking l))
  have hT : T.Finite := by
    refine Set.finite_iUnion fun i => ?_
    have := hfin i
    refine (ν i).finite_preimage ((Scheme.finite_compl_smoothLocus (K := K) C hnodal').union ?_)
    exact Set.finite_iUnion fun l => Set.finite_range _
  let V : Set (Spec (.of K) ⟶ P) := {q | q ≫ toP = 𝟙 _ ∧
    ∃ i, ¬ Set.range (q ≫ ν i) ⊆ toK.smoothLocus ∨ ∃ l, q ≫ ν i = marking l}
  have hV : V.Finite := by
    refine Set.Finite.of_finite_image (f := fun q => q (IsLocalRing.closedPoint K))
      (hT.subset ?_) ?_
    · rintro _ ⟨q, ⟨-, i, hi⟩, rfl⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change (q ≫ ν i) (IsLocalRing.closedPoint K) ∈
        (toK.smoothLocus : Set C)ᶜ ∪ ⋃ l, Set.range (marking l)
      rcases hi with hi | ⟨l, hl⟩
      · refine Or.inl fun hmem => hi ?_
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
        exact hmem
      · rw [hl]
        exact Or.inr (Set.mem_iUnion.mpr ⟨l, _, rfl⟩)
    · intro q hq q' hq' h
      exact eq_of_apply_closedPoint_eq_of_comp_eq_id hq.1 hq'.1 h
  obtain ⟨s, p, hrange⟩ := hV.fin_embedding
  refine ⟨s, p, fun j => ?_, p.injective, fun q hq hspec => ?_⟩
  · have h : p j ∈ V := hrange ▸ Set.mem_range_self j
    exact h.1
  · have h : q ∈ V := ⟨hq, hspec⟩
    rw [← hrange] at h
    exact h

end HodgeAtoms.Stack
