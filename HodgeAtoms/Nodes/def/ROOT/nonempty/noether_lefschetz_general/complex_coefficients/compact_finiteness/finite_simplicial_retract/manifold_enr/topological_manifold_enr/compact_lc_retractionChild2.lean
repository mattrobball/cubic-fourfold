module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CWComplex.Classical.Subcomplex

public section

open Set Metric Filter

namespace HodgeAtoms

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly.child2"]
theorem skeleton_by_skeleton_assembly_zero_dimensional
    (A : Set (EuclideanSpace ℝ (Fin 0))) (hAne : A.Nonempty)
    [hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ)))]:
    ∃ Z : Topology.CWComplex.Subcomplex (Set.univ : Set (↥(Aᶜ))),
      A ⊆ interior (A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))) ∧
      ∃ r : {x : EuclideanSpace ℝ (Fin 0) //
          x ∈ A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))} → A,
        Continuous r ∧ ∀ x : A, r ⟨x.1, Or.inl x.2⟩ = x := by
  classical
  have hAeq : A = Set.univ :=
    @Set.Nonempty.eq_univ (EuclideanSpace ℝ (Fin 0)) A
      (inferInstance : Subsingleton (EuclideanSpace ℝ (Fin 0))) hAne
  subst A
  refine ⟨Topology.CWComplex.skeletonLT
    (Set.univ : Set (↥((Set.univ : Set (EuclideanSpace ℝ (Fin 0)))ᶜ))) 0, ?_, ?_⟩
  · intro x hx
    simp
  · refine ⟨fun x => ⟨x.1, Set.mem_univ _⟩, ?_, ?_⟩
    · exact continuous_subtype_val.subtype_mk (fun _ => Set.mem_univ _)
    · intro x
      apply Subtype.ext
      rfl

end HodgeAtoms
