module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.PathConnected

public section

namespace HodgeAtoms

/-- Any nonzero vector of `ℂ²` can be joined to `(1, 0)` by a path of nonzero vectors. -/
theorem exists_seidelVector_path_to_zero (v : SeidelVector) :
    ∃ γ : C(unitInterval, SeidelVector), γ 0 = v ∧ γ 1 = seidelZeroVector := by
  have hf : Module.finrank ℝ (Fin 2 → ℂ) = 4 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  have hrank : (1 : Cardinal) < Module.rank ℝ (Fin 2 → ℂ) := by
    rw [← Module.finrank_eq_rank, hf]
    norm_num
  have hconn := isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : Fin 2 → ℂ)
  have hv : v.val ∈ ({0}ᶜ : Set (Fin 2 → ℂ)) :=
    Set.mem_compl_singleton_iff.mpr v.property
  have h0 : seidelZeroVector.val ∈ ({0}ᶜ : Set (Fin 2 → ℂ)) :=
    Set.mem_compl_singleton_iff.mpr seidelZeroVector.property
  obtain ⟨γ, hγ⟩ := hconn.joinedIn v.val hv seidelZeroVector.val h0
  refine ⟨⟨fun t => ⟨γ t, Set.mem_compl_singleton_iff.mp (hγ t)⟩,
    γ.continuous.subtype_mk _⟩, ?_, ?_⟩
  · exact Subtype.ext γ.source
  · exact Subtype.ext γ.target

end HodgeAtoms
