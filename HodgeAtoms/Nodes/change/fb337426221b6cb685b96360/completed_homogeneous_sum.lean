module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj

public noncomputable section

open CategoryTheory
open scoped DirectSum

universe u

namespace HodgeAtoms.NativeFilteredGradedModuleCompletion

/-- The sum in the graded completion of a family of elements of degree `w` of which only finitely
many lie outside each filtration step. Its `n`th truncation is the sum of the finitely many
terms outside the `n`th step. -/
@[blueprint "completed_homogeneous_sum"]
def completedSum {C K : Type u} [CommRing C] [AddCommGroup K] [Module C K]
    (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F)
    {T : Type*} (w : ℤ) (x : T → G w)
    (hfin : ∀ n, {t | (x t : K) ∉ F n}.Finite) : completion G F hF :=
  lift G F hF w (A := C)
    (fun n => LinearMap.toSpanSingleton C _
      (Submodule.mkQ ((F n).comap (G w).subtype) (∑ t ∈ (hfin n).toFinset, x t)))
    (fun m n h => by
      classical
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
      change Submodule.mkQ ((F n).comap (G w).subtype) (∑ t ∈ (hfin m).toFinset, x t) = _
      rw [← sub_eq_zero, ← map_sub]
      have hsub : (hfin n).toFinset ⊆ (hfin m).toFinset := by
        intro t ht
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht ⊢
        exact fun hm => ht (hF h hm)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine Submodule.sum_mem _ fun t ht => ?_
      simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at ht
      exact ht.2) 1

end HodgeAtoms.NativeFilteredGradedModuleCompletion
