module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.bulk_index
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
public noncomputable section
open scoped BigOperators Classical
namespace HodgeAtoms

open BlowupCoefficientRings
set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
local notation "Pos" => {a : ℕ // 0 < a}

/-- A zero curve and empty bulk image on the blowup chart force the insertion
to have degree zero or two. -/
theorem blowupPrimary_empty_degree
    {A : Type} [AddCommGroup A] {J : Type} [LinearOrder J]
    (s : ℕ) (enum : J ≃ Pos) (db : Pos → ℕ) (bulk : J → ℤ)
    (wt : (A × (Fin 3 → ℤ)) →+ ℤ) (energy : (A × (Fin 3 → ℤ)) →+ ℝ)
    (hq : 0 < energy (0, ![0, 1, -1]))
    (hw : 0 ≤ wt (0, ![0, 1, -1]))
    (v : A × (Fin 3 → ℤ)) (m : J →₀ ℕ) (n : ℕ)
    (hv : 0 ≤ energy v) (he : Even (wt v))
    (hm : ∀ j, Odd (db (enum j)) → m j ≤ 1)
    (hsub : (blowupSubstitutionCoordinates A s).1 v = 0)
    (hemb : embedBulkIndex db enum.toEmbedding m = (0, ∅))
    (hdeg : (n : ℤ) + wt v + m.sum (fun j a => (a : ℤ) * bulk j) = 2) :
    n = 0 ∨ (n : ℤ) = 2 := by
  classical
  have hm0 : m = 0 := by
    refine bulkIndexEmbedInjectiveOnGood enum db hm (fun _ _ => by simp) ?_
    rw [hemb, embedBulkIndex_eq, Finsupp.mapDomain_zero]
    simp
    exact (Finset.subtype_eq_empty.mpr (by simp)).symm
  rw [hm0, Finsupp.sum_zero_index, add_zero] at hdeg
  have hker : v = (-v.2 2) • ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ)) := by
    apply sub_eq_zero.mp
    rw [← hsub, blowupSubstitution_fst_apply]
    refine Prod.ext (by simp) ?_
    funext i
    fin_cases i <;> simp
  have hn : 0 ≤ -v.2 2 := by
    rw [hker, map_zsmul, zsmul_eq_mul] at hv
    have hn' := nonneg_of_mul_nonneg_left hv hq
    exact_mod_cast hn'
  have hnonneg : 0 ≤ wt v := by
    rw [hker, map_zsmul, zsmul_eq_mul, Int.cast_id]
    exact mul_nonneg hn hw
  obtain ⟨k, hk⟩ := he
  omega

end HodgeAtoms
