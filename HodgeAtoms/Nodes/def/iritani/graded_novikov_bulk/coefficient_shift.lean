module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition

public section

namespace HodgeAtoms

/-- Shifting the curve exponents of the coefficients of an element of the graded Novikov and bulk
completion by a fixed exponent gives the coefficients of an element of the completion. -/
theorem gradedNovikovBulkCompletion_exists_shift (R : Type) [CommRing R] {H : Type}
    [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ) {M : Type}
    [AddCommMonoid M] [IsCancelAdd M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) (a : M) (t : gradedNovikovBulkCompletion R H GH M degM wt d) :
    ∃ s : gradedNovikovBulkCompletion R H GH M degM wt d, ∀ q mb,
      gradedNovikovBulkCoeff R H GH M degM wt d q mb s =
        gradedNovikovBulkCoeff R H GH M degM wt d (q + a) mb t := by
  have hint : DirectSum.IsInternal (gradedNovikovBulkPiece R GH degM wt d) :=
    NativeFilteredGradedModuleCompletion.piece_isInternal _ _ _
  have ht : t ∈ ⨆ w, gradedNovikovBulkPiece R GH degM wt d w := by
    rw [hint.submodule_iSup_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction (gradedNovikovBulkPiece R GH degM wt d)
    (motive := fun t => ∃ s : gradedNovikovBulkCompletion R H GH M degM wt d, ∀ q mb,
      gradedNovikovBulkCoeff R H GH M degM wt d q mb s =
        gradedNovikovBulkCoeff R H GH M degM wt d (q + a) mb t) ht ?_ ?_ ?_
  · intro w x hx
    refine gradedNovikovBulkCompletion_exists_of_coeff R GH degM wt d (w - degM a)
      (fun q mb => gradedNovikovBulkCoeff R H GH M degM wt d (q + a) mb x) ?_ ?_
    · intro q mb
      have hm := gradedNovikovBulkCoeff_mem_piece R GH degM wt d hx (q + a) mb
      rw [map_add] at hm
      convert hm using 2
      ring
    · intro n
      let N := n + 1 + ⌈wt a⌉₊
      have hfin := gradedNovikovBulkCoeff_support_finite R GH degM wt d x N
      refine Set.Finite.subset (hfin.preimage (f := fun u => (u.1 + a, u.2)) ?_) ?_
      · intro u₁ _ u₂ _ h
        exact Prod.ext (add_right_cancel (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
      · rintro u ⟨hne, hwt, hsurv⟩
        refine ⟨hne, ?_, ?_⟩
        · change wt (u.1 + a) < ((N + 1 : ℕ) : ℝ)
          have hceil : wt a ≤ (⌈wt a⌉₊ : ℝ) := Nat.le_ceil _
          rw [map_add]
          simp only [N]
          push_cast at hwt ⊢
          linarith
        · have hs := (gradedNovikovBulkSurvives_iff d n u.2).mp hsurv
          have hN : n + 1 ≤ N := Nat.le_add_right _ _
          refine (gradedNovikovBulkSurvives_iff d N u.2).mpr
            ⟨fun b => ⟨fun _ => ?_, fun hgt => (hs.1 b).2 (by omega)⟩,
              fun b hb => ⟨le_trans (hs.2 b hb).1 (by omega), by omega⟩⟩
          by_cases hb : b.1.1 ≤ n + 1
          · exact lt_of_lt_of_le ((hs.1 b).1 hb) (by omega)
          · rw [(hs.1 b).2 (by omega)]; omega
  · exact ⟨0, fun q mb => by rw [map_zero, map_zero]⟩
  · rintro x y ⟨s, hs⟩ ⟨s', hs'⟩
    exact ⟨s + s', fun q mb => by rw [map_add, map_add, hs, hs']⟩

end HodgeAtoms
