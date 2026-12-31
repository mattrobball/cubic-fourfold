module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.novikov_coefficient
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.novikov_coefficient.api
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.completed_homogeneous_sum.api
import TauCeti.Algebra.DirectSum.Component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api

public section

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

/-- When every energy sublevel is finite, an element of the graded Laurent-Novikov completion
is determined by its Laurent-series coefficients of the `Q^m`, and these are exactly the families
whose `t^n` coefficients occupy finitely many total degrees. An infinite positive-`t` tail in a
coefficient is allowed. -/
@[blueprint "novikov_coefficient_range"]
theorem laurentNovikovCoefficient_injective_and_range
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : {a : ℕ // 0 < a} → ℕ)
    {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
    (hfin : ∀ t : ℝ, {m : M | energy m < t}.Finite) :
    Function.Injective
      (fun x => fun m => laurentNovikovCoefficient Y d degM energy m x) ∧
    ∀ f : M → LaurentSeries (borelBulkCompletion Y d),
      (∃ x, (fun m => laurentNovikovCoefficient Y d degM energy m x) = f) ↔
        ∃ s : Finset ℤ, ∀ m n, (f m).coeff n ∈ ⨆ w ∈ s, piece (borelBulkDegreePiece Y d)
          (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)
          (w - degM m + 2 * n) := by
  classical
  let G := laurentNovikovDegreePiece Y d degM
  let F := laurentNovikovEnergyFiltration Y d energy
  let a : Antitone F := laurentNovikovEnergyFiltration_antitone Y d energy
  let B := piece (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
    (borelBulkFiltration_antitone Y d)
  have hhom : ∀ (w : ℤ) (x : completion G F a), x ∈ piece G F a w →
      ∀ m n, (laurentNovikovCoefficient Y d degM energy m x).coeff n ∈
        B (w - degM m + 2 * n) := by
    intro w x hx m n
    obtain ⟨u, hu⟩ : ∃ u : G w,
        ((F (⌊energy m⌋₊ + 1)).comap (G w).subtype).mkQ u =
          proj G F a w (⌊energy m⌋₊ + 1) x :=
      Submodule.mkQ_surjective _ (proj G F a w (⌊energy m⌋₊ + 1) x)
    have hc : laurentNovikovCoefficient Y d degM energy m x = u.val m :=
      laurentNovikovCoefficient_of_mem_piece Y d degM energy m w x hx u hu
    rw [hc]
    exact (mem_laurentNovikovDegreePiece_iff Y d degM).1 u.property m n
  constructor
  · letI : DirectSum.Decomposition (piece G F a) :=
      (piece_isInternal G F a).chooseDecomposition
    letI : DirectSum.Decomposition B :=
      (piece_isInternal (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
        (borelBulkFiltration_antitone Y d)).chooseDecomposition
    have hhomzero (w : ℤ) (x : completion G F a) (hx : x ∈ piece G F a w)
        (hzero : ∀ m, laurentNovikovCoefficient Y d degM energy m x = 0) : x = 0 := by
      apply ext_piece G F a w hx (Submodule.zero_mem _)
      intro n
      let k := max n 1
      have hnk : n ≤ k := le_max_left _ _
      obtain ⟨u, hu⟩ : ∃ u : G w,
          ((F k).comap (G w).subtype).mkQ u = proj G F a w k x :=
        Submodule.mkQ_surjective _ (proj G F a w k x)
      have huF : (u : LaurentNovikovModule M (borelBulkCompletion Y d)) ∈ F k := by
        change (u : LaurentNovikovModule M (borelBulkCompletion Y d)) ∈
          Finsupp.supported (LaurentSeries (borelBulkCompletion Y d)) ℂ
            {m : M | (k : ℝ) ≤ energy m}
        apply (Finsupp.mem_supported' ℂ u.val).2
        intro m hm
        have hm' : energy m < (k : ℝ) := lt_of_not_ge hm
        have hk : k ≠ 0 := by dsimp [k]; omega
        have hq : ⌊energy m⌋₊ + 1 ≤ k := by
          exact Nat.succ_le_iff.mpr ((Nat.floor_lt' hk).2 hm')
        have huq : ((F (⌊energy m⌋₊ + 1)).comap (G w).subtype).mkQ u =
            proj G F a w (⌊energy m⌋₊ + 1) x := by
          have hc : Submodule.factor (Submodule.comap_mono (f := (G w).subtype) (a hq))
              (proj G F a w k x) = proj G F a w (⌊energy m⌋₊ + 1) x := by
            exact proj_factor G F a w k (⌊energy m⌋₊ + 1) hq x
          rw [← hu, Submodule.factor_mk] at hc
          exact hc
        have hc : laurentNovikovCoefficient Y d degM energy m x = u.val m :=
          laurentNovikovCoefficient_of_mem_piece Y d degM energy m w x hx u huq
        exact hc.symm.trans (hzero m)
      have hkzero : proj G F a w k x = 0 := by
        rw [← hu]
        exact (Submodule.Quotient.mk_eq_zero _).2 huF
      have hf : Submodule.factor (Submodule.comap_mono (f := (G w).subtype) (a hnk))
          (proj G F a w k x) = proj G F a w n x := by
        exact proj_factor G F a w k n hnk x
      rw [hkzero, map_zero] at hf
      simpa only [map_zero] using hf.symm
    have hisolate (x : completion G F a) (w : ℤ) (m : M) (n : ℤ) :
        (laurentNovikovCoefficient Y d degM energy m
          (TauCeti.homogeneousProj (piece G F a) w x : completion G F a)).coeff n =
        (TauCeti.homogeneousProj B (w - degM m + 2 * n)
          ((laurentNovikovCoefficient Y d degM energy m x).coeff n) : borelBulkCompletion Y d) := by
      refine DirectSum.Decomposition.inductionOn (piece G F a) ?_ ?_ ?_ x
      · simp
      · intro v y
        by_cases hv : v = w
        · subst v
          have hb := hhom w y y.property m n
          rw [TauCeti.homogeneousProj_apply_of_mem (piece G F a) y.property]
          have hb' := TauCeti.homogeneousProj_apply_of_mem B hb
          simpa using (congrArg Subtype.val hb').symm
        · have hv' : v - degM m + 2 * n ≠ w - degM m + 2 * n := by omega
          rw [TauCeti.homogeneousProj_apply_of_mem_ne (piece G F a) y.property hv]
          simp only [Submodule.coe_zero, map_zero, HahnSeries.coeff_zero]
          have hb := TauCeti.homogeneousProj_apply_of_mem_ne B (hhom v y y.property m n) hv'
          exact (congrArg Subtype.val hb).symm
      · intro y z hy hz
        simp only [map_add, Submodule.coe_add, HahnSeries.coeff_add] at *
        rw [hy, hz]
    intro x y hxy
    apply sub_eq_zero.mp
    have hz : ∀ m, laurentNovikovCoefficient Y d degM energy m (x - y) = 0 := by
      intro m
      have hm := congrFun hxy m
      simpa only [map_sub, sub_eq_zero] using hm
    apply (DirectSum.decompose (piece G F a)).injective
    apply DFinsupp.ext
    intro w
    have hw : (TauCeti.homogeneousProj (piece G F a) w (x - y) : completion G F a) = 0 := by
      apply hhomzero w _ (TauCeti.homogeneousProj (piece G F a) w (x - y)).property
      intro m
      apply HahnSeries.ext
      funext n
      rw [hisolate, hz m, HahnSeries.coeff_zero, map_zero]
      rfl
    have hd : DirectSum.decompose (piece G F a) (x - y) w = 0 := by
      apply Subtype.ext
      simpa only [← TauCeti.homogeneousProj_apply, Submodule.coe_zero] using hw
    simpa using hd
  · intro f
    constructor
    · rintro ⟨x, rfl⟩
      letI : DirectSum.Decomposition (piece G F a) :=
        (piece_isInternal G F a).chooseDecomposition
      have h : ∀ x : completion G F a, ∃ s : Finset ℤ, ∀ m n,
          (laurentNovikovCoefficient Y d degM energy m x).coeff n ∈
            ⨆ w ∈ s, B (w - degM m + 2 * n) := by
        intro z
        refine DirectSum.Decomposition.inductionOn (piece G F a) ?_ ?_ ?_ z
        · refine ⟨∅, ?_⟩
          intro m n
          simp
        · intro w x
          refine ⟨{w}, ?_⟩
          intro m n
          have hle : B (w - degM m + 2 * n) ≤ ⨆ v ∈ ({w} : Finset ℤ),
              B (v - degM m + 2 * n) :=
            le_iSup_of_le w (le_iSup_of_le (Finset.mem_singleton_self w) le_rfl)
          exact hle (hhom w x x.property m n)
        · intro x y hx hy
          obtain ⟨s, hs⟩ := hx
          obtain ⟨t, ht⟩ := hy
          refine ⟨s ∪ t, ?_⟩
          intro m n
          rw [map_add, HahnSeries.coeff_add]
          apply Submodule.add_mem
          · have hle : (⨆ w ∈ s, B (w - degM m + 2 * n)) ≤
                ⨆ w ∈ s ∪ t, B (w - degM m + 2 * n) :=
              iSup_le fun w => iSup_le fun hw =>
                le_iSup_of_le w (le_iSup_of_le (Finset.mem_union_left t hw) le_rfl)
            exact hle (hs m n)
          · have hle : (⨆ w ∈ t, B (w - degM m + 2 * n)) ≤
                ⨆ w ∈ s ∪ t, B (w - degM m + 2 * n) :=
              iSup_le fun w => iSup_le fun hw =>
                le_iSup_of_le w (le_iSup_of_le (Finset.mem_union_right s hw) le_rfl)
            exact hle (ht m n)
      exact h x
    · rintro ⟨s, hs⟩
      letI : DirectSum.Decomposition B :=
        (piece_isInternal (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
          (borelBulkFiltration_antitone Y d)).chooseDecomposition
      let part (w : ℤ) (m : M) : LaurentSeries (borelBulkCompletion Y d) :=
        { coeff := fun n =>
            (TauCeti.homogeneousProj B (w - degM m + 2 * n) ((f m).coeff n) :
              borelBulkCompletion Y d)
          isPWO_support' := by
            apply (f m).isPWO_support.mono
            intro n hn
            by_contra hz
            have hz' : (f m).coeff n = 0 := by
              simpa only [HahnSeries.mem_support, not_ne_iff] using hz
            apply hn
            change (TauCeti.homogeneousProj B (w - degM m + 2 * n)
              ((f m).coeff n) : borelBulkCompletion Y d) = 0
            rw [hz', map_zero]
            rfl }
      have hpart (w : ℤ) (m : M) (n : ℤ) : (part w m).coeff n ∈
          B (w - degM m + 2 * n) := by
        exact (TauCeti.homogeneousProj B (w - degM m + 2 * n) ((f m).coeff n)).property
      have hsum (m : M) : (∑ w ∈ s, part w m) = f m := by
        apply HahnSeries.ext
        funext n
        obtain ⟨μ, hμ⟩ :=
          (Submodule.mem_iSup_finset_iff_exists_sum
            (fun w => B (w - degM m + 2 * n)) ((f m).coeff n)).1 (hs m n)
        simp only [HahnSeries.coeff_sum]
        change (∑ w ∈ s, (TauCeti.homogeneousProj B (w - degM m + 2 * n)
          ((f m).coeff n) : borelBulkCompletion Y d)) = (f m).coeff n
        rw [← hμ]
        simp only [map_sum, Submodule.coe_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_eq_single v]
        · have h := TauCeti.homogeneousProj_apply_of_mem B (μ v).property
          simpa using congrArg Subtype.val h
        · intro w hw hwv
          have hn : v - degM m + 2 * n ≠ w - degM m + 2 * n := by omega
          have h := TauCeti.homogeneousProj_apply_of_mem_ne B (μ v).property hn
          simpa using congrArg Subtype.val h
        · intro hv'
          exact (hv' hv).elim
      let term (w : ℤ) (m : M) : G w := ⟨Finsupp.single m (part w m), by
        apply (mem_laurentNovikovDegreePiece_iff Y d degM).2
        intro m' n
        by_cases hm : m = m'
        · subst m'
          simpa using hpart w m n
        · simp [Finsupp.single_apply, hm]⟩
      have hfinite (w : ℤ) : ∀ n, {m : M | (term w m : LaurentNovikovModule M
          (borelBulkCompletion Y d)) ∉ F n}.Finite := by
        intro n
        apply (hfin n).subset
        intro m hm
        by_contra h
        apply hm
        change Finsupp.single m (part w m) ∈
          Finsupp.supported (LaurentSeries (borelBulkCompletion Y d)) ℂ
            {m : M | (n : ℝ) ≤ energy m}
        change ¬ energy m < (n : ℝ) at h
        exact Finsupp.single_mem_supported ℂ (part w m) (le_of_not_gt h)
      let z (w : ℤ) : completion G F a := completedSum G F a w (term w) (hfinite w)
      have hz (w : ℤ) (m : M) :
          laurentNovikovCoefficient Y d degM energy m (z w) = part w m := by
        let q := ⌊energy m⌋₊ + 1
        let u : G w := ∑ i ∈ (hfinite w q).toFinset, term w i
        have hu : ((F q).comap (G w).subtype).mkQ u = proj G F a w q (z w) := by
          exact (proj_completedSum G F a w (term w) (hfinite w) q).symm
        have hp : z w ∈ piece G F a w :=
          completedSum_mem_piece G F a w (term w) (hfinite w)
        rw [laurentNovikovCoefficient_of_mem_piece Y d degM energy m w (z w) hp u hu]
        have hread : u.val m = if m ∈ (hfinite w q).toFinset then part w m else 0 := by
          simp [u, term, Finsupp.single_apply, Finset.sum_ite_eq']
        rw [hread]
        by_cases hm : m ∈ (hfinite w q).toFinset
        · simp [hm]
        · have hmF : (term w m : LaurentNovikovModule M (borelBulkCompletion Y d)) ∈ F q := by
            by_contra h
            exact hm ((hfinite w q).mem_toFinset.mpr h)
          have hmq : energy m < (q : ℝ) := by
            dsimp [q]
            simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (energy m)
          have hz' := ((Finsupp.mem_supported' ℂ _).1 hmF) m (not_le_of_gt hmq)
          have hz'' : part w m = 0 := by simpa [term] using hz'
          simp [hm, hz'']
      refine ⟨∑ w ∈ s, z w, ?_⟩
      funext m
      rw [map_sum]
      simp only [hz]
      exact hsum m

end HodgeAtoms.EquivariantLoop
