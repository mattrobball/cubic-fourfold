module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration.api.ideal_span
import Mathlib.RingTheory.Ideal.BigOperators

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- Even-parity block power: if `(L + 1) * n ≤ m` and `d (j γ)` is even, then
`(∑ α, M γ α • b_{j α}) ^ (m + 1)` lies in the level-`n` span ideal. This is proved
in the polynomial factor by expanding the power and pigeonholing exponents. -/
private theorem bulkLinearSubstitutionSuperPolyFiltration_even
    {d : {k : ℕ // 0 < k} → ℕ} {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    {n m : ℕ} (hm_prod : (L + 1) * n ≤ m)
    (γ : Fin (L + 1)) (hγpar : Even (d (j γ))) :
    (∑ α, M γ α • natBulkGenerator ℂ d (j α)) ^ (m + 1) ∈
      Ideal.span (Set.range fun a : ℕ+ =>
        if (a : ℕ) ≤ n + 1 then (natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ^ (n + 1)
        else natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) := by
  classical
  set Sn : Ideal (TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
      (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) :=
    Ideal.span (Set.range fun a : ℕ+ =>
      if (a : ℕ) ≤ n + 1 then (natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ^ (n + 1)
      else natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) with hSndef
  have hmem_n : ∀ a : ℕ+,
      (if (a : ℕ) ≤ n + 1 then (natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ^ (n + 1)
       else natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ∈ Sn := by
    intro a
    rw [hSndef]
    exact Ideal.subset_span ⟨a, rfl⟩
  set IP : Ideal (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) :=
    Ideal.span (Set.range fun e : {a : {n : ℕ // 0 < n} // Even (d a)} =>
      if e.1.1 ≤ n + 1 then (MvPolynomial.X e) ^ (n + 1)
      else MvPolynomial.X e) with hIPdef
  set gP : Fin (L + 1) → MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ :=
    fun α => if h : Even (d (j α)) then MvPolynomial.X ⟨j α, h⟩ else 0 with hgPdef
  set sP : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ :=
    ∑ α, M γ α • gP α with hsPdef
  set inc : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ →ₐ[ℂ]
      TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) :=
    Algebra.TensorProduct.includeLeft with hincdef
  have hinc_apply : ∀ y : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ,
      inc y = y ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ
        ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) :=
    fun y => Algebra.TensorProduct.includeLeft_apply y
  have hM0_of_not_even : ∀ α : Fin (L + 1), ¬ Even (d (j α)) → M γ α = 0 := by
    intro α hα
    by_contra hne
    have hev : Even (d (j α)) := by
      rw [← hM γ α hne]
      exact hγpar
    exact hα hev
  have hrepA : (∑ α, M γ α • natBulkGenerator ℂ d (j α)) =
      sP ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ
        ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) := by
    show (∑ α, M γ α • natBulkGenerator ℂ d (j α)) =
      (∑ α, M γ α • gP α) ⊗ₜ[ℂ] _
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hα : Even (d (j α))
    · have hgα : gP α = MvPolynomial.X ⟨j α, hα⟩ := dif_pos hα
      rw [hgα, natBulkGenerator_of_even ℂ d (j α) hα, TensorProduct.smul_tmul']
    · simp [hM0_of_not_even α hα]
  have hgpow : ∀ α, (gP α) ^ (n + 1) ∈ IP := by
    intro α
    by_cases hα : Even (d (j α))
    · have hgα : gP α = MvPolynomial.X ⟨j α, hα⟩ := dif_pos hα
      rw [hgα]
      by_cases hleα : (j α).1 ≤ n + 1
      · rw [hIPdef]
        refine Ideal.subset_span ⟨⟨j α, hα⟩, ?_⟩
        simp [hleα]
      · have hX : MvPolynomial.X ⟨j α, hα⟩ ∈ IP := by
          rw [hIPdef]
          refine Ideal.subset_span ⟨⟨j α, hα⟩, ?_⟩
          simp [hleα]
        rw [pow_succ]
        exact Ideal.mul_mem_left _ _ hX
    · have hgα : gP α = 0 := dif_neg hα
      rw [hgα]
      simp
  have hprodmem : ∀ f : Fin (m + 1) → Fin (L + 1),
      (∏ i, gP (f i)) ∈ IP := by
    intro f
    have hcard_sum : (Finset.univ : Finset (Fin (m + 1))).card =
        ∑ α : Fin (L + 1),
          (Finset.univ.filter (fun i => f i = α)).card :=
      Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := f) (by intro x _; exact Finset.mem_univ _)
    obtain ⟨α0, hα0⟩ : ∃ α : Fin (L + 1),
        n + 1 ≤ (Finset.univ.filter (fun i => f i = α)).card := by
      by_contra hcon
      push_neg at hcon
      have hle_sum : (∑ α : Fin (L + 1),
            (Finset.univ.filter (fun i => f i = α)).card) ≤
          ∑ _α : Fin (L + 1), n :=
        Finset.sum_le_sum fun α _ => Nat.le_of_lt_succ (hcon α)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hle_sum
      rw [Finset.card_univ, Fintype.card_fin] at hcard_sum
      omega
    have hgroup : (∏ i, gP (f i)) =
        ∏ α, (gP α) ^ ((Finset.univ.filter (fun i => f i = α)).card) := by
      rw [← Finset.prod_fiberwise_of_maps_to' (s := Finset.univ)
        (t := Finset.univ) (g := f) (f := gP)
        (by intro x _; exact Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun α _ => Finset.prod_const _
    rw [hgroup]
    have hα0mem : (gP α0) ^
        ((Finset.univ.filter (fun i => f i = α0)).card) ∈ IP := by
      have hdecomp : (gP α0) ^
            ((Finset.univ.filter (fun i => f i = α0)).card) =
          (gP α0) ^
              ((Finset.univ.filter (fun i => f i = α0)).card - (n + 1)) *
            (gP α0) ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hdecomp]
      exact Ideal.mul_mem_left _ _ (hgpow α0)
    have hprod_eq := Finset.mul_prod_erase Finset.univ
      (fun α => (gP α) ^ ((Finset.univ.filter (fun i => f i = α)).card))
      (Finset.mem_univ α0)
    rw [← hprod_eq, mul_comm]
    exact Ideal.mul_mem_left _ _ hα0mem
  have hsPpow : sP ^ (m + 1) ∈ IP := by
    have hpowprod : sP ^ (m + 1) = ∏ _i : Fin (m + 1), sP := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpowprod]
    show (∏ _i : Fin (m + 1), ∑ α, M γ α • gP α) ∈ IP
    rw [Fintype.prod_sum]
    apply Ideal.sum_mem
    intro pfn _
    rw [Finset.prod_smul]
    exact Submodule.smul_mem (Submodule.restrictScalars ℂ IP)
      (∏ i, M γ (pfn i)) (hprodmem pfn)
  have htransfer : (sP ^ (m + 1)) ⊗ₜ[ℂ]
      (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) ∈ Sn := by
    have hle_map : Ideal.map inc.toRingHom IP ≤ Sn := by
      rw [hIPdef, Ideal.map_span, Ideal.span_le]
      rintro y ⟨z, ⟨e, rfl⟩, rfl⟩
      show inc.toRingHom (if e.1.1 ≤ n + 1 then (MvPolynomial.X e) ^ (n + 1)
        else MvPolynomial.X e) ∈ Sn
      by_cases he : e.1.1 ≤ n + 1
      · rw [if_pos he]
        have hgenmem : (natBulkGenerator ℂ d e.1) ^ (n + 1) ∈ Sn := by
          rw [hSndef]
          refine Ideal.subset_span ⟨⟨e.1.1, e.1.2⟩, ?_⟩
          show (if e.1.1 ≤ n + 1 then (natBulkGenerator ℂ d e.1) ^ (n + 1)
            else natBulkGenerator ℂ d e.1) = (natBulkGenerator ℂ d e.1) ^ (n + 1)
          rw [if_pos he]
        show inc ((MvPolynomial.X e) ^ (n + 1)) ∈ Sn
        rw [map_pow, hinc_apply, ← natBulkGenerator_of_even ℂ d e.1 e.2]
        exact hgenmem
      · rw [if_neg he]
        have hgenmem : natBulkGenerator ℂ d e.1 ∈ Sn := by
          rw [hSndef]
          refine Ideal.subset_span ⟨⟨e.1.1, e.1.2⟩, ?_⟩
          show (if e.1.1 ≤ n + 1 then (natBulkGenerator ℂ d e.1) ^ (n + 1)
            else natBulkGenerator ℂ d e.1) = natBulkGenerator ℂ d e.1
          rw [if_neg he]
        show inc (MvPolynomial.X e) ∈ Sn
        rw [hinc_apply, ← natBulkGenerator_of_even ℂ d e.1 e.2]
        exact hgenmem
    have hmemmap := hle_map (Ideal.mem_map_of_mem inc.toRingHom hsPpow)
    show inc (sP ^ (m + 1)) ∈ Sn
    rwa [hinc_apply]
  rw [hrepA]
  have hpowinc : (sP ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) ^ (m + 1) =
      (sP ^ (m + 1)) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) := by
    rw [← hinc_apply sP, ← map_pow, hinc_apply]
  rw [hpowinc]
  exact htransfer

/-- Such a substitution is continuous for the bulk ideal filtration: for every target
level `n` there is a source level `m` whose ideal maps into the `n`-th. -/
theorem bulkLinearSubstitutionSuperPolyFiltration
    {d : {k : ℕ // 0 < k} → ℕ}
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (φ : TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) →ₐ[ℂ]
        TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))
    (hφ : ∀ k : {k : ℕ // 0 < k},
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j M k) :
    ∀ n : ℕ, ∃ m : ℕ, ∀ x ∈ (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).1 m,
      φ x ∈ (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).1 n := by
  classical
  intro n
  set Ssum : ℕ := ∑ β : Fin (L + 1), (j β).1 with hSsum
  set m : ℕ := max (max n ((L + 1) * n)) (max Ssum 1) with hmdef
  have hm_n : n ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_prod : (L + 1) * n ≤ m :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_one : 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm_j : ∀ β : Fin (L + 1), (j β).1 ≤ m + 1 := by
    intro β
    have hle : (j β).1 ≤ Ssum :=
      Finset.single_le_sum (f := fun γ : Fin (L + 1) => (j γ).1)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ β)
    have hSm : Ssum ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hJn := BlowupCoefficientRings.superPolyBulkFiltration_ideal_span ℂ d n
  have hJm := BlowupCoefficientRings.superPolyBulkFiltration_ideal_span ℂ d m
  refine ⟨m, ?_⟩
  rw [hJm, hJn]
  set Sn : Ideal (TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
      (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) :=
    Ideal.span (Set.range fun a : ℕ+ =>
      if (a : ℕ) ≤ n + 1 then (natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ^ (n + 1)
      else natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) with hSndef
  set Sm : Ideal (TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
      (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) :=
    Ideal.span (Set.range fun a : ℕ+ =>
      if (a : ℕ) ≤ m + 1 then (natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ^ (m + 1)
      else natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) with hSmdef
  have hmem_n : ∀ a : ℕ+,
      (if (a : ℕ) ≤ n + 1 then (natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ^ (n + 1)
       else natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ∈ Sn := by
    intro a
    rw [hSndef]
    exact Ideal.subset_span ⟨a, rfl⟩
  have hgen : ∀ a : ℕ+,
      φ (if (a : ℕ) ≤ m + 1 then
          (natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ^ (m + 1)
         else natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ∈ Sn := by
    intro a
    set k : {k : ℕ // 0 < k} := ⟨(a : ℕ), a.2⟩ with hkdef
    have hkval : k.1 = (a : ℕ) := rfl
    have hφk := hφ k
    by_cases hle : (a : ℕ) ≤ m + 1
    · rw [if_pos hle, map_pow, hφk]
      by_cases hmem : ∃ γ, j γ = k
      · obtain ⟨γ, hγ⟩ := hmem
        have hsubst : bulkLinearSubstitution (natBulkGenerator ℂ d) j M k =
            ∑ α, M γ α • natBulkGenerator ℂ d (j α) := by
          rw [← hγ]
          exact bulkLinearSubstitution_apply_of_mem _ j M hj γ
        rw [hsubst]
        by_cases hγpar : Even (d (j γ))
        · exact bulkLinearSubstitutionSuperPolyFiltration_even j M hM hm_prod γ hγpar
        · have hγodd : Odd (d (j γ)) := Nat.not_even_iff_odd.mp hγpar
          set v : ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ) :=
            ∑ α, if h : Odd (d (j α)) then
              M γ α • (Finsupp.single ⟨j α, h⟩ (1 : ℂ)) else 0 with hvdef
          have hrepOdd : (∑ α, M γ α • natBulkGenerator ℂ d (j α)) =
              (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ]
                ExteriorAlgebra.ι ℂ v := by
            show (∑ α, M γ α • natBulkGenerator ℂ d (j α)) =
              (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ]
                ExteriorAlgebra.ι ℂ (∑ α, if h : Odd (d (j α)) then
                  M γ α • (Finsupp.single ⟨j α, h⟩ (1 : ℂ)) else 0)
            rw [map_sum, TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            by_cases hα : Odd (d (j α))
            · rw [dif_pos hα, natBulkGenerator_of_odd ℂ d (j α) hα, map_smul,
                TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            · have hM0 : M γ α = 0 := by
                by_contra hne
                have hod : Odd (d (j α)) := by
                  rw [← hM γ α hne]
                  exact hγodd
                exact hα hod
              simp [hM0, hα]
          have hsq0 : (∑ α, M γ α • natBulkGenerator ℂ d (j α)) ^ 2 = 0 := by
            rw [hrepOdd, pow_two, Algebra.TensorProduct.tmul_mul_tmul,
              ExteriorAlgebra.ι_sq_zero]
            simp
          obtain ⟨t, ht⟩ : ∃ t, m + 1 = t + 2 := ⟨m - 1, by omega⟩
          rw [ht, pow_add, hsq0, mul_zero]
          exact zero_mem _
      · rw [bulkLinearSubstitution_apply_of_not_mem _ j M k hmem]
        by_cases han : (a : ℕ) ≤ n + 1
        · have hbase : (natBulkGenerator ℂ d k) ^ (n + 1) ∈ Sn := by
            have h1 := hmem_n a
            rwa [if_pos han] at h1
          have hdecomp : (natBulkGenerator ℂ d k) ^ (m + 1) =
              (natBulkGenerator ℂ d k) ^ (m - n) * (natBulkGenerator ℂ d k) ^ (n + 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hdecomp]
          exact Ideal.mul_mem_left _ _ hbase
        · have hbase : natBulkGenerator ℂ d k ∈ Sn := by
            have h1 := hmem_n a
            rwa [if_neg han] at h1
          rw [pow_succ]
          exact Ideal.mul_mem_left _ _ hbase
    · rw [if_neg hle, hφk]
      by_cases hmem : ∃ γ, j γ = k
      · obtain ⟨γ, hγ⟩ := hmem
        exfalso
        have h1 := hm_j γ
        rw [hγ, hkval] at h1
        omega
      · rw [bulkLinearSubstitution_apply_of_not_mem _ j M k hmem]
        have han : ¬ (a : ℕ) ≤ n + 1 := by omega
        have h1 := hmem_n a
        rwa [if_neg han] at h1
  intro x hx
  have hmaple : Ideal.map φ.toRingHom Sm ≤ Sn := by
    rw [hSmdef, Ideal.map_span, Ideal.span_le]
    rintro y ⟨z, ⟨a, rfl⟩, rfl⟩
    exact hgen a
  have hmem := hmaple (Ideal.mem_map_of_mem φ.toRingHom hx)
  exact hmem

end HodgeAtoms
