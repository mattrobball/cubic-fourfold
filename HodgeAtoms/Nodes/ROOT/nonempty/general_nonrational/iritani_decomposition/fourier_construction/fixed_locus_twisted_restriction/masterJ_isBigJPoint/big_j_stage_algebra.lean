module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.big_j_stage_neg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open scoped BigOperators TensorProduct

namespace HodgeAtoms

open QRR

/-- Abstract stage-level assembly showing that `z` times the genus-zero J-function built from a
super-symmetric pairing, multilinear basis correlators, parity selection, and the genus-zero string
equations forms a big J stage family for the linear bulk input `∑ x_{i,k} λ^k b_i`. -/
@[blueprint "HodgeAtoms.isBigJStageFamily_of_genusZeroJ"]
theorem isBigJStageFamily_of_genusZeroJ
    {Γ : Type} [AddCommMonoid Γ]
    (degΓ : Γ →+ ℤ) (hdegΓ : ∀ d, Even (degΓ d))
    (ω : Γ → ℝ) (hω0 : ω 0 = 0) (hω : ∀ n : ℕ, {d : Γ | ω d < (n : ℝ)}.Finite)
    {N : ℕ} (deg : Fin N → ℕ) (pos : Fin N ×ₗ ℕ → ℕ)
    (hpos : ∀ n : ℕ, {a : Fin N ×ₗ ℕ | pos a ≤ n}.Finite)
    {M : Type} [AddCommGroup M] [Module (Polynomial ℂ) M]
    (b : Module.Basis (Fin N) (Polynomial ℂ) M) (bd : Fin N → M) (one : M)
    (B : M ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) M)
    (cor : Γ → ℕ → List M → Module.Dual (Polynomial ℂ) M)
    (corr : ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin m → ℕ) → Polynomial ℂ)
    (hdual : ∀ i j, B (b j) (bd i) = if i = j then 1 else 0)
    (hsymm : ∀ (i : Fin N) (x : M), B (b i) x = ((-1 : Polynomial ℂ) ^ (deg i)) * B x (b i))
    (hmatch : ∀ (d : Γ) (k₀ : ℕ) (word : List (Fin N ×ₗ ℕ)) (i : Fin N),
      cor d k₀
        (word.map (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)) (b i) =
        (Polynomial.X ^ (word.map (fun a => (ofLex a).2)).sum) *
          corr (word.length + 1) d
            (Fin.snoc (fun j : Fin word.length => (ofLex (word.get j)).1) i)
            (Fin.snoc (fun _ : Fin word.length => 0) k₀))
    (hparity : ∀ (r : ℕ) (d : Γ) (idx : Fin r → Fin N) (i : Fin N) (k₀ : ℕ),
      corr (r + 1) d (Fin.snoc idx i) (Fin.snoc (fun _ : Fin r => 0) k₀) ≠ 0 →
        Even ((∑ j : Fin r, (deg (idx j) : ℤ)) + (deg i : ℤ)))
    (hstr0_one : ∀ x : M, cor 0 0 [one, x] = B x)
    (hstr0_zero : ∀ (d : Γ) (w : List M), ¬ (d = 0 ∧ w.length = 1) → cor d 0 (one :: w) = 0)
    (hstr_succ_zero : ∀ (k₀ : ℕ) (x : M), cor 0 (k₀ + 1) [one, x] = 0)
    (hstr_succ : ∀ (d : Γ) (k₀ : ℕ) (w : List M), ¬ (d = 0 ∧ w.length ≤ 1) →
      cor d (k₀ + 1) (one :: w) = cor d k₀ w) :
    let degx : Fin N ×ₗ ℕ → ℤ := fun a => 2 - (deg (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
    let odd : Fin N ×ₗ ℕ → Bool := fun a => decide (deg (ofLex a).1 % 2 = 1)
    let bulk : Fin N ×ₗ ℕ → M := fun a =>
      ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
    IsBigJStageFamily degΓ ω degx pos b deg bd one corr (fun d m i =>
      if i - 1 ≤ 0 then equivariantGenusZeroJFunction B one bulk odd cor d m (-(i - 1)).toNat else 0) := by
  classical
  dsimp only
  let J := Fin N ×ₗ ℕ
  let degx : J → ℤ := fun a => 2 - (deg (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
  let odd : J → Bool := fun a => decide (deg (ofLex a).1 % 2 = 1)
  let bulk : J → M := fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
  let aFam : Γ → (J →₀ ℕ) → ℤ → M := fun d m i =>
    if i - 1 ≤ 0 then equivariantGenusZeroJFunction B one bulk odd cor d m (-(i - 1)).toNat else 0
  have hsingle0 : ∀ {n : ℕ},
      (HahnSeries.single (0 : ℤ) (0 : EulerStage ω degx pos n) :
        LaurentSeries (EulerStage ω degx pos n)) = 0 := by
    intro n; ext k; simp
  let t : ∀ n : ℕ, EulerLoopStage ω degx pos (Fin N →₀ ℂ) n := fun n =>
    ∑ a ∈ (hpos n).toFinset,
      (HahnSeries.single (0 : ℤ)
        (eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))) :
            LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] Finsupp.single (ofLex a).1 1
  rw [isBigJStageFamily_iff]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  -- 1. Transitions truncate t (n + 1) to t n
  · intro n
    have htr_mon : ∀ (d : Γ) (m : J →₀ ℕ),
        eulerStageTransition ω degx pos n (eulerStageMonomial ω degx pos (n + 1) d m) =
          eulerStageMonomial ω degx pos n d m := by
      intro d m
      rw [eulerStageMonomial_def, eulerStageMonomial_def, eulerStageTransition_def]
      rfl
    have htr_laur : ∀ u : LaurentPolynomial ℂ,
        eulerStageTransition ω degx pos n (laurentToEulerStage ω degx pos (n + 1) u) =
          laurentToEulerStage ω degx pos n u := by
      intro u
      rw [laurentToEulerStage_def, laurentToEulerStage_def, eulerStageTransition_def]
      rfl
    have htr_single : ∀ s : EulerStage ω degx pos (n + 1),
        eulerLaurentTransition ω degx pos n (HahnSeries.single (0 : ℤ) s) =
          HahnSeries.single (0 : ℤ) (eulerStageTransition ω degx pos n s) := by
      intro s
      rw [eulerLaurentTransition_apply]
      ext k
      simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
      split_ifs
      · rfl
      · exact map_zero _
    dsimp only [t]
    rw [map_sum]
    have hsub : (hpos n).toFinset ⊆ (hpos (n + 1)).toFinset := by
      intro a ha
      rw [Set.Finite.mem_toFinset] at ha ⊢
      exact ha.trans (Nat.le_succ n)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [eulerLoopTransition_def, TensorProduct.map_tmul, LinearMap.id_apply, htr_single,
        map_mul, htr_mon, htr_laur]
    · intro a _ hnot
      rw [eulerLoopTransition_def, TensorProduct.map_tmul, LinearMap.id_apply, htr_single,
        map_mul, htr_mon, htr_laur]
      have hgt : ¬ pos a ≤ n := fun hle => hnot ((Set.Finite.mem_toFinset (hpos n)).mpr hle)
      have hzero : eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) = 0 := by
        apply eulerStageMonomial_eq_zero_of_not
        rintro ⟨-, -, hgood⟩
        exact hgt (hgood a (by simp)).1
      rw [hzero, zero_mul, hsingle0, TensorProduct.zero_tmul]
  -- 2. Membership in the even-degree polynomial span
  · intro n
    dsimp only [t]
    refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ?_
    refine ⟨0, Finsupp.single a 1, (ofLex a).2, 0, Finsupp.single (ofLex a).1 1, ?_, rfl⟩
    intro i hi
    have hi_eq : i = (ofLex a).1 := by
      have hne : Finsupp.single (ofLex a).1 (1 : ℂ) i ≠ 0 := Finsupp.mem_support_iff.mp hi
      by_contra h
      exact hne (by rw [Finsupp.single_apply, ite_eq_right (fun heq => h heq.symm)])
    subst hi_eq
    rw [map_zero, zero_add, Finsupp.sum_single_index (by simp)]
    refine ⟨1 - ((ofLex a).2 : ℤ), ?_⟩
    ring
  -- 3. t 0 = 0
  · dsimp only [t]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hzero : eulerStageMonomial ω degx pos 0 0 (Finsupp.single a 1) = 0 := by
      apply eulerStageMonomial_eq_zero_of_not
      rintro ⟨-, hdeg, -⟩
      have hd1 : (Finsupp.single a 1).degree = 1 := by simp [Finsupp.degree_apply]
      omega
    rw [hzero, zero_mul, hsingle0, TensorProduct.zero_tmul]
  -- 4. Stage coefficient equation for all n : ℕ and k : ℤ
  · intro n k
    have hsbc_zero_left : ∀ h : M, stageBasisCoordinates ω degx pos b n 0 h = 0 := by
      intro h; rw [stageBasisCoordinates_def]
      refine Finset.sum_eq_zero fun j _ => by simp
    have hsbc_zero_right : ∀ s : EulerStage ω degx pos n,
        stageBasisCoordinates ω degx pos b n s 0 = 0 := by
      intro s; rw [stageBasisCoordinates_def]
      refine Finset.sum_eq_zero fun j _ => by simp
    have hsbc_add_left : ∀ (s₁ s₂ : EulerStage ω degx pos n) (h : M),
        stageBasisCoordinates ω degx pos b n (s₁ + s₂) h =
          stageBasisCoordinates ω degx pos b n s₁ h + stageBasisCoordinates ω degx pos b n s₂ h := by
      intro s₁ s₂ h
      simp only [stageBasisCoordinates_def, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
    have hsbc_add_right : ∀ (s : EulerStage ω degx pos n) (h₁ h₂ : M),
        stageBasisCoordinates ω degx pos b n s (h₁ + h₂) =
          stageBasisCoordinates ω degx pos b n s h₁ + stageBasisCoordinates ω degx pos b n s h₂ := by
      intro s h₁ h₂
      simp only [stageBasisCoordinates_def, map_add, Finsupp.add_apply, mul_add,
        TensorProduct.add_tmul, Finset.sum_add_distrib]
    have hsbc_sum_left : ∀ {ι : Type} (S : Finset ι) (f : ι → EulerStage ω degx pos n) (h : M),
        stageBasisCoordinates ω degx pos b n (∑ x ∈ S, f x) h =
          ∑ x ∈ S, stageBasisCoordinates ω degx pos b n (f x) h := by
      intro ι S f h
      induction S using Finset.induction with
      | empty => simp [hsbc_zero_left]
      | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hsbc_add_left, ih]
    have hsbc_sum_right : ∀ {ι : Type} (S : Finset ι) (s : EulerStage ω degx pos n) (f : ι → M),
        stageBasisCoordinates ω degx pos b n s (∑ x ∈ S, f x) =
          ∑ x ∈ S, stageBasisCoordinates ω degx pos b n s (f x) := by
      intro ι S s f
      induction S using Finset.induction with
      | empty => simp [hsbc_zero_right]
      | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hsbc_add_right, ih]
    have hsbc_smul_right : ∀ (s : EulerStage ω degx pos n) (p : Polynomial ℂ) (h : M),
        stageBasisCoordinates ω degx pos b n s (p • h) =
          stageBasisCoordinates ω degx pos b n
            (s * laurentToEulerStage ω degx pos n (Polynomial.toLaurent p)) h := by
      intro s p h
      simp only [stageBasisCoordinates_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
        map_mul, mul_assoc]
    have hsbc_basis : ∀ (s : EulerStage ω degx pos n) (i : Fin N),
        stageBasisCoordinates ω degx pos b n s (b i) = s ⊗ₜ[ℂ] Finsupp.single i 1 := by
      intro s i
      rw [stageBasisCoordinates_def, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (Ne.symm hji), map_zero,
          map_zero, mul_zero, TensorProduct.zero_tmul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcoeff_t : ∀ r : ℤ, eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n r (t n) =
        if r = 0 then
          ∑ a ∈ (hpos n).toFinset,
            (eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))) ⊗ₜ[ℂ]
              Finsupp.single (ofLex a).1 1
        else 0 := by
      intro r
      dsimp only [t]
      rw [map_sum]
      split_ifs with hr
      · subst hr
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
        change (HahnSeries.single (0 : ℤ) _).coeff 0 ⊗ₜ[ℂ] _ = _
        rw [HahnSeries.coeff_single_same]
      · refine Finset.sum_eq_zero fun a _ => ?_
        rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
        change (HahnSeries.single (0 : ℤ) _).coeff r ⊗ₜ[ℂ] _ = 0
        rw [HahnSeries.coeff_single_of_ne hr, TensorProduct.zero_tmul]
    -- Finite support P of stage monomials at stage n
    let Spos : Set J := {a | pos a ≤ n}
    have _ : Finite Spos := (hpos n).to_subtype
    let _ : Fintype Spos := Fintype.ofFinite Spos
    let Mset : Set (J →₀ ℕ) := {m | m.degree ≤ n ∧ ∀ j, m j ≠ 0 → pos j ≤ n}
    have hMfin : Mset.Finite := by
      let f : {m : J →₀ ℕ // m ∈ Mset} → (Spos → Fin (n + 1)) := fun m j =>
        ⟨m.1 j.1, Nat.lt_succ_of_le (le_trans (Finsupp.le_degree j.1 m.1) m.2.1)⟩
      have hf : Function.Injective f := by
        intro m1 m2 h
        apply Subtype.ext
        apply Finsupp.ext
        intro j
        by_cases hj : pos j ≤ n
        · exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
        · have h1 : m1.1 j = 0 := by by_contra hne; exact hj (m1.2.2 j hne)
          have h2 : m2.1 j = 0 := by by_contra hne; exact hj (m2.2.2 j hne)
          rw [h1, h2]
      have _ : Finite {m : J →₀ ℕ // m ∈ Mset} := Finite.of_injective f hf
      exact Set.finite_coe_iff.mp inferInstance
    let P : Finset (Γ × (J →₀ ℕ)) := (hω (n + 1)).toFinset ×ˢ hMfin.toFinset
    have hPzero : ∀ p : Γ × (J →₀ ℕ), p ∉ P → eulerStageMonomial ω degx pos n p.1 p.2 = 0 := by
      intro p hp
      apply eulerStageMonomial_eq_zero_of_not
      intro hgood
      apply hp
      rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact ⟨hgood.1, hgood.2.1, fun j hj => (hgood.2.2 j hj).1⟩
    have hfinsum_P : (∑ᶠ p : Γ × (J →₀ ℕ), stageBasisCoordinates ω degx pos b n
        (eulerStageMonomial ω degx pos n p.1 p.2) (aFam p.1 p.2 k)) =
        ∑ p ∈ P, stageBasisCoordinates ω degx pos b n
          (eulerStageMonomial ω degx pos n p.1 p.2) (aFam p.1 p.2 k) := by
      refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
      by_contra hnot
      exact hp (by dsimp only; rw [hPzero p hnot, hsbc_zero_left])
    rw [hfinsum_P]
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · -- Case k < 0
      rw [ite_eq_right (ne_of_lt (lt_trans hk_neg zero_lt_one)), hcoeff_t k,
        ite_eq_right (ne_of_lt hk_neg), zero_add, zero_add, ite_eq_left hk_neg]
      set k₀ : ℕ := (-k - 1).toNat
      have hneg_k_sub : (-(k - 1)).toNat = k₀ + 2 := by omega
      have hB_expand : ∀ u : M, u = ∑ i : Fin N, (B (b i) u) • bd i := by
        intro u
        let v := ∑ i : Fin N, (B (b i) u) • bd i
        have hBj : ∀ j : Fin N, B (b j) v = B (b j) u := by
          intro j
          change B (b j) (∑ i : Fin N, (B (b i) u) • bd i) = B (b j) u
          rw [map_sum, Finset.sum_eq_single j]
          · rw [map_smul, smul_eq_mul, hdual, ite_eq_left rfl, mul_one]
          · intro i _ hij
            rw [map_smul, smul_eq_mul, hdual, ite_eq_right hij, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hBx : ∀ x : M, B x v = B x u := by
          intro x
          have hBsum : B (∑ j : Fin N, b.repr x j • b j) = ∑ j : Fin N, b.repr x j • B (b j) := by
            change B.toLinearMap (∑ j : Fin N, b.repr x j • b j) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => map_smul B.toLinearMap _ _
          rw [← b.sum_repr x, hBsum, LinearMap.sum_apply, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun j _ => by simp only [LinearMap.smul_apply, hBj j]
        have hφ : ∀ φ : Module.Dual (Polynomial ℂ) M, φ v = φ u := by
          intro φ
          have := hBx (B.symm φ)
          rwa [LinearEquiv.apply_symm_apply] at this
        apply b.repr.injective
        apply Finsupp.ext
        intro j
        exact (hφ (b.coord j)).symm
      have hB_symm_expand : ∀ φ : Module.Dual (Polynomial ℂ) M,
          B.symm φ = ∑ i : Fin N, (((-1 : Polynomial ℂ) ^ (deg i)) * φ (b i)) • bd i := by
        intro φ
        conv_lhs => rw [hB_expand (B.symm φ)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsymm i (B.symm φ), LinearEquiv.apply_symm_apply]
      have hLHS_term : ∀ p : Γ × (J →₀ ℕ),
          aFam p.1 p.2 k =
            if ¬ (p.1 = 0 ∧ p.2.degree ≤ 1) then
              ∑ i : Fin N,
                (((-1 : Polynomial ℂ) ^ (deg i)) *
                  descendantBulkCoefficient odd p.2 (fun word => cor p.1 k₀ (word.map bulk)) (b i)) •
                  bd i
            else 0 := by
        intro p
        dsimp only [aFam]
        rw [ite_eq_left (by omega : k - 1 ≤ 0), hneg_k_sub]
        unfold equivariantGenusZeroJFunction
        dsimp only
        by_cases h00 : p.1 = 0 ∧ p.2 = 0
        · rw [ite_eq_left h00, ite_eq_right (by intro h; exact h ⟨h00.1, by simp [h00.2]⟩)]
        · rw [ite_eq_right h00]
          by_cases h01 : p.1 = 0 ∧ p.2.degree ≤ 1
          · rw [ite_eq_right (not_not.mpr h01)]
            have hm_ne : p.2 ≠ 0 := fun hm => h00 ⟨h01.1, hm⟩
            have hm_deg1 : p.2.degree = 1 := by
              have hpos_deg : 0 < p.2.degree := by
                by_contra hle
                exact hm_ne ((Finsupp.degree_eq_zero_iff p.2).mp (by omega))
              omega
            have hdbc0 : descendantBulkCoefficient odd p.2
                (fun word => cor p.1 (k₀ + 1) (one :: word.map bulk)) = 0 := by
              apply descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero
              intro word hperm
              rw [List.mem_toFinset, List.mem_permutations] at hperm
              have hlen : word.length = 1 := by
                rw [hperm.length_eq, Multiset.length_toList, Finsupp.card_toMultiset]
                exact hm_deg1
              rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
              rw [h01.1]
              exact hstr_succ_zero k₀ (bulk a)
            rw [hdbc0, map_zero]
          · rw [ite_eq_left h01, hB_symm_expand]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 2
            have heval_eq : descendantBulkCoefficient odd p.2
                (fun word => cor p.1 (k₀ + 1) (one :: word.map bulk)) =
                descendantBulkCoefficient odd p.2 (fun word => cor p.1 k₀ (word.map bulk)) := by
              by_cases hrep : ∃ j ∈ p.2.support, odd j = true ∧ 1 < p.2 j
              · rw [descendantBulkCoefficient_of_repeated _ _ _ hrep,
                  descendantBulkCoefficient_of_repeated _ _ _ hrep]
              · rw [descendantBulkCoefficient_eq_sum_words _ _ _ hrep,
                  descendantBulkCoefficient_eq_sum_words _ _ _ hrep]
                congr 1
                refine Finset.sum_congr rfl fun word hw => ?_
                rw [List.mem_toFinset, List.mem_permutations] at hw
                have hlen : (word.map bulk).length = p.2.degree := by
                  rw [List.length_map, hw.length_eq, Multiset.length_toList,
                    Finsupp.card_toMultiset]
                  rfl
                congr 1
                exact hstr_succ p.1 k₀ (word.map bulk) (by rwa [hlen])
            rw [heval_eq]
      calc (∑ p ∈ P, stageBasisCoordinates ω degx pos b n
            (eulerStageMonomial ω degx pos n p.1 p.2) (aFam p.1 p.2 k))
          = ∑ p ∈ P, ∑ i : Fin N, stageBasisCoordinates ω degx pos b n
              (if ¬ (p.1 = 0 ∧ p.2.degree ≤ 1) then
                eulerStageMonomial ω degx pos n p.1 p.2 *
                  laurentToEulerStage ω degx pos n (Polynomial.toLaurent
                    (((-1 : Polynomial ℂ) ^ (deg i)) *
                      descendantBulkCoefficient odd p.2
                        (fun word => cor p.1 k₀ (word.map bulk)) (b i)))
              else 0) (bd i) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hLHS_term p]
            by_cases h01 : ¬ (p.1 = 0 ∧ p.2.degree ≤ 1)
            · rw [ite_eq_left h01, hsbc_sum_right]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [ite_eq_left h01, hsbc_smul_right]
            · rw [ite_eq_right h01, hsbc_zero_right]
              symm
              refine Finset.sum_eq_zero fun i _ => by rw [ite_eq_right h01, hsbc_zero_left]
        _ = ∑ i : Fin N, ∑ p ∈ P, stageBasisCoordinates ω degx pos b n
              (if ¬ (p.1 = 0 ∧ p.2.degree ≤ 1) then
                eulerStageMonomial ω degx pos n p.1 p.2 *
                  laurentToEulerStage ω degx pos n (Polynomial.toLaurent
                    (((-1 : Polynomial ℂ) ^ (deg i)) *
                      descendantBulkCoefficient odd p.2
                        (fun word => cor p.1 k₀ (word.map bulk)) (b i)))
              else 0) (bd i) := Finset.sum_comm
        _ = ∑ i : Fin N, stageBasisCoordinates ω degx pos b n
              (equivariantBigJStageCoefficient degΓ ω degx pos deg corr n (t n) k₀ i) (bd i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hsbc_sum_left P _ (bd i)]
            congr 1
            rw [equivariantBigJStageCoefficient_eq_descendantBulk degΓ hdegΓ ω hω deg pos hpos b
              cor corr hmatch hparity n k₀ i]
            symm
            refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
            by_contra hnot
            apply hp
            dsimp only
            split_ifs
            · rfl
            · rw [hPzero p hnot, zero_mul]
    · -- Case k = 0
      rw [ite_eq_right (zero_ne_one : (0 : ℤ) ≠ 1), zero_add, ite_eq_right (lt_irrefl 0), add_zero,
        hcoeff_t 0, ite_eq_left rfl]
      have ha0 : ∀ p : Γ × (J →₀ ℕ),
          aFam p.1 p.2 0 =
            if p.1 = 0 ∧ p.2.degree = 1 then
              match p.2.toMultiset.toList with
              | [a] => bulk a
              | _ => 0
            else 0 := by
        intro p
        dsimp only [aFam]
        rw [ite_eq_left (by omega : (0 : ℤ) - 1 ≤ 0)]
        change equivariantGenusZeroJFunction B one bulk odd cor p.1 p.2 1 = _
        unfold equivariantGenusZeroJFunction
        dsimp only
        by_cases h00 : p.1 = 0 ∧ p.2 = 0
        · rw [ite_eq_left h00, ite_eq_right (by intro h; simp [h00.2] at h)]
        · rw [ite_eq_right h00]
          by_cases h01 : p.1 = 0 ∧ p.2.degree = 1
          · rw [ite_eq_left h01]
            have hlen : p.2.toMultiset.toList.length = 1 := by
              rw [Multiset.length_toList, Finsupp.card_toMultiset]
              exact h01.2
            rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
            rw [ha]
            have hpm : p.2 = Finsupp.single a 1 := by
              have h1 : p.2.toMultiset = {a} := by
                rw [← Multiset.coe_toList p.2.toMultiset, ha]
                rfl
              rw [← Finsupp.toMultiset_toFinsupp p.2, h1, Multiset.toFinsupp_singleton]
            have hnotrep : ¬ ∃ j ∈ p.2.support, odd j = true ∧ 1 < p.2 j := by
              rintro ⟨j, hj, -, hlt⟩
              rw [hpm] at hj hlt
              have hja : j = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
              subst hja
              simp at hlt
            rw [descendantBulkCoefficient_eq_sum_words _ _ _ hnotrep, ha]
            have hperm1 : [a].permutations.toFinset = {[a]} := by
              ext l; simp [List.mem_permutations]
            rw [hperm1, Finset.sum_singleton]
            have hinv0 : monomialInversionCount odd [a] = 0 := by
              rw [monomialInversionCount_eq_tails]
              simp
            have hcnt : [a].countP odd * ([a].countP odd - 1) / 2 = 0 := by
              cases h : odd a <;> simp [h]
            rw [hinv0, hcnt, add_zero, pow_zero, one_smul, List.length_singleton,
              Nat.factorial_one, Nat.cast_one, inv_one, one_smul, List.map_singleton, h01.1,
              hstr0_one, LinearEquiv.symm_apply_apply]
          · rw [ite_eq_right h01]
            have hdbc0 : descendantBulkCoefficient odd p.2
                (fun word => cor p.1 0 (one :: word.map bulk)) = 0 := by
              apply descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero
              intro word hperm
              rw [List.mem_toFinset, List.mem_permutations] at hperm
              have hlen : (word.map bulk).length = p.2.degree := by
                rw [List.length_map, hperm.length_eq, Multiset.length_toList,
                  Finsupp.card_toMultiset]
                rfl
              exact hstr0_zero p.1 (word.map bulk) (by rwa [hlen])
            rw [hdbc0, map_zero]
      symm
      refine Finset.sum_bij_ne_zero
        (fun a _ _ => ((0 : Γ), Finsupp.single a 1)) ?_ ?_ ?_ ?_
      · intro a ha hne
        have hposa : pos a ≤ n := (Set.Finite.mem_toFinset (hpos n)).mp ha
        by_cases hn : n = 0
        · exfalso
          apply hne
          subst hn
          have h0 : eulerStageMonomial ω degx pos 0 0 (Finsupp.single a 1) = 0 := by
            apply eulerStageMonomial_eq_zero_of_not
            rintro ⟨-, hdeg, -⟩
            have : (Finsupp.single a 1).degree = 1 := by simp [Finsupp.degree_apply]
            omega
          rw [h0, zero_mul, TensorProduct.zero_tmul]
        · rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
          dsimp only [Mset, Set.mem_ofPred_eq]
          refine ⟨by rw [hω0]; positivity, ?_, ?_⟩
          · change (Finsupp.single a 1).degree ≤ n
            have : (Finsupp.single a 1).degree = 1 := by simp [Finsupp.degree_apply]
            omega
          · intro j hj
            have hja : j = a := by
              by_contra hne
              exact hj (by rw [Finsupp.single_apply, ite_eq_right (fun heq => hne heq.symm)])
            exact hja ▸ hposa
      · intro a₁ _ _ a₂ _ _ h
        have h2 : Finsupp.single a₁ (1 : ℕ) = Finsupp.single a₂ 1 := congrArg Prod.snd h
        have hval := DFunLike.congr_fun h2 a₁
        by_contra hne
        rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hval
        exact one_ne_zero hval
      · intro p hp hne
        have hp_cond : p.1 = 0 ∧ p.2.degree = 1 := by
          by_contra hnot
          apply hne
          rw [ha0 p, ite_eq_right hnot, hsbc_zero_right]
        have hlen : p.2.toMultiset.toList.length = 1 := by
          rw [Multiset.length_toList, Finsupp.card_toMultiset]
          exact hp_cond.2
        rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
        have hpm : p.2 = Finsupp.single a 1 := by
          have h1 : p.2.toMultiset = {a} := by
            rw [← Multiset.coe_toList p.2.toMultiset, ha]
            rfl
          rw [← Finsupp.toMultiset_toFinsupp p.2, h1, Multiset.toFinsupp_singleton]
        have hposa : pos a ≤ n :=
          ((Set.Finite.mem_toFinset hMfin).mp (Finset.mem_product.mp hp).2).2 a (by rw [hpm]; simp)
        refine ⟨a, (Set.Finite.mem_toFinset (hpos n)).mpr hposa, ?_, ?_⟩
        · intro hz
          apply hne
          have hpeq : p = (0, Finsupp.single a 1) := Prod.ext hp_cond.1 hpm
          rw [hpeq, ha0, ite_eq_left ⟨rfl, by simp [Finsupp.degree_apply]⟩]
          have htl : (Finsupp.single a 1).toMultiset.toList = [a] := by
            rw [Finsupp.toMultiset_single, one_smul]
            exact Multiset.toList_singleton a
          rw [htl]
          dsimp only [bulk]
          rw [hsbc_smul_right, hsbc_basis, Polynomial.toLaurent_X_pow]
          exact hz
        · exact (Prod.ext hp_cond.1 hpm).symm
      · intro a _ _
        rw [ha0, ite_eq_left ⟨rfl, by simp [Finsupp.degree_apply]⟩]
        have htl : (Finsupp.single a 1).toMultiset.toList = [a] := by
          rw [Finsupp.toMultiset_single, one_smul]
          exact Multiset.toList_singleton a
        rw [htl]
        dsimp only [bulk]
        rw [hsbc_smul_right, hsbc_basis, Polynomial.toLaurent_X_pow]
    · -- Case k > 0
      rw [hcoeff_t k, ite_eq_right (ne_of_gt hk_pos), add_zero,
        ite_eq_right (not_lt.mpr (le_of_lt hk_pos)), add_zero]
      by_cases hk1 : k = 1
      · subst hk1
        rw [ite_eq_left rfl]
        have h00_mem : ((0 : Γ), (0 : J →₀ ℕ)) ∈ P := by
          rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
          exact ⟨by change ω 0 < _; rw [hω0]; positivity, by change (0 : J →₀ ℕ).degree ≤ n; simp,
            fun j hj => absurd rfl hj⟩
        rw [Finset.sum_eq_single ((0 : Γ), (0 : J →₀ ℕ))]
        · have hm00 : eulerStageMonomial ω degx pos n 0 0 = 1 := by
            rw [eulerStageMonomial_def, eulerPolyMonomial_zero, one_mul]
            simp
          have ha1 : aFam 0 0 1 = one := by
            dsimp only [aFam]
            rw [ite_eq_left (by omega : (1 : ℤ) - 1 ≤ 0)]
            change equivariantGenusZeroJFunction B one bulk odd cor 0 0 0 = one
            unfold equivariantGenusZeroJFunction
            simp
          rw [hm00, ha1]
        · intro p _ hne
          have ha1 : aFam p.1 p.2 1 = 0 := by
            dsimp only [aFam]
            rw [ite_eq_left (by omega : (1 : ℤ) - 1 ≤ 0)]
            change equivariantGenusZeroJFunction B one bulk odd cor p.1 p.2 0 = 0
            unfold equivariantGenusZeroJFunction
            dsimp only
            rw [ite_eq_right (fun h => hne (Prod.ext h.1 h.2))]
          rw [ha1, hsbc_zero_right]
        · intro h; exact absurd h00_mem h
      · rw [ite_eq_right hk1]
        refine Finset.sum_eq_zero fun p _ => ?_
        have ha_gt : aFam p.1 p.2 k = 0 := by
          dsimp only [aFam]
          rw [ite_eq_right (by omega : ¬ k - 1 ≤ 0)]
        rw [ha_gt, hsbc_zero_right]

end HodgeAtoms
