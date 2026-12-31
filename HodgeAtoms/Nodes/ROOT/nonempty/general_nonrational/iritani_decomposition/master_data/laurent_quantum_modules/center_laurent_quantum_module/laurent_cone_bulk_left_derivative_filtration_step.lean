module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration.api.ideal_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api

public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

/-- Filtration step for a raw left bulk derivative: for cone-and-bulk completion data over a
general graded coefficient algebra and a linear map with the Kronecker generator values, the
vanishing on first-factor pure tensors and the parity-twisted product rule of the raw bulk
derivatives, the derivative at `j` sends the filtration ideal at level `n + j.val` into the
filtration ideal at level `n`. -/
@[blueprint "laurent_cone_bulk_left_derivative_filtration_step"]
theorem laurentConeBulkLeftDerivativeFiltration_step
    (K : Type) [CommRing K] [Algebra ℂ K] (GS : ℤ → Submodule ℂ K)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData ℂ K GS C degC wt d)
    (D : {a : ℕ // 0 < a} →
      (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)) →ₗ[ℂ]
      (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)))
    (hgen : ∀ j l, D j (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l) = if j = l then 1 else 0)
    (hkill : ∀ j (x : TensorProduct ℂ K (AddMonoidAlgebra ℂ C)),
      D j (x ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = 0)
    (hprod : ∀ j f g, D j (f * g) = D j f * g +
      (if Odd (d j) then
        TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) f else f) *
        D j g)
    (j : {a : ℕ // 0 < a}) (n : ℕ)
    (x : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d))
    (hx : x ∈ data.J (n + j.val)) :
    D j x ∈ data.J n := by
  letI : Ring (TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) :=
    Algebra.TensorProduct.instRing
  letI : Algebra ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) :=
    Algebra.TensorProduct.instAlgebra
  letI : Ring (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) :=
    Algebra.TensorProduct.instRing
  letI : Algebra ℂ (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) :=
    Algebra.TensorProduct.instAlgebra
  haveI htwo : ∀ m, (data.J m).IsTwoSided :=
    data.quotData.twoSided
  have hJeq := data.J_eq
  obtain ⟨π, _hπ_tmul, hπ_apply, hπ_gen⟩ :=
    coneBulkParityRawMap_general_exists ℂ K C d
  have hmap_lTensor : ∀ (f : NatBulkSuperPolynomialAlgebra ℂ d →ₗ[ℂ]
        NatBulkSuperPolynomialAlgebra ℂ d)
      (y : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)),
      TensorProduct.map LinearMap.id f y = LinearMap.lTensor _ f y :=
    fun f y => rfl
  have hpar1 : natBulkSuperParityMap ℂ d
      (1 : NatBulkSuperPolynomialAlgebra ℂ d) = 1 := by
    have h1 : (1 : NatBulkSuperPolynomialAlgebra ℂ d) =
        (1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ)) :=
      Algebra.TensorProduct.one_def.symm
    rw [h1, natBulkSuperParityMap_tmul, map_one]
  have hgen_mem : ∀ (s : K) (m : AddMonoidAlgebra ℂ C)
      (b : NatBulkSuperPolynomialAlgebra ℂ d),
      (m ∈ AddMonoidAlgebra.supported ℂ ℂ
          {c : C | ((n + 1 : ℕ) : ℝ) ≤ wt c} ∨
        b ∈ (superPolyBulkFiltration ℂ d).1 n) →
      ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈ data.J n := by
    intro s m b hmb
    change ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈ (data.J n).restrictScalars ℂ
    rw [hJeq n]
    exact Submodule.subset_span ⟨s, m, b, rfl, hmb⟩
  have hJBmono : ∀ (k : ℕ) (b : NatBulkSuperPolynomialAlgebra ℂ d),
      b ∈ (superPolyBulkFiltration ℂ d).1 (n + k) →
        b ∈ (superPolyBulkFiltration ℂ d).1 n := by
    intro k
    induction k with
    | zero => intro b hb; simpa using hb
    | succ k ih =>
      intro b hb
      apply ih
      have hb' : b ∈ (superPolyBulkFiltration ℂ d).1 ((n + k) + 1) := by
        simpa [Nat.add_assoc] using hb
      exact (superPolyBulkFiltration ℂ d).2.2.2.2.1 (n + k) hb'
  have htwist_first : ∀ (sm : TensorProduct ℂ K (AddMonoidAlgebra ℂ C)),
      (if Odd (d j) then
        TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d)
          (sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) else
        sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) =
        sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d) := by
    intro sm
    by_cases hodd : Odd (d j)
    · simp only [if_pos hodd]
      rw [TensorProduct.map_tmul, LinearMap.id_apply, hpar1]
    · simp only [if_neg hodd]
  have hD_tmul : ∀ (sm : TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (b : NatBulkSuperPolynomialAlgebra ℂ d),
      D j (sm ⊗ₜ[ℂ] b) = (sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) *
        D j (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] b) := by
    intro sm b
    have hfact : (sm ⊗ₜ[ℂ] b) =
        (sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) *
          (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.one_def,
        mul_one, one_mul]
    simp only [hfact, hprod j _ _, hkill j sm, htwist_first sm, zero_mul,
      zero_add]
  have hDx : D j (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
      natBulkGenerator ℂ d j) = 1 := by
    rw [hgen j j, if_pos rfl]
  have hpow_ne : ∀ (l : {a : ℕ // 0 < a}), l ≠ j → ∀ m : ℕ,
      D j ((((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l) ^ m) = 0 := by
    intro l hl m
    induction m with
    | zero =>
      rw [pow_zero]
      have h1 : (1 : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d)) =
          (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (1 : NatBulkSuperPolynomialAlgebra ℂ d)) :=
        Algebra.TensorProduct.one_def.symm
      rw [h1]
      exact hkill j _
    | succ m ih =>
      have h0 : D j (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          natBulkGenerator ℂ d l) = 0 := by
        rw [hgen j l, if_neg (fun h => hl h.symm)]
      rw [pow_succ, hprod j _ _, ih, h0]
      simp
  have hpow : ∀ m : ℕ,
      D j ((((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d j) ^ (m + 1)) ∈
        Ideal.span {(((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          natBulkGenerator ℂ d j) ^ m} := by
    intro m
    induction m with
    | zero =>
      simp [hDx]
    | succ m ih =>
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp ih
      have hterm1 : D j ((((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            natBulkGenerator ℂ d j) ^ (m + 1)) *
          (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            natBulkGenerator ℂ d j) ∈
          Ideal.span {(((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            natBulkGenerator ℂ d j) ^ (m + 1)} := by
        refine Ideal.mem_span_singleton'.mpr ⟨t, ?_⟩
        rw [← ht, pow_succ]
        exact (mul_assoc _ _ _).symm
      have hexp : (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            natBulkGenerator ℂ d j) ^ ((m + 1) + 1) =
          (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            natBulkGenerator ℂ d j) ^ (m + 1) *
            (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d j) :=
        pow_succ _ _
      rw [hexp, hprod j _ _, hDx, mul_one]
      refine add_mem hterm1 ?_
      by_cases hodd : Odd (d j)
      · simp only [if_pos hodd]
        have htw : TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d)
            ((((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d j) ^ (m + 1)) =
            π ((((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d j) ^ (m + 1)) := by
          rw [hmap_lTensor, ← hπ_apply]
        rw [htw, map_pow, hπ_gen j, smul_pow, Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · simp only [if_neg hodd]
        exact Ideal.mem_span_singleton_self _
  have hbulk : ∀ b ∈ (superPolyBulkFiltration ℂ d).1 (n + j.val),
      D j (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] b) ∈
        data.J n := by
    intro b hb
    rw [superPolyBulkFiltration_ideal_span ℂ d (n + j.val)] at hb
    refine (Submodule.span_induction
      (p := fun b _ => b ∈ (superPolyBulkFiltration ℂ d).1 n ∧
        D j (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] b) ∈
          data.J n) ?_ ?_ ?_ ?_ hb).2
    · intro y hy
      obtain ⟨a, rfl⟩ := hy
      have hyN : (if (a : ℕ) ≤ (n + j.val) + 1 then
            natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩ ^ ((n + j.val) + 1) else
            natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ∈
          (superPolyBulkFiltration ℂ d).1 (n + j.val) := by
        rw [superPolyBulkFiltration_ideal_span ℂ d (n + j.val)]
        exact Ideal.subset_span (Set.mem_range_self a)
      refine ⟨hJBmono j.val _ hyN, ?_⟩
      show D j (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (if (a : ℕ) ≤ (n + j.val) + 1 then
          natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩ ^ ((n + j.val) + 1) else
          natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩)) ∈ data.J n
      by_cases hle : (a : ℕ) ≤ (n + j.val) + 1
      · rw [if_pos hle]
        by_cases hlj : (⟨(a : ℕ), a.2⟩ : {x : ℕ // 0 < x}) = j
        · have hgen_eq : natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩ =
              natBulkGenerator ℂ d j := by rw [hlj]
          rw [hgen_eq]
          have hXpow : (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                natBulkGenerator ℂ d j) ^ ((n + j.val) + 1) =
              (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                (natBulkGenerator ℂ d j ^ ((n + j.val) + 1))) := by
            simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.one_def]
          rw [← hXpow]
          have hxN : (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                natBulkGenerator ℂ d j) ^ (n + j.val) ∈ data.J n := by
            have hXpow2 : (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                  natBulkGenerator ℂ d j) ^ (n + j.val) =
                (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                  (natBulkGenerator ℂ d j ^ (n + j.val))) := by
              simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.one_def]
            rw [hXpow2]
            refine hgen_mem 1 1 _ (Or.inr ?_)
            rw [superPolyBulkFiltration_ideal_span ℂ d n]
            haveI htwospan : (Ideal.span (Set.range fun a : ℕ+ =>
                if (a : ℕ) ≤ n + 1 then
                  natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩ ^ (n + 1) else
                  natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩)).IsTwoSided := by
              rw [← superPolyBulkFiltration_ideal_span ℂ d n]
              exact (superPolyBulkFiltration ℂ d).2.2.2.2.2.1 n
            by_cases hjle : j.val ≤ n + 1
            · have hgenmem : natBulkGenerator ℂ d j ^ (n + 1) ∈
                  Ideal.span (Set.range fun a : ℕ+ =>
                    if (a : ℕ) ≤ n + 1 then
                      natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩ ^ (n + 1) else
                      natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) :=
                Ideal.subset_span ⟨⟨j.val, j.2⟩, by
                  simp only []
                  show (if j.val ≤ n + 1 then
                      natBulkGenerator ℂ d ⟨j.val, j.2⟩ ^ (n + 1) else
                      natBulkGenerator ℂ d ⟨j.val, j.2⟩) =
                    natBulkGenerator ℂ d j ^ (n + 1)
                  rw [if_pos hjle]⟩
              have hexp : n + j.val = (n + 1) + (j.val - 1) := by
                have hj0 := j.2
                omega
              rw [hexp, pow_add]
              exact Ideal.mul_mem_right _ _ hgenmem
            · have hgenmem : natBulkGenerator ℂ d j ∈
                  Ideal.span (Set.range fun a : ℕ+ =>
                    if (a : ℕ) ≤ n + 1 then
                      natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩ ^ (n + 1) else
                      natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) :=
                Ideal.subset_span ⟨⟨j.val, j.2⟩, by
                  simp only []
                  show (if j.val ≤ n + 1 then
                      natBulkGenerator ℂ d ⟨j.val, j.2⟩ ^ (n + 1) else
                      natBulkGenerator ℂ d ⟨j.val, j.2⟩) =
                    natBulkGenerator ℂ d j
                  rw [if_neg hjle]⟩
              have hexp : n + j.val = 1 + (n + j.val - 1) := by
                have hj0 := j.2
                omega
              rw [hexp, pow_add, pow_one]
              exact Ideal.mul_mem_right _ _ hgenmem
          exact (Ideal.span_singleton_le_iff_mem _).2 hxN (hpow (n + j.val))
        · have hXpow : (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ^ ((n + j.val) + 1) =
              (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                (natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩ ^ ((n + j.val) + 1))) := by
            simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.one_def]
          rw [← hXpow, hpow_ne _ hlj]
          exact Ideal.zero_mem _
      · rw [if_neg hle]
        have hne : (⟨(a : ℕ), a.2⟩ : {x : ℕ // 0 < x}) ≠ j := by
          intro h
          have hv := congrArg Subtype.val h
          simp only at hv
          omega
        rw [hgen j _, if_neg (fun h => hne h.symm)]
        exact Ideal.zero_mem _
    · refine ⟨Ideal.zero_mem _, ?_⟩
      simp only [TensorProduct.tmul_zero, map_zero]
      exact Ideal.zero_mem _
    · intro y₁ y₂ _ _ hy₁ hy₂
      refine ⟨add_mem hy₁.1 hy₂.1, ?_⟩
      rw [TensorProduct.tmul_add, map_add]
      exact add_mem hy₁.2 hy₂.2
    · intro r y _ hy
      obtain ⟨hyJBn, hyD⟩ := hy
      rw [smul_eq_mul]
      refine ⟨Ideal.mul_mem_left _ _ hyJBn, ?_⟩
      have hfact : (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (r * y)) =
          ((((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] r) *
            (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] y)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.one_def,
          mul_one]
      rw [hfact, hprod j _ _]
      refine add_mem ?_ ?_
      · exact Ideal.mul_mem_left _ _ (hgen_mem 1 1 y (Or.inr hyJBn))
      · exact Ideal.mul_mem_left _ _ hyD
  change x ∈ (data.J (n + j.val)).restrictScalars ℂ at hx
  rw [hJeq (n + j.val)] at hx
  change D j x ∈ (data.J n).restrictScalars ℂ
  refine Submodule.span_induction
    (p := fun y _ => D j y ∈ (data.J n).restrictScalars ℂ) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, m, b, rfl, hmb⟩
    show D j ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈ data.J n
    rw [hD_tmul (s ⊗ₜ[ℂ] m) b]
    rcases hmb with hm | hb
    · have hm_n : m ∈ AddMonoidAlgebra.supported ℂ ℂ
          {c : C | ((n + 1 : ℕ) : ℝ) ≤ wt c} := by
        refine AddMonoidAlgebra.supported_mono ?_ hm
        intro c hc
        simp only [Set.mem_setOf_eq] at hc ⊢
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + j.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.le_add_right n j.val) 1
        exact le_trans hle hc
      exact Ideal.mul_mem_right _ _ (hgen_mem s m 1 (Or.inl hm_n))
    · exact Ideal.mul_mem_left _ _ (hbulk b hb)
  · simp
  · intro y₁ y₂ _ _ hy₁ hy₂
    rw [map_add]
    exact add_mem hy₁ hy₂
  · intro c y _ hy
    rw [map_smul]
    exact Submodule.smul_mem _ c hy

end HodgeAtoms
