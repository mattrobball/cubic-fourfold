module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_term_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_reindexing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1

public section

open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) {H : Type} [Ring H] [Algebra ℂ H]
  {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ H) (deg : I → ℕ)
  (hΓ : ∀ d, Even (degΓ d)) (n : ℕ) (hP : IsSuperParity (stageParity degΓ ω degx pos n))
  (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
  (hcp : ∀ m d (w : Fin m → I) k, Odd (∑ i, deg (w i)) → corr m d (fun i => φ (w i)) k = 0)
  (hc2 : ∀ m a k, m ≤ 2 → corr m 0 a k = 0)
  (φd : I → H) (N : ℕ) (c : ℕ → H) (t : LoopStage ω degx pos H n)
  (ht : ∀ k a, loopCoord ω degx pos φ n k a t ∈ stageParity degΓ ω degx pos n ((deg a : ℤ) : ZMod 2))
  (𝔫 : AddSubgroup (Stage ω degx pos n)) (L : ℕ)
  (h𝔫L : ∀ l : List (Stage ω degx pos n), L ≤ l.length → (∀ x ∈ l, x ∈ 𝔫) → l.prod = 0)
  (ht𝔫 : ∀ (k : ℕ) a, loopCoord ω degx pos φ n (k : ℤ) a t ∈ 𝔫)
  (Dn : Finset Γ) (hDn : ∀ d, d ∉ Dn →
    Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) = 0)
  (B : ℕ) (hcB : ∀ m, m ≤ L → ∀ d ∈ Dn, ∀ a k, B ≤ ∑ i, k i → corr (m + 1) d a k = 0)

/-- The indices of the terms that can contribute on a stage. -/
def jSupport (L B : ℕ) (Dn : Finset Γ) : Finset (Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) :=
  (Finset.range (L + 1)).sigma fun m => Dn ×ˢ (Fintype.piFinset fun _ : Fin m => Finset.range B) ×ˢ
    (Finset.univ : Finset I) ×ˢ Finset.range B

omit [DecidableEq I] in
theorem sum_jSupport {M : Type*} [AddCommMonoid M]
    (f : (Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) → M) :
    ∑ a ∈ jSupport (I := I) L B Dn, f a = ∑ m ∈ Finset.range (L + 1), ∑ d ∈ Dn,
      ∑ k : Fin m → Fin B, ∑ i : I, ∑ k₀ ∈ Finset.range B, f ⟨m, d, fun j => k j, i, k₀⟩ := by
  rw [jSupport, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_product, sum_piFinset_range]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_product _ _ _

include hΓ hP hcp ht h𝔫L ht𝔫 hDn hcB in
theorem jTerm_eq_zero_of_notMem (a : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ)
    (ha : a ∉ jSupport (I := I) L B Dn) :
    jTerm degΓ ω degx pos corr φ deg φd N c n t a = 0 := by
  obtain ⟨m, d, k, i, k₀⟩ := a
  refine loopCoord_ext ω degx pos φ n _ _ fun κ b => ?_
  rw [loopCoord_jTerm degΓ ω degx pos φ deg hΓ n hP corr hcp φd N c t ht m d k i k₀ κ b, map_zero]
  split_ifs with hκ
  swap
  · rfl
  rw [Finset.sum_eq_zero, smul_zero]
  intro w _
  by_cases hd : d ∈ Dn
  swap
  · rw [hDn d hd, zero_mul, mul_zero]
  by_cases hm : m ≤ L
  swap
  · have h0 : wordProd (fun j => (deg (w j) : ℤ))
        (fun j => ((-1 : ℤ) ^ k j) • loopCoord ω degx pos φ n (k j : ℤ) (w j) t) = 0 := by
      rw [wordProd_def, h𝔫L _ (by rw [List.length_ofFn]; omega) fun x hx => ?_, smul_zero]
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hx
      exact zsmul_mem (ht𝔫 (k j) (w j)) _
    rw [h0, zero_mul]
  have hB : B ≤ ∑ j, (Fin.snoc (α := fun _ => ℕ) k k₀ : Fin (m + 1) → ℕ) j := by
    by_contra hlt
    rw [Fin.sum_univ_castSucc] at hlt
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hlt
    refine ha ?_
    rw [jSupport]
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    refine ⟨by omega, hd, fun j => ?_, by omega⟩
    have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  rw [hcB m hm d hd _ _ hB, mul_zero, mul_zero, map_zero, mul_zero, mul_zero]

include hΓ hP hcp hc2 ht h𝔫L ht𝔫 hDn hcB in
/-- The J-function on a stage is a finite sum. -/
theorem jStage_eq_sum : jStage degΓ ω degx pos corr φ deg φd N c n t =
    (HahnSeries.single 1 1 : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (1 : H) + t +
      ∑ a ∈ jSupport (I := I) L B Dn, jTerm degΓ ω degx pos corr φ deg φd N c n t a := by
  rw [jStage_def]
  congr 1
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext a
  simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe]
  refine and_congr_left fun ha => ⟨fun _ => ?_, fun _ => ?_⟩
  · by_contra h
    exact ha (jTerm_eq_zero_of_notMem degΓ ω degx pos φ deg hΓ n hP corr hcp φd N c t ht 𝔫 L h𝔫L ht𝔫
      Dn hDn B hcB a h)
  · obtain ⟨m, d, k, i, k₀⟩ := a
    by_contra h
    have h1 : m + 1 ≤ 2 ∧ d = 0 := by
      rw [mem_JIndex_iff] at h
      by_cases hd : d = 0
      · refine ⟨?_, hd⟩
        by_contra hm
        exact h ⟨fun h' => hm (by omega), fun h' => hm (by omega)⟩
      · exact absurd ⟨fun h' => hd h'.2, fun h' => hd h'.2⟩ h
    refine ha (loopCoord_ext ω degx pos φ n _ _ fun κ b => ?_)
    rw [loopCoord_jTerm degΓ ω degx pos φ deg hΓ n hP corr hcp φd N c t ht m d k i k₀ κ b, map_zero]
    split_ifs
    · rw [Finset.sum_eq_zero, smul_zero]
      intro w _
      rw [h1.2, hc2 _ _ _ h1.1, mul_zero, mul_zero, map_zero, mul_zero, mul_zero]
    · rfl

theorem loopCoord_dilaton (κ : ℤ) (b : I) :
    loopCoord ω degx pos φ n κ b
        ((HahnSeries.single 1 1 : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (1 : H)) =
      if κ = 1 then algebraMap ℂ (Stage ω degx pos n) (φ.repr 1 b) else 0 := by
  rw [loopCoord_tmul, HahnSeries.coeff_single, Algebra.algebraMap_eq_smul_one]
  split_ifs
  · rfl
  · exact smul_zero _

include hΓ hP hcp hc2 ht h𝔫L ht𝔫 hDn hcB in
/-- The nonnegative modes of the J-function are those of the dilaton-shifted input. -/
theorem loopCoord_jStage_nonneg (k : ℕ) (b : I) :
    loopCoord ω degx pos φ n (k : ℤ) b (jStage degΓ ω degx pos corr φ deg φd N c n t) =
      loopCoord ω degx pos φ n (k : ℤ) b t +
        if k = 1 then algebraMap ℂ (Stage ω degx pos n) (φ.repr 1 b) else 0 := by
  rw [jStage_eq_sum degΓ ω degx pos φ deg hΓ n hP corr hcp hc2 φd N c t ht 𝔫 L h𝔫L ht𝔫 Dn hDn B hcB,
    map_add, map_add, map_sum, loopCoord_dilaton, Finset.sum_eq_zero, add_zero, add_comm]
  · simp only [Nat.cast_eq_one]
  · rintro ⟨m, d, k', i, k₀⟩ _
    rw [loopCoord_jTerm degΓ ω degx pos φ deg hΓ n hP corr hcp φd N c t ht m d k' i k₀ _ b,
      ite_eq_right (by omega)]

include hΓ hP hcp ht hcB in
/-- The sum over the last `ψ`-power of the `jTerm` modes at mode `-q-1`. -/
theorem loopCoord_jTerm_sum (q : ℕ) (b : I) (m : ℕ) (hmL : m ≤ L)
    (d : Γ) (hd : d ∈ Dn) (k : Fin m → Fin B) (i : I) :
    ∑ k₀ ∈ Finset.range B,
      loopCoord ω degx pos φ n (-(q : ℤ) - 1) b
        (jTerm degΓ ω degx pos corr φ deg φd N c n t ⟨m, d, fun j => k j, i, k₀⟩) =
      ((m.factorial : ℂ)⁻¹) • ∑ u : Fin m → I, wordProd (fun j => (deg (u j) : ℤ))
          (fun j => ((-1 : ℤ) ^ (k j : ℕ)) • loopCoord ω degx pos φ n ((k j : ℕ) : ℤ) (u j) t) *
        (Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) *
          Polynomial.aeval (stageLambda ω degx pos n 1) ((-1) ^ deg i *
            ((∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (φ.repr (c j * φd i) b)) *
              corr (m + 1) d (fun j => φ ((Fin.snoc (α := fun _ => I) u i : Fin (m + 1) → I) j))
                (Fin.snoc (α := fun _ => ℕ) (fun j => (k j : ℕ)) q)))) := by
  simp only [loopCoord_jTerm degΓ ω degx pos φ deg hΓ n hP corr hcp φd N c t ht]
  by_cases hq : q < B
  · rw [Finset.sum_eq_single q (fun k₀ _ hk => ite_eq_right (by omega))
      (fun h => absurd (Finset.mem_range.mpr hq) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun k₀ hk => ite_eq_right (by
      have := Finset.mem_range.mp hk
      omega)]
    rw [Finset.sum_eq_zero, smul_zero]
    intro u _
    rw [hcB m hmL d hd _ _ (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last]
      omega), mul_zero, mul_zero, map_zero, mul_zero, mul_zero]

include hΓ hP hcp hc2 ht h𝔫L ht𝔫 hDn hcB in
/-- The negative modes of the J-function are the series of the correlators at the nonnegative modes
of the input. -/
theorem loopCoord_jStage_neg (q : ℕ) (b : I)
    (ht0 : loopCoord ω degx pos φ n (-(q : ℤ) - 1) b t = 0) :
    loopCoord ω degx pos φ n (-(q : ℤ) - 1) b (jStage degΓ ω degx pos corr φ deg φd N c n t) =
      wordSeries (fun l : Fin B × I => (deg l.2 : ℤ)) L
        (fun m w => ∑ d ∈ Dn,
          Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) *
            Polynomial.aeval (stageLambda ω degx pos n 1) (∑ e, (-1) ^ deg e *
              ((∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (φ.repr (c j * φd e) b)) *
                corr (m + 1) d (fun j => φ ((Fin.snoc (α := fun _ => I) (fun j => (w j).2) e :
                  Fin (m + 1) → I) j))
                  (Fin.snoc (α := fun _ => ℕ) (fun j => ((w j).1 : ℕ)) q))))
        (fun l => ((-1 : ℤ) ^ (l.1 : ℕ)) • loopCoord ω degx pos φ n ((l.1 : ℕ) : ℤ) l.2 t) := by
  have hsum := jStage_eq_sum degΓ ω degx pos φ deg hΓ n hP corr hcp hc2 φd N c t ht 𝔫 L h𝔫L ht𝔫
    Dn hDn B hcB
  rw [hsum, map_add, map_add, map_sum, loopCoord_dilaton, ite_eq_right (by omega), ht0, add_zero,
    zero_add, sum_jSupport, wordSeries_def]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmL : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [wordSum_def, sum_word_prod]
  -- the last power of `ψ` is `q`
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ => loopCoord_jTerm_sum (degΓ := degΓ) (ω := ω) (degx := degx)
      (pos := pos) (φ := φ) (deg := deg) (hΓ := hΓ) (n := n) (hP := hP) (corr := corr)
      (hcp := hcp) (φd := φd) (N := N) (c := c) (t := t) (ht := ht) (L := L) (Dn := Dn) (B := B)
      (hcB := hcB) q b m hmL d hd k i]
  simp only [map_sum (Polynomial.aeval (stageLambda (Γ := Γ) ω degx pos n 1)) _
    (Finset.univ : Finset I)]
  apply sum_word_exchange

end HodgeAtoms.QRR
