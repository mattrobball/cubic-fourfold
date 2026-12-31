module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_correlator_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.filtration_power
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open scoped BigOperators TensorProduct

namespace HodgeAtoms

open QRR

open scoped Classical in
/-- At a fixed stage `n`, evaluating `equivariantBigJStageCoefficient` on the linear bulk input
`t = ∑_{a : pos a ≤ n} (x_a λ^{a.2}) ⊗ e_{a.1}` yields the sum over stable `(d, m)` of
`eulerStageMonomial n d m` times `(-1)^(deg i)` times the descendant bulk coefficient of `cor`. -/
@[blueprint "HodgeAtoms.equivariantBigJStageCoefficient_eq_descendantBulk"]
theorem equivariantBigJStageCoefficient_eq_descendantBulk
    {Γ : Type} [AddCommMonoid Γ]
    (degΓ : Γ →+ ℤ) (hdegΓ : ∀ d, Even (degΓ d))
    (ω : Γ → ℝ) (hω : ∀ n : ℕ, {d : Γ | ω d < (n : ℝ)}.Finite)
    {N : ℕ} (deg : Fin N → ℕ) (pos : Fin N ×ₗ ℕ → ℕ)
    (hpos : ∀ n : ℕ, {a : Fin N ×ₗ ℕ | pos a ≤ n}.Finite)
    {M : Type} [AddCommGroup M] [Module (Polynomial ℂ) M]
    (b : Module.Basis (Fin N) (Polynomial ℂ) M)
    (cor : Γ → ℕ → List M → Module.Dual (Polynomial ℂ) M)
    (corr : ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin m → ℕ) → Polynomial ℂ)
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
    (n : ℕ) (k₀ : ℕ) (i : Fin N) :
    let degx : Fin N ×ₗ ℕ → ℤ := fun a => 2 - (deg (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
    let odd : Fin N ×ₗ ℕ → Bool := fun a => decide (deg (ofLex a).1 % 2 = 1)
    let bulk : Fin N ×ₗ ℕ → M := fun a =>
      ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
    let t : EulerLoopStage ω degx pos (Fin N →₀ ℂ) n :=
      ∑ a ∈ (hpos n).toFinset,
        (HahnSeries.single (0 : ℤ)
          (eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))) :
              LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] Finsupp.single (ofLex a).1 1
    equivariantBigJStageCoefficient degΓ ω degx pos deg corr n t k₀ i =
      ∑ᶠ p : Γ × ((Fin N ×ₗ ℕ) →₀ ℕ),
        if ¬ (p.1 = 0 ∧ p.2.degree ≤ 1) then
          eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (Polynomial.toLaurent
              (((-1 : Polynomial ℂ) ^ (deg i)) *
                descendantBulkCoefficient odd p.2
                  (fun word => cor p.1 k₀ (word.map bulk)) (b i)))
        else 0 := by
  classical
  dsimp only
  let J := Fin N ×ₗ ℕ
  let degx : J → ℤ := fun a => 2 - (deg (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
  let odd : J → Bool := fun a => decide (deg (ofLex a).1 % 2 = 1)
  let bulk : J → M := fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
  let t : EulerLoopStage ω degx pos (Fin N →₀ ℂ) n :=
    ∑ a ∈ (hpos n).toFinset,
      (HahnSeries.single (0 : ℤ)
        (eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))) :
            LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] Finsupp.single (ofLex a).1 1
  have hodd_iff : ∀ a : J, odd a = true ↔ Odd (degx a) := by
    intro a
    simp only [odd, degx, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨-((deg (ofLex a).1 / 2 : ℕ) : ℤ) - ((ofLex a).2 : ℤ), ?_⟩
      omega
    · rintro ⟨k, hk⟩
      omega
  have hcoeff_t : ∀ r : ℤ, eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n r t =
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
  have hSfin : Finite Spos := (hpos n).to_subtype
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
  have hrhs_finsum :
      (∑ᶠ p : Γ × (J →₀ ℕ),
        if ¬ (p.1 = 0 ∧ p.2.degree ≤ 1) then
          eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (Polynomial.toLaurent
              (((-1 : Polynomial ℂ) ^ (deg i)) *
                descendantBulkCoefficient odd p.2
                  (fun word => cor p.1 k₀ (word.map bulk)) (b i)))
        else 0) =
      ∑ p ∈ P,
        if ¬ (p.1 = 0 ∧ p.2.degree ≤ 1) then
          eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (Polynomial.toLaurent
              (((-1 : Polynomial ℂ) ^ (deg i)) *
                descendantBulkCoefficient odd p.2
                  (fun word => cor p.1 k₀ (word.map bulk)) (b i)))
        else 0 := by
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    by_contra hnot
    apply hp
    dsimp only
    split_ifs
    · rfl
    · rw [hPzero p hnot, zero_mul]
  rw [hrhs_finsum, equivariantBigJStageCoefficient_def]
  -- Word expansion of eulerStageCorrelator from stage_correlator_word.lean
  have hcor_zero : ∀ (r : ℕ) (d : Γ),
      eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
        Finsupp.basisSingleOne deg n d
        (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
          (fun _ : Fin r => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n 0 t)
          (1 ⊗ₜ[ℂ] Finsupp.single i 1))
        (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) k₀) =
      ∑ w : Fin r → (hpos n).toFinset,
        let word : List J := List.ofFn (fun j => (w j).1)
        let m : J →₀ ℕ := Multiset.toFinsupp (word : Multiset J)
        ((-1 : ℂ) ^ (word.countP odd * (word.countP odd - 1) / 2 +
            monomialInversionCount odd word)) •
          (eulerStageMonomial ω degx pos n 0 m *
            laurentToEulerStage ω degx pos n (Polynomial.toLaurent
              (cor d k₀ (word.map bulk) (b i)))) := by
    intro r d
    rw [hcoeff_t 0, ite_eq_left rfl]
    exact eulerStageCorrelator_linear_input degΓ ω deg pos b cor corr hmatch n
      (hpos n).toFinset r d k₀ i
  -- Collapse finsum over a : Σ r, Γ × (Fin r → ℕ)
  let ASig : Finset (Σ r : ℕ, Γ × (Fin r → ℕ)) :=
    (Finset.range (n + 1) ×ˢ (hω (n + 1)).toFinset).image
      (fun p : ℕ × Γ => (⟨p.1, (p.2, fun _ => 0)⟩ : Σ r : ℕ, Γ × (Fin r → ℕ)))
  have hfinsum_A :
      (∑ᶠ a ∈ {a : Σ r : ℕ, Γ × (Fin r → ℕ) |
          ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)},
        (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
          Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
          eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
            Finsupp.basisSingleOne deg n a.2.1
            (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
              (fun j => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n (a.2.2 j : ℤ) t)
              (1 ⊗ₜ[ℂ] Finsupp.single i 1))
            (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀)) =
      ∑ r ∈ Finset.range (n + 1), ∑ d ∈ (hω (n + 1)).toFinset,
        if ¬ (r = 0 ∧ d = 0) ∧ ¬ (r = 1 ∧ d = 0) then
          ((r.factorial : ℂ)⁻¹ •
            Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)) *
            eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
              Finsupp.basisSingleOne deg n d
              (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                (fun _ : Fin r => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n 0 t)
                (1 ⊗ₜ[ℂ] Finsupp.single i 1))
              (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) k₀)
        else 0 := by
    rw [finsum_mem_def]
    rw [finsum_eq_sum_of_support_subset _ (s := ASig)]
    · rw [Finset.sum_image]
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq, Finset.sum_const_zero, pow_zero, mul_one]
        split_ifs <;> rfl
      · intro p₁ _ p₂ _ h
        have h1 : p₁.1 = p₂.1 := congrArg Sigma.fst h
        cases p₁ with | mk r₁ d₁ =>
        cases p₂ with | mk r₂ d₂ =>
        dsimp only at h1
        subst h1
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        exact Prod.ext rfl (congrArg Prod.fst h2)
    · intro a ha
      by_contra hnot
      apply ha
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs with hcond
      · by_cases hpsi : a.2.2 = fun _ => 0
        · by_cases hωa : ω a.2.1 < ((n + 1 : ℕ) : ℝ)
          · by_cases hra : a.1 < n + 1
            · exfalso
              apply hnot
              refine Finset.mem_image.mpr ⟨(a.1, a.2.1),
                Finset.mem_product.mpr ⟨Finset.mem_range.mpr hra,
                  (Set.Finite.mem_toFinset (hω (n + 1))).mpr hωa⟩, ?_⟩
              cases a with | mk r dp =>
              cases dp with | mk d ps =>
              dsimp only at hpsi ⊢
              rw [hpsi]
            · have hrge : n + 1 ≤ a.1 := not_lt.mp hra
              have hcor0 : eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
                  Finsupp.basisSingleOne deg n a.2.1
                  (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                    (fun j => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n (a.2.2 j : ℤ) t)
                    (1 ⊗ₜ[ℂ] Finsupp.single i 1))
                  (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀) = 0 := by
                rw [hpsi]
                have hzero_cast : (fun j : Fin a.1 =>
                    eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n ((0 : ℕ) : ℤ) t) =
                    fun _ : Fin a.1 => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n 0 t := rfl
                rw [hzero_cast, hcor_zero a.1 a.2.1]
                refine Finset.sum_eq_zero fun w _ => ?_
                dsimp only
                have hmdeg : (Multiset.toFinsupp
                    ((List.ofFn fun j : Fin a.1 => (w j).1 : List J) : Multiset J)).degree = a.1 := by
                  change (Multiset.toFinsupp
                    ((List.ofFn fun j : Fin a.1 => (w j).1 : List J) : Multiset J)).sum (fun _ => id) = a.1
                  rw [← Finsupp.card_toMultiset, Multiset.toFinsupp_toMultiset, Multiset.coe_card,
                    List.length_ofFn]
                have hm0 : eulerStageMonomial ω degx pos n 0
                    (Multiset.toFinsupp
                      ((List.ofFn fun j : Fin a.1 => (w j).1 : List J) : Multiset J)) = 0 := by
                  apply eulerStageMonomial_eq_zero_of_not
                  rintro ⟨-, hle, -⟩
                  omega
                rw [hm0, zero_mul, smul_zero]
              rw [hcor0, mul_zero]
          · have hmk0 : Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                (eulerPolyMonomial Γ degx 0 a.2.1) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr
                (eulerPolyMonomial_mem_novikovFiltration_of_le ω degx pos n (not_lt.mp hωa))
            rw [hmk0, smul_zero, zero_mul]
        · obtain ⟨j, hj⟩ : ∃ j : Fin a.1, a.2.2 j ≠ 0 := by
            by_contra hall; push Not at hall; exact hpsi (funext hall)
          have hcor0 : eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
              Finsupp.basisSingleOne deg n a.2.1
              (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                (fun l => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n (a.2.2 l : ℤ) t)
                (1 ⊗ₜ[ℂ] Finsupp.single i 1))
              (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀) = 0 := by
            rw [eulerStageCorrelator_def]
            refine Finset.sum_eq_zero fun idx _ => ?_
            have hprod0 : (List.ofFn fun l : Fin (a.1 + 1) =>
                eulerStageTwist ω degx pos degΓ
                  (∑ l' : Fin (a.1 + 1), if l' < l then (deg (idx l') : ℤ) else 0) n
                  ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr
                    (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                      (fun l'' => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n (a.2.2 l'' : ℤ) t)
                      (1 ⊗ₜ[ℂ] Finsupp.single i 1) l) (idx l))).prod = 0 := by
              apply List.prod_eq_zero
              rw [List.mem_ofFn]
              refine ⟨j.castSucc, ?_⟩
              have hrepr0 : ((Finsupp.basisSingleOne (R := ℂ) (ι := Fin N)).baseChange
                  (EulerStage ω degx pos n)).repr 0 = 0 :=
                map_zero ((Finsupp.basisSingleOne (R := ℂ) (ι := Fin N)).baseChange
                  (EulerStage ω degx pos n)).repr.toAddMonoidHom
              rw [Fin.snoc_castSucc, hcoeff_t, ite_eq_right (Int.natCast_ne_zero.mpr hj),
                hrepr0, Finsupp.zero_apply, map_zero]
            rw [hprod0, zero_mul]
          rw [hcor0, mul_zero]
      · rfl
  rw [hfinsum_A]
  have hmul_mon : ∀ (d : Γ) (m : J →₀ ℕ),
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d) *
        eulerStageMonomial ω degx pos n 0 m =
      eulerStageMonomial ω degx pos n d m := by
    intro d m
    rw [eulerStageMonomial_def, eulerStageMonomial_def, eulerPolyMonomial_zero, one_mul,
      ← map_mul (Ideal.Quotient.mk (novikovFiltration ω degx pos n))]
  have htwist_mon : ∀ (d : Γ) (m : J →₀ ℕ),
      eulerStageTwist ω degx pos degΓ (deg i : ℤ) n (eulerStageMonomial ω degx pos n d m) =
        ((-1 : ℂ) ^ ((deg i : ℤ) * (m.toMultiset.countP (fun a => odd a = true) : ℤ))) •
          eulerStageMonomial ω degx pos n d m := by
    intro d m
    have hlist_tw : ∀ l : List J,
        eulerKoszulTwist degx degΓ (deg i : ℤ) ((l.map (eulerPolyVar Γ degx)).prod) =
          ((-1 : ℂ) ^ ((deg i : ℤ) * (l.countP odd : ℤ))) •
            (l.map (eulerPolyVar Γ degx)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons, map_mul, eulerKoszulTwist_eulerPolyVar, ih,
          List.countP_cons]
        by_cases ha : Odd (degx a)
        · have ha' : odd a = true := (hodd_iff a).mpr ha
          rw [ite_eq_left ha, ha']
          simp only [ite_true]
          rw [smul_mul_smul_comm]
          congr 1
          rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
          congr 1
          push_cast
          ring
        · have ha' : odd a = false := Bool.eq_false_iff.mpr (fun h => ha ((hodd_iff a).mp h))
          rw [ite_eq_right ha, ha']
          simp only [Bool.false_eq_true, ite_false, add_zero, mul_smul_comm]
    rw [eulerStageMonomial_def, eulerStageTwist_mk, map_mul,
      eulerKoszulTwist_eulerPolyMonomial, hlist_tw, smul_mul_smul_comm]
    have heven_d : ((-1 : ℂ) ^ ((deg i : ℤ) * degΓ d)) = 1 :=
      Even.neg_one_zpow ((hdegΓ d).mul_left (deg i : ℤ))
    rw [heven_d, one_mul]
    have hcount_eq : (m.toMultiset.sort (· ≤ ·)).countP odd =
        m.toMultiset.countP (fun a => odd a = true) := by
      have h1 : m.toMultiset.countP (fun a => odd a = true) =
          ((m.toMultiset.sort (· ≤ ·) : List J) : Multiset J).countP (fun a => odd a = true) := by
        rw [Multiset.sort_eq]
      rw [h1, Multiset.coe_countP]
      exact congrArg (fun p => List.countP p _) (funext fun a => by cases odd a <;> rfl)
    rw [hcount_eq]
    change Ideal.Quotient.mkₐ ℂ (novikovFiltration ω degx pos n) (_ • _) = _
    rw [map_smul]
    rfl
  have hgroup_rd : ∀ (r : ℕ), r ≤ n → ∀ (d : Γ),
      ((r.factorial : ℂ)⁻¹ •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)) *
        eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
          Finsupp.basisSingleOne deg n d
          (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
            (fun _ : Fin r => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n 0 t)
            (1 ⊗ₜ[ℂ] Finsupp.single i 1))
          (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) k₀) =
      ∑ m ∈ hMfin.toFinset.filter (fun m => m.degree = r),
        eulerStageMonomial ω degx pos n d m *
          laurentToEulerStage ω degx pos n (Polynomial.toLaurent
            (descendantBulkCoefficient odd m (fun word => cor d k₀ (word.map bulk)) (b i))) := by
    intro r hrn d
    rw [hcor_zero r d, smul_mul_assoc, Finset.mul_sum]
    have hfib_sum :
        (∑ w : Fin r → (hpos n).toFinset,
          Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d) *
            (((-1 : ℂ) ^ ((List.ofFn fun j => (w j).1).countP odd *
                  ((List.ofFn fun j => (w j).1).countP odd - 1) / 2 +
                monomialInversionCount odd (List.ofFn fun j => (w j).1))) •
              (eulerStageMonomial ω degx pos n 0
                  (Multiset.toFinsupp ((List.ofFn fun j => (w j).1 : List J) : Multiset J)) *
                laurentToEulerStage ω degx pos n (Polynomial.toLaurent
                  (cor d k₀ ((List.ofFn fun j => (w j).1).map bulk) (b i)))))) =
        ∑ m ∈ hMfin.toFinset.filter (fun m => m.degree = r),
          ∑ w ∈ Finset.univ.filter (fun w : Fin r → (hpos n).toFinset =>
              Multiset.toFinsupp ((List.ofFn fun j => (w j).1 : List J) : Multiset J) = m),
            ((-1 : ℂ) ^ ((List.ofFn fun j => (w j).1).countP odd *
                  ((List.ofFn fun j => (w j).1).countP odd - 1) / 2 +
                monomialInversionCount odd (List.ofFn fun j => (w j).1))) •
              (eulerStageMonomial ω degx pos n d m *
                laurentToEulerStage ω degx pos n (Polynomial.toLaurent
                  (cor d k₀ ((List.ofFn fun j => (w j).1).map bulk) (b i)))) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := hMfin.toFinset.filter (fun m => m.degree = r))
        (g := fun w : Fin r → (hpos n).toFinset =>
          Multiset.toFinsupp ((List.ofFn fun j => (w j).1 : List J) : Multiset J))]
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w hw => ?_
        have hwm : Multiset.toFinsupp ((List.ofFn fun j => (w j).1 : List J) : Multiset J) = m :=
          (Finset.mem_filter.mp hw).2
        rw [hwm, mul_smul_comm, ← mul_assoc, hmul_mon]
      · intro w _
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        have hdeg_w : (Multiset.toFinsupp
            ((List.ofFn fun j => (w j).1 : List J) : Multiset J)).degree = r := by
          change (Multiset.toFinsupp
            ((List.ofFn fun j => (w j).1 : List J) : Multiset J)).sum (fun _ => id) = r
          rw [← Finsupp.card_toMultiset, Multiset.toFinsupp_toMultiset, Multiset.coe_card,
            List.length_ofFn]
        refine ⟨⟨hdeg_w.le.trans hrn, ?_⟩, hdeg_w⟩
        intro j hj
        have hmem : j ∈ List.ofFn (fun l : Fin r => (w l).1) := by
          rw [Multiset.toFinsupp_apply] at hj
          exact Multiset.mem_coe.mp (Multiset.count_ne_zero.mp hj)
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hmem
        exact (Set.Finite.mem_toFinset (hpos n)).mp (w l).2
    rw [hfib_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_mem := Finset.mem_filter.mp hm
    have hm_set : m.degree ≤ n ∧ ∀ j, m j ≠ 0 → pos j ≤ n :=
      (Set.Finite.mem_toFinset hMfin).mp hm_mem.1
    have hm_deg : m.degree = r := hm_mem.2
    by_cases hrep : ∃ j ∈ m.support, odd j = true ∧ 1 < m j
    · obtain ⟨j, hj, hjodd, hjlt⟩ := hrep
      have hm0 : eulerStageMonomial ω degx pos n d m = 0 := by
        apply eulerStageMonomial_eq_zero_of_not
        rintro ⟨-, -, hgood⟩
        exact (hgood j (Finsupp.mem_support_iff.mp hj)).2 ⟨(hodd_iff j).mp hjodd, hjlt⟩
      simp [hm0]
    · have hbij :
          (∑ w ∈ Finset.univ.filter (fun w : Fin r → (hpos n).toFinset =>
              Multiset.toFinsupp ((List.ofFn fun j => (w j).1 : List J) : Multiset J) = m),
            ((-1 : ℂ) ^ ((List.ofFn fun j => (w j).1).countP odd *
                  ((List.ofFn fun j => (w j).1).countP odd - 1) / 2 +
                monomialInversionCount odd (List.ofFn fun j => (w j).1))) •
              (eulerStageMonomial ω degx pos n d m *
                laurentToEulerStage ω degx pos n (Polynomial.toLaurent
                  (cor d k₀ ((List.ofFn fun j => (w j).1).map bulk) (b i))))) =
          ∑ word ∈ m.toMultiset.toList.permutations.toFinset,
            ((-1 : ℂ) ^ (m.toMultiset.toList.countP odd *
                  (m.toMultiset.toList.countP odd - 1) / 2 +
                monomialInversionCount odd word)) •
              (eulerStageMonomial ω degx pos n d m *
                laurentToEulerStage ω degx pos n (Polynomial.toLaurent
                  (cor d k₀ (word.map bulk) (b i)))) := by
        refine Finset.sum_bij (fun (w : Fin r → (hpos n).toFinset) _ =>
            List.ofFn (fun j => (w j).1)) ?_ ?_ ?_ ?_
        · intro w hw
          rw [List.mem_toFinset, List.mem_permutations]
          apply Multiset.coe_eq_coe.mp
          rw [Multiset.coe_toList]
          have hwm := (Finset.mem_filter.mp hw).2
          rw [← hwm, Multiset.toFinsupp_toMultiset]
        · intro w₁ _ w₂ _ h
          funext j
          apply Subtype.ext
          have hj := congrArg (fun l : List J => l[j.val]?) h
          simp only [List.getElem?_ofFn, dite_eq_left j.isLt] at hj
          exact Option.some.inj hj
        · intro word hw
          rw [List.mem_toFinset, List.mem_permutations] at hw
          have hwlen : word.length = r := by
            rw [hw.length_eq, Multiset.length_toList, Finsupp.card_toMultiset]
            exact hm_deg
          have hwpos : ∀ j : Fin r, word.get ⟨j.val, by omega⟩ ∈ (hpos n).toFinset := by
            intro j
            rw [Set.Finite.mem_toFinset]
            apply hm_set.2
            have hmem : word.get ⟨j.val, by omega⟩ ∈ m.toMultiset.toList :=
              hw.subset (List.get_mem _ _)
            have hmem' : word.get ⟨j.val, by omega⟩ ∈ m.toMultiset := by
              rw [← Multiset.coe_toList m.toMultiset]
              exact Multiset.mem_coe.mpr hmem
            exact Finsupp.mem_support_iff.mp ((Finsupp.mem_toMultiset m _).mp hmem')
          let w : Fin r → (hpos n).toFinset := fun j =>
            ⟨word.get ⟨j.val, by omega⟩, hwpos j⟩
          have hofFn : List.ofFn (fun j : Fin r => (w j).1) = word := by
            apply List.ext_getElem
            · rw [List.length_ofFn, hwlen]
            · intro q hq₁ hq₂
              simp [w, List.getElem_ofFn, List.get_eq_getElem]
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hofFn⟩
          rw [hofFn]
          have hcoe : (word : Multiset J) = m.toMultiset := by
            rw [← Multiset.coe_toList m.toMultiset]
            exact Multiset.coe_eq_coe.mpr hw
          rw [hcoe, Finsupp.toMultiset_toFinsupp]
        · intro w hw
          have hperm : List.Perm (List.ofFn fun j : Fin r => (w j).1) m.toMultiset.toList := by
            apply Multiset.coe_eq_coe.mp
            rw [Multiset.coe_toList, ← (Finset.mem_filter.mp hw).2, Multiset.toFinsupp_toMultiset]
          rw [hperm.countP_eq]
      rw [hbij]
      have hlen_m : m.toMultiset.toList.length = r := by
        rw [Multiset.length_toList, Finsupp.card_toMultiset]
        exact hm_deg
      rw [descendantBulkCoefficient_eq_sum_words odd m
        (fun word => cor d k₀ (word.map bulk)) hrep, hlen_m]
      have hqsmul_poly : ∀ (q : ℚ) (p : Polynomial ℂ),
          Polynomial.toLaurent (q • p) = (q : ℂ) • Polynomial.toLaurent p := by
        intro q p
        rw [← Rat.cast_smul_eq_qsmul ℂ q p, Polynomial.smul_eq_C_mul, Polynomial.toLaurent_C_mul_eq,
          LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def]
      have h1 : ∀ (q : ℚ) (φ : Module.Dual (Polynomial ℂ) M),
          (q • φ) (b i) = q • (φ (b i)) := fun _ _ => rfl
      have hdbc_apply :
          (((r.factorial : ℚ)⁻¹ •
            (∑ word ∈ m.toMultiset.toList.permutations.toFinset,
              (-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
                    (m.toMultiset.toList.countP odd - 1) / 2 +
                  monomialInversionCount odd word) •
                cor d k₀ (word.map bulk) : Module.Dual (Polynomial ℂ) M)) (b i)) =
          (r.factorial : ℚ)⁻¹ •
            ∑ word ∈ m.toMultiset.toList.permutations.toFinset,
              (-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
                    (m.toMultiset.toList.countP odd - 1) / 2 +
                  monomialInversionCount odd word) •
                cor d k₀ (word.map bulk) (b i) := by
        rw [h1, LinearMap.sum_apply]
        congr 1
      rw [hdbc_apply, hqsmul_poly, map_smul, map_sum, map_sum,
        mul_smul_comm, Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun word _ => ?_
        rw [hqsmul_poly, map_smul, mul_smul_comm]
        congr 1
        simp
  have hinner_eq :
      (∑ r ∈ Finset.range (n + 1), ∑ d ∈ (hω (n + 1)).toFinset,
        if ¬ (r = 0 ∧ d = 0) ∧ ¬ (r = 1 ∧ d = 0) then
          ((r.factorial : ℂ)⁻¹ •
            Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)) *
            eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
              Finsupp.basisSingleOne deg n d
              (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                (fun _ : Fin r => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n 0 t)
                (1 ⊗ₜ[ℂ] Finsupp.single i 1))
              (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) k₀)
        else 0) =
      ∑ p ∈ P,
        if ¬ (p.1 = 0 ∧ p.2.degree ≤ 1) then
          eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (Polynomial.toLaurent
              (descendantBulkCoefficient odd p.2 (fun word => cor p.1 k₀ (word.map bulk)) (b i)))
        else 0 := by
    dsimp only [P]
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hr_sum :
        (∑ r ∈ Finset.range (n + 1),
          if ¬ (r = 0 ∧ d = 0) ∧ ¬ (r = 1 ∧ d = 0) then
            ((r.factorial : ℂ)⁻¹ •
              Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)) *
              eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
                Finsupp.basisSingleOne deg n d
                (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                  (fun _ : Fin r => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n 0 t)
                  (1 ⊗ₜ[ℂ] Finsupp.single i 1))
                (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) k₀)
          else 0) =
        ∑ r ∈ Finset.range (n + 1),
          ∑ m ∈ hMfin.toFinset.filter (fun m => m.degree = r),
            if ¬ (d = 0 ∧ m.degree ≤ 1) then
              eulerStageMonomial ω degx pos n d m *
                laurentToEulerStage ω degx pos n (Polynomial.toLaurent
                  (descendantBulkCoefficient odd m (fun word => cor d k₀ (word.map bulk)) (b i)))
            else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hcond : ¬ (r = 0 ∧ d = 0) ∧ ¬ (r = 1 ∧ d = 0)
      · rw [ite_eq_left hcond, hgroup_rd r hrn d]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmd : m.degree = r := (Finset.mem_filter.mp hm).2
        rw [ite_eq_left (by
          rintro ⟨rfl, hle⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hmd ▸ hle) with rfl | rfl
          · exact hcond.1 ⟨rfl, rfl⟩
          · exact hcond.2 ⟨rfl, rfl⟩)]
      · rw [ite_eq_right hcond]
        symm
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmd : m.degree = r := (Finset.mem_filter.mp hm).2
        rw [ite_eq_right (by
          intro h
          apply hcond
          exact ⟨fun ⟨hr0, hd0⟩ => h ⟨hd0, by omega⟩, fun ⟨hr1, hd0⟩ => h ⟨hd0, by omega⟩⟩)]
    rw [hr_sum]
    exact Finset.sum_fiberwise_of_maps_to
      (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Set.Finite.mem_toFinset hMfin).mp hm).1)) _
  rw [hinner_eq, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h01 : ¬ (p.1 = 0 ∧ p.2.degree ≤ 1)
  · rw [ite_eq_left h01, ite_eq_left h01, map_mul, htwist_mon,
      eulerStageTwist_laurentToEulerStage]
    by_cases hval0 : descendantBulkCoefficient odd p.2
        (fun word => cor p.1 k₀ (word.map bulk)) (b i) = 0
    · rw [hval0, map_zero, map_zero, mul_zero, mul_zero, map_zero, map_zero, mul_zero]
    · have hex_word : ∃ word : List J, List.Perm word p.2.toMultiset.toList ∧
          cor p.1 k₀ (word.map bulk) (b i) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hval0
        by_cases hrep : ∃ j ∈ p.2.support, odd j = true ∧ 1 < p.2 j
        · rw [descendantBulkCoefficient_of_repeated _ _ _ hrep]; rfl
        · rw [descendantBulkCoefficient_eq_sum_words _ _ _ hrep]
          have h1 : ∀ (q : ℚ) (φ : Module.Dual (Polynomial ℂ) M),
              (q • φ) (b i) = q • (φ (b i)) := fun _ _ => rfl
          rw [h1, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
          intro w hw
          rw [List.mem_toFinset, List.mem_permutations] at hw
          rw [h1, hall w hw, smul_zero]
      obtain ⟨word, hperm, hne_w⟩ := hex_word
      have hcorr_ne : corr (word.length + 1) p.1
          (Fin.snoc (fun j : Fin word.length => (ofLex (word.get j)).1) i)
          (Fin.snoc (fun _ : Fin word.length => 0) k₀) ≠ 0 := by
        intro hc0
        apply hne_w
        rw [hmatch p.1 k₀ word i, hc0, mul_zero]
      have hev_sum := hparity word.length p.1
        (fun j : Fin word.length => (ofLex (word.get j)).1) i k₀ hcorr_ne
      have hpar_word : Even ((∑ j : Fin word.length, (deg (ofLex (word.get j)).1 : ℤ)) -
          (word.countP odd : ℤ)) := by
        have haux : ∀ l : List J,
            Even ((∑ j : Fin l.length, (deg (ofLex (l.get j)).1 : ℤ)) - (l.countP odd : ℤ)) := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            change Even ((∑ j : Fin (l.length + 1),
                (deg (ofLex ((a :: l).get j)).1 : ℤ)) - ((a :: l).countP odd : ℤ))
            rw [Fin.sum_univ_succ, List.countP_cons]
            change Even (((deg (ofLex a).1 : ℤ) +
                ∑ j : Fin l.length, (deg (ofLex (l.get j)).1 : ℤ)) -
                ((l.countP odd + if odd a = true then 1 else 0 : ℕ) : ℤ))
            have ha_par : Even ((deg (ofLex a).1 : ℤ) -
                (if odd a = true then (1 : ℤ) else 0)) := by
              dsimp only [odd]
              by_cases h : deg (ofLex a).1 % 2 = 1
              · simp only [h, decide_true, ite_true]
                exact ⟨(deg (ofLex a).1 / 2 : ℕ), by omega⟩
              · simp only [h, decide_false, Bool.false_eq_true, ite_false, sub_zero]
                exact ⟨(deg (ofLex a).1 / 2 : ℕ), by omega⟩
            have hcomb := ha_par.add ih
            convert hcomb using 1
            push_cast
            split_ifs <;> ring
        exact haux word
      have hcount_eq : word.countP odd = p.2.toMultiset.countP (fun a => odd a = true) := by
        rw [hperm.countP_eq]
        conv_rhs => rw [← Multiset.coe_toList p.2.toMultiset]
        rw [Multiset.coe_countP]
        exact congrArg (fun p => List.countP p _) (funext fun a => by cases odd a <;> rfl)
      rw [hcount_eq] at hpar_word
      set c := p.2.toMultiset.countP (fun a => odd a = true)
      have hpar_ci : Even ((c : ℤ) + (deg i : ℤ)) := by
        have h := hev_sum.sub hpar_word
        convert h using 1
        ring
      have hsign_eq : ((-1 : ℂ) ^ ((deg i : ℤ) * (c : ℤ))) = (-1 : ℂ) ^ (deg i) := by
        have hdiff : Even ((deg i : ℤ) * (c : ℤ) - (deg i : ℤ)) := by
          obtain ⟨k1, hk1⟩ := hpar_ci
          rcases Int.even_or_odd (deg i : ℤ) with ⟨k2, hk2⟩ | ⟨k2, hk2⟩
          · exact ⟨k2 * (c : ℤ) - k2, by rw [hk2]; ring⟩
          · have hc_eq : (c : ℤ) = k1 + k1 - (2 * k2 + 1) := by omega
            refine ⟨(deg i : ℤ) * (k1 - k2 - 1), ?_⟩
            rw [hc_eq]
            ring
        have h1 : ((-1 : ℂ) ^ ((deg i : ℤ) * (c : ℤ) - (deg i : ℤ))) = 1 :=
          Even.neg_one_zpow hdiff
        calc ((-1 : ℂ) ^ ((deg i : ℤ) * (c : ℤ)))
            = ((-1 : ℂ) ^ ((deg i : ℤ) * (c : ℤ) - (deg i : ℤ) + (deg i : ℤ))) := by
              congr 1; ring
          _ = ((-1 : ℂ) ^ ((deg i : ℤ) * (c : ℤ) - (deg i : ℤ))) *
                ((-1 : ℂ) ^ (deg i : ℤ)) := zpow_add₀ (neg_ne_zero.mpr one_ne_zero) _ _
          _ = (-1 : ℂ) ^ (deg i) := by rw [h1, one_mul, zpow_natCast]
      rw [hsign_eq, smul_mul_assoc, ← mul_smul_comm]
      congr 1
      rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one]
      have hneg1 : ((-1 : EulerStage ω degx pos n) ^ (deg i)) =
          ((-1 : ℂ) ^ (deg i)) • (1 : EulerStage ω degx pos n) := by
        rw [Algebra.smul_def, mul_one, map_pow, map_neg, map_one]
      rw [hneg1, smul_mul_assoc, one_mul]
  · rw [ite_eq_right h01, ite_eq_right h01, map_zero]

end HodgeAtoms
