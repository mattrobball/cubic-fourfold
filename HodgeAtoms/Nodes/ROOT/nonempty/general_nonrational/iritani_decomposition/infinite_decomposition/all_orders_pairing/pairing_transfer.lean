module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
import TauCeti.Algebra.BigOperators.Finprod

/-!
The coefficients of a graded pairing over the cone-bulk completion are the coefficients of the
pairing of the associated coefficient families.
-/

public noncomputable section

open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})

/-- A finite sum of finitely supported finsums over the integers, written as one finsum over the
product with the finite index set. -/
theorem finsum_product_subtype {U A : Type} (s : Finset U) (F : U → ℤ → A)
    [AddCommMonoid A] (hF : ∀ u ∈ s, (Function.support (F u)).Finite) :
    (∑ᶠ x : ↥s × ℤ, F x.1 x.2) = ∑ u ∈ s, ∑ᶠ a, F u a := by
  classical
  have hfin : (Function.support fun x : ↥s × ℤ => F x.1 x.2).Finite := by
    refine (Set.finite_iUnion fun u : ↥s => ((hF u u.2).image fun a => (u, a))).subset ?_
    rintro ⟨u, a⟩ hx
    exact Set.mem_iUnion.mpr ⟨u, a, hx, rfl⟩
  rw [finsum_curry _ hfin, finsum_eq_sum_of_fintype]
  exact Finset.sum_coe_sort s fun u => ∑ᶠ a, F u a

open scoped Classical in
/-- The coefficient, at a curve class, a bulk monomial and exponents of `z` and of the Laurent
variable, of a graded pairing of two sections over the cone-bulk completion is, up to the sign of
the bulk monomial, the finsum over all decompositions of the pairings of the coefficient families
of the two sections, with a sign `ks` that satisfies the compatibility `hks`. -/
theorem coneBulk_pairing_coefficient
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    {V K L N : Type} [AddCommGroup V] [Module ℂ V] [Fintype K] [Add L] [Add N]
    (P : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (b : K → V) (deg : K → ℕ)
    (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (exp : Idx[d] → N) (hexp : Function.Injective exp)
    (hsplit : ∀ ν ν₁ ν₂ : Idx[d], exp ν₁ + exp ν₂ = exp ν ↔
      ν₁.1 + ν₂.1 = ν.1 ∧ ν₁.2 ⊆ ν.2 ∧ ν₂.2 = ν.2 \ ν₁.2)
    (sgn : Idx[d] → ℤ) (ks : L × ℤ → N → N → ℂ)
    (f g : K → coneBulkCompletedAlgebra data)
    (zNeg parity : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data)
    (hz : ∀ β ν z k x, coeffS z k (coneBulkCoefficient data β ν (zNeg x)) =
      (-1 : ℂ) ^ z * coeffS z k (coneBulkCoefficient data β ν x))
    (hp : ∀ (β : M) (ν : Idx[d]) z k x, coeffS z k (coneBulkCoefficient data β ν (parity x)) =
      (-1 : ℂ) ^ ν.2.card * coeffS z k (coneBulkCoefficient data β ν x))
    (F G : ℕ → L × ℤ → N → V)
    (hF : ∀ z β k ν, F z (val β, k) (exp ν) =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • b i)
    (hG : ∀ z β k ν, G z (val β, k) (exp ν) =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (g i)) • b i)
    (hF0 : ∀ z l m, F z l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range exp)
    (hG0 : ∀ z l m, G z l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range exp)
    (hks : ∀ i β (ν ν₁ ν₂ : Idx[d]) a z, exp ν₁ + exp ν₂ = exp ν →
      coeffS z a (coneBulkCoefficient data β ν₁ (f i)) ≠ 0 →
      ks (val β, a) (exp ν₁) (exp ν₂) * ((sgn ν₁ : ℂ) * (sgn ν₂ : ℂ)) =
        (sgn ν : ℂ) * (oddMonomialSign d ν₁.2 ν₂.2 : ℂ) * (-1 : ℂ) ^ (deg i * ν₂.2.card))
    (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ) :
    (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν
        (∑ i, ∑ j, P (b i) (b j) •
          (zNeg (f i) * (if Even (deg i) then g j else parity (g j))))) =
      ∑ᶠ x : (L × ℤ) × (L × ℤ) × N × N,
        if x.1.1 + x.2.1.1 = val β ∧ x.1.2 + x.2.1.2 = k ∧ x.2.2.1 + x.2.2.2 = exp ν then
          ks x.1 x.2.2.1 x.2.2.2 * ∑ q ∈ Finset.antidiagonal z,
            (-1 : ℂ) ^ q.1 * P (F q.1 x.1 x.2.2.1) (G q.2 x.2.1 x.2.2.2)
        else 0 := by
  set c := fun (β : M) (ν : Idx[d]) => coneBulkCoefficient data β ν with hc
  let g' (i j : K) := if Even (deg i) then g j else parity (g j)
  let U := Finset.antidiagonal β ×ˢ (Finset.antidiagonal ν.1 ×ˢ ν.2.powerset)
  let Φ (u : (M × M) × (({a // Even (d a)} →₀ ℕ) × ({a // Even (d a)} →₀ ℕ)) ×
      Finset {a // Odd (d a)}) (a : ℤ) : (L × ℤ) × (L × ℤ) × N × N :=
    ((val u.1.1, a), (val u.1.2, k - a), exp (u.2.1.1, u.2.2), exp (u.2.1.2, ν.2 \ u.2.2))
  let T (x : (L × ℤ) × (L × ℤ) × N × N) : ℂ :=
    if x.1.1 + x.2.1.1 = val β ∧ x.1.2 + x.2.1.2 = k ∧ x.2.2.1 + x.2.2.2 = exp ν then
      ks x.1 x.2.2.1 x.2.2.2 * ∑ q ∈ Finset.antidiagonal z,
        (-1 : ℂ) ^ q.1 * P (F q.1 x.1 x.2.2.1) (G q.2 x.2.1 x.2.2.2)
    else 0
  let R (i j : K) (u : (M × M) × (({a // Even (d a)} →₀ ℕ) × ({a // Even (d a)} →₀ ℕ)) ×
      Finset {a // Odd (d a)}) (a : ℤ) : ℂ := ∑ q ∈ Finset.antidiagonal z,
    coeffS q.1 a (c u.1.1 (u.2.1.1, u.2.2) (zNeg (f i))) *
      coeffS q.2 (k - a) (c u.1.2 (u.2.1.2, ν.2 \ u.2.2) (g' i j))
  have hRfin : ∀ i j u, (Function.support (R i j u)).Finite := fun i j u => (hS _ _ z k).1
  have hmem : ∀ u ∈ U, u.1.1 + u.1.2 = β ∧ u.2.1.1 + u.2.1.2 = ν.1 ∧ u.2.2 ⊆ ν.2 := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hu
    obtain ⟨h2, h3⟩ := Finset.mem_product.mp h2
    exact ⟨Finset.mem_antidiagonal.mp h1, Finset.mem_antidiagonal.mp h2, Finset.mem_powerset.mp h3⟩
  -- The value of one term.
  have hT : ∀ u ∈ U, ∀ a, T (Φ u a) = ∑ i, ∑ j,
      ((sgn ν : ℂ) * P (b i) (b j) * (oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℂ)) * R i j u a := by
    intro u hu a
    obtain ⟨h1, h2, h3⟩ := hmem u hu
    have hexp' : exp (u.2.1.1, u.2.2) + exp (u.2.1.2, ν.2 \ u.2.2) = exp ν :=
      (hsplit ν _ _).mpr ⟨h2, h3, rfl⟩
    have hcond : (Φ u a).1.1 + (Φ u a).2.1.1 = val β ∧ (Φ u a).1.2 + (Φ u a).2.1.2 = k ∧
        (Φ u a).2.2.1 + (Φ u a).2.2.2 = exp ν :=
      ⟨by rw [← h1, hvadd], by simp [Φ], hexp'⟩
    have hg' : ∀ i j (z' : ℕ), coeffS z' (k - a) (c u.1.2 (u.2.1.2, ν.2 \ u.2.2) (g' i j)) =
        (-1 : ℂ) ^ (deg i * (ν.2 \ u.2.2).card) *
          coeffS z' (k - a) (c u.1.2 (u.2.1.2, ν.2 \ u.2.2) (g j)) := by
      intro i j z'
      by_cases hi : Even (deg i)
      · simp only [g', ite_eq_left hi, (hi.mul_right _).neg_one_pow, one_mul]
      · simp only [g', ite_eq_right hi, hc]
        rw [hp, pow_mul, (Nat.not_even_iff_odd.mp hi).neg_one_pow]
    have hterm : ∀ q : ℕ × ℕ, ks (val u.1.1, a) (exp (u.2.1.1, u.2.2)) (exp (u.2.1.2, ν.2 \ u.2.2)) *
          ((-1 : ℂ) ^ q.1 * P (F q.1 (val u.1.1, a) (exp (u.2.1.1, u.2.2)))
            (G q.2 (val u.1.2, k - a) (exp (u.2.1.2, ν.2 \ u.2.2)))) =
        ∑ i, ∑ j, ((sgn ν : ℂ) * P (b i) (b j) *
          (oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℂ)) *
          (coeffS q.1 a (c u.1.1 (u.2.1.1, u.2.2) (zNeg (f i))) *
            coeffS q.2 (k - a) (c u.1.2 (u.2.1.2, ν.2 \ u.2.2) (g' i j))) := by
      intro q
      rw [hF, hG]
      simp only [← Int.cast_smul_eq_zsmul ℂ, map_smul, map_sum, LinearMap.smul_apply,
        LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_comm.trans
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [hg']
      simp only [hc, hz]
      by_cases h0 : coeffS q.1 a (coneBulkCoefficient data u.1.1 (u.2.1.1, u.2.2) (f i)) = 0
      · simp [h0]
      · have h := hks i u.1.1 ν _ _ a q.1 hexp' h0
        linear_combination ((-1 : ℂ) ^ q.1 *
          coeffS q.1 a (coneBulkCoefficient data u.1.1 (u.2.1.1, u.2.2) (f i)) *
          coeffS q.2 (k - a) (coneBulkCoefficient data u.1.2 (u.2.1.2, ν.2 \ u.2.2) (g j)) *
          P (b i) (b j)) * h
    have hTeq : T (Φ u a) = ks (Φ u a).1 (Φ u a).2.2.1 (Φ u a).2.2.2 *
        ∑ q ∈ Finset.antidiagonal z, (-1 : ℂ) ^ q.1 *
          P (F q.1 (Φ u a).1 (Φ u a).2.2.1) (G q.2 (Φ u a).2.1 (Φ u a).2.2.2) := ite_eq_left hcond
    rw [hTeq, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun q _ => hterm q).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hTfin : ∀ u ∈ U, (Function.support fun a => T (Φ u a)).Finite := by
    intro u hu
    refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hRfin i j u).subset ?_
    intro a ha
    rw [Function.mem_support, hT u hu a] at ha
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, right_ne_zero_of_mul hj⟩⟩
  -- Every nonzero term is indexed by a decomposition.
  have hinj : Function.Injective fun x : ↥U × ℤ => Φ x.1 x.2 := by
    rintro ⟨⟨⟨⟨e1, e2⟩, ⟨p1, p2⟩, s⟩, hu⟩, a⟩ ⟨⟨⟨⟨e1', e2'⟩, ⟨p1', p2'⟩, s'⟩, hu'⟩, a'⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, -⟩, h4, h5⟩ := h
    obtain ⟨h6, h7⟩ := Prod.mk.injEq _ _ _ _ ▸ hexp h4
    obtain ⟨h8, -⟩ := Prod.mk.injEq _ _ _ _ ▸ hexp h5
    obtain rfl := hval h1
    obtain rfl := hval h3
    subst h2 h6 h7 h8
    rfl
  have hrange : ∀ x ∉ Set.range (fun x : ↥U × ℤ => Φ x.1 x.2), T x = 0 := by
    rintro ⟨⟨l1, a1⟩, ⟨l2, a2⟩, m1, m2⟩ hx
    by_contra hne
    have hcond := (ite_ne_right_iff.mp hne).1
    have hval' := (ite_ne_right_iff.mp hne).2
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hval')
    have hq' := right_ne_zero_of_mul hq
    obtain ⟨⟨e1, he1⟩, ⟨ν1, hν1⟩⟩ := hF0 q.1 (l1, a1) m1 (fun h => hq' (by simp [h]))
    obtain ⟨⟨e2, he2⟩, ⟨ν2, hν2⟩⟩ := hG0 q.2 (l2, a2) m2 (fun h => hq' (by simp [h]))
    obtain ⟨hc1, hc2, hc3⟩ := hcond
    simp only at he1 he2 hc1 hc2 hc3
    subst he1 he2 hν1 hν2
    rw [← hvadd] at hc1
    obtain ⟨hs1, hs2, hs3⟩ := (hsplit ν ν1 ν2).mp hc3
    refine hx ⟨(⟨((e1, e2), (ν1.1, ν2.1), ν1.2), Finset.mem_product.mpr
      ⟨Finset.mem_antidiagonal.mpr (hval hc1), Finset.mem_product.mpr
        ⟨Finset.mem_antidiagonal.mpr hs1, Finset.mem_powerset.mpr hs2⟩⟩⟩, a1), ?_⟩
    simp only [Φ, ← hs3, Prod.mk.eta]
    rw [show k - a1 = a2 by omega]
  have hright : (∑ᶠ x, T x) = ∑ u ∈ U, ∑ᶠ a, T (Φ u a) := by
    rw [← TauCeti.finsum_comp_eq_of_injective hinj T hrange]
    exact finsum_product_subtype U (fun u a => T (Φ u a)) hTfin
  -- The left side.
  have hleft : (sgn ν : ℂ) * coeffS z k (c β ν (∑ i, ∑ j, P (b i) (b j) •
      (zNeg (f i) * g' i j))) =
      ∑ i, ∑ j, ∑ u ∈ U, ((sgn ν : ℂ) * P (b i) (b j) *
        (oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℂ)) * ∑ᶠ a, R i j u a := by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hc]
    rw [coneBulkCoefficient_mul data (zNeg (f i)) (g' i j) β ν]
    simp only [map_sum, map_zsmul, Finset.mul_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
    rw [(hS _ _ z k).2, zsmul_eq_mul]
    ring
  refine hleft.trans (Eq.trans ?_ hright.symm)
  have hcomm : ∀ i, (∑ j, ∑ u ∈ U, ((sgn ν : ℂ) * P (b i) (b j) *
        (oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℂ)) * ∑ᶠ a, R i j u a) =
      ∑ u ∈ U, ∑ j, ((sgn ν : ℂ) * P (b i) (b j) *
        (oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℂ)) * ∑ᶠ a, R i j u a :=
    fun i => Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ => hcomm i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hfin2 : ∀ i j, (Function.support fun a => ((sgn ν : ℂ) * P (b i) (b j) *
      (oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℂ)) * R i j u a).Finite :=
    fun i j => (hRfin i j u).subset fun a ha => right_ne_zero_of_mul ha
  rw [finsum_congr (hT u hu), finsum_sum_comm _ _ fun i _ =>
    (Set.finite_iUnion fun j => hfin2 i j).subset fun a ha => by
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      exact Set.mem_iUnion.mpr ⟨j, hj⟩]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_sum_comm _ _ fun j _ => hfin2 i j]
  exact Finset.sum_congr rfl fun j _ => mul_finsum _ _

end HodgeAtoms.BlowupCoefficientRings
