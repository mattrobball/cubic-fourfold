module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.pairing_transfer
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
import TauCeti.Algebra.BigOperators.Finprod

/-!
Multiplication in the cone-bulk completion, read on coefficient families, is the chamber scalar
action.
-/

public section

open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})

open scoped Classical in
/-- Let `x` be an element of the cone-bulk completion and `y` a finite family of such elements,
giving a section with coefficients in the ring `H`. The coefficient family of the section with
entries `x * y i` is obtained from the families of `x` and `y` by the chamber scalar action. -/
theorem coneBulk_mul_scalarAction
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    (hbd : ∀ s : S, ∃ b : ℤ, ∀ a < b, ∀ z, coeffS z a s = 0)
    {L J H K : Type} [AddCommMonoid L] [LinearOrder J] [Ring H] [Algebra ℂ H] [Fintype K]
    (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, Odd (θ (e n)) ↔ Odd (d n))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (b : K → H) (x : coneBulkCompletedAlgebra data) (y : K → coneBulkCompletedAlgebra data)
    (c : L × ℤ → (J →₀ ℕ) → Polynomial ℂ) (v out : L × ℤ → (J →₀ ℕ) → Polynomial H)
    (hc : ∀ β ν z k, (c (val β, k) (E ν)).coeff z =
      (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν x))
    (hv : ∀ β ν z k, (v (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (y i)) • b i)
    (ho : ∀ β ν z k, (out (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (x * y i)) • b i)
    (hc0 : ∀ l m, c l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hv0 : ∀ l m, v l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (ho0 : ∀ l m, out l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) :
    FourierChamberScalarAction θ c v out := by
  have hrangeE : ∀ m : J →₀ ℕ, m ∈ Set.range E ↔ ∀ j, Odd (θ j) → m j ≤ 1 := by
    intro m
    have h := mem_range_enumerationExponent_iff d e m
    simp only [← hE] at h
    refine h.trans ⟨fun h1 j hj => ?_, fun h1 n hn => h1 _ ((hθ n).mpr hn)⟩
    obtain ⟨n, rfl⟩ := e.surjective j
    exact h1 n ((hθ n).mp hj)
  have hsplit : ∀ ν ν₁ ν₂ : Idx[d], E ν₁ + E ν₂ = E ν ↔
      ν₁.1 + ν₂.1 = ν.1 ∧ ν₁.2 ⊆ ν.2 ∧ ν₂.2 = ν.2 \ ν₁.2 := fun ν ν₁ ν₂ => by
    simp only [hE]
    exact enumerationExponent_add_eq_iff d e ν ν₁ ν₂
  have hexp : Function.Injective E := by
    have h := enumerationExponent_injective d e
    exact fun ν ν' h' => h (by simpa only [hE] using h')
  refine fourierChamberScalarAction_of_spec θ c v out fun l m => ?_
  let T (t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) : Polynomial H :=
    if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (θ j) → m j ≤ 1) then
      bulkKoszulSign θ (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
        ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
    else 0
  suffices hT : (Function.support T).Finite ∧ out l m = ∑ᶠ t, T t by convert hT
  -- Every nonzero term comes from two curve classes and two bulk monomials.
  have hTne : ∀ t, T t ≠ 0 → t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
      (∀ j, Odd (θ j) → m j ≤ 1) ∧ c t.1.1 t.1.2 ≠ 0 ∧ v t.2.1 t.2.2 ≠ 0 := by
    intro t ht
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ite_ne_right_iff.mp ht
    exact ⟨h1, h2, h3, fun h => h4 (by simp [h]), fun h => h4 (by simp [h])⟩
  by_cases hin : l.1 ∈ Set.range val ∧ m ∈ Set.range E
  swap
  · have hT0 : ∀ t, T t = 0 := by
      intro t
      by_contra ht
      obtain ⟨h1, h2, h3, h4, h5⟩ := hTne t ht
      obtain ⟨⟨β₁, hβ₁⟩, -⟩ := hc0 _ _ h4
      obtain ⟨⟨β₂, hβ₂⟩, -⟩ := hv0 _ _ h5
      exact hin ⟨⟨β₁ + β₂, by rw [hvadd, hβ₁, hβ₂, ← h1]; rfl⟩, (hrangeE m).mpr h3⟩
    refine ⟨by rw [show T = 0 from funext hT0, Function.support_zero]; exact Set.finite_empty, ?_⟩
    rw [finsum_congr hT0, finsum_zero]
    by_contra h
    exact hin (ho0 l m h)
  obtain ⟨l0, k⟩ := l
  obtain ⟨⟨β, hβ⟩, ν, hν⟩ := hin
  simp only at hβ
  subst hβ hν
  have hle := (hrangeE (E ν)).mp ⟨ν, rfl⟩
  let U := Finset.antidiagonal β ×ˢ (Finset.antidiagonal ν.1 ×ˢ ν.2.powerset)
  let Φ (u : (M × M) × (({a // Even (d a)} →₀ ℕ) × ({a // Even (d a)} →₀ ℕ)) ×
      Finset {a // Odd (d a)}) (a : ℤ) : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) :=
    (((val u.1.1, a), E (u.2.1.1, u.2.2)), ((val u.1.2, k - a), E (u.2.1.2, ν.2 \ u.2.2)))
  have hmem : ∀ u ∈ U, u.1.1 + u.1.2 = β ∧ u.2.1.1 + u.2.1.2 = ν.1 ∧ u.2.2 ⊆ ν.2 := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hu
    obtain ⟨h2, h3⟩ := Finset.mem_product.mp h2
    exact ⟨Finset.mem_antidiagonal.mp h1, Finset.mem_antidiagonal.mp h2, Finset.mem_powerset.mp h3⟩
  have hinj : Function.Injective fun x : ↥U × ℤ => Φ x.1 x.2 := by
    rintro ⟨⟨⟨⟨e1, e2⟩, ⟨p1, p2⟩, s⟩, hu⟩, a⟩ ⟨⟨⟨⟨e1', e2'⟩, ⟨p1', p2'⟩, s'⟩, hu'⟩, a'⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨⟨⟨h1, h2⟩, h4⟩, ⟨h3, -⟩, h5⟩ := h
    obtain ⟨h6, h7⟩ := Prod.mk.injEq _ _ _ _ ▸ hexp h4
    obtain ⟨h8, -⟩ := Prod.mk.injEq _ _ _ _ ▸ hexp h5
    obtain rfl := hval h1
    obtain rfl := hval h3
    subst h2 h6 h7 h8
    rfl
  have hrange : ∀ t ∉ Set.range (fun x : ↥U × ℤ => Φ x.1 x.2), T t = 0 := by
    rintro ⟨⟨⟨l1, a1⟩, m1⟩, ⟨l2, a2⟩, m2⟩ hx
    by_contra hne
    obtain ⟨hc1, hc3, -, h4, h5⟩ := hTne _ hne
    obtain ⟨⟨e1, he1⟩, ⟨ν1, hν1⟩⟩ := hc0 _ _ h4
    obtain ⟨⟨e2, he2⟩, ⟨ν2, hν2⟩⟩ := hv0 _ _ h5
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at he1 he2 hc1 hc3 hν1 hν2
    obtain ⟨hc1, hc2⟩ := hc1
    subst he1 he2 hν1 hν2
    rw [← hvadd] at hc1
    obtain ⟨hs1, hs2, hs3⟩ := (hsplit ν ν1 ν2).mp hc3
    refine hx ⟨(⟨((e1, e2), (ν1.1, ν2.1), ν1.2), Finset.mem_product.mpr
      ⟨Finset.mem_antidiagonal.mpr (hval hc1), Finset.mem_product.mpr
        ⟨Finset.mem_antidiagonal.mpr hs1, Finset.mem_powerset.mpr hs2⟩⟩⟩, a1), ?_⟩
    simp only [Φ, ← hs3, Prod.mk.eta]
    rw [show k - a1 = a2 by omega]
  -- The poles of the two factors bound the Laurent exponents.
  have hcbd : ∀ β ν, ∃ b₀ : ℤ, ∀ a < b₀, c (val β, a) (E ν) = 0 := by
    intro β ν
    obtain ⟨b₀, hb₀⟩ := hbd (coneBulkCoefficient data β ν x)
    exact ⟨b₀, fun a ha => Polynomial.ext fun z => by
      rw [hc, hb₀ a ha z, mul_zero, Polynomial.coeff_zero]⟩
  have hvbd : ∀ β ν, ∃ b₀ : ℤ, ∀ a < b₀, v (val β, a) (E ν) = 0 := by
    intro β ν
    choose b₀ hb₀ using fun i => hbd (coneBulkCoefficient data β ν (y i))
    obtain ⟨B, hB⟩ := (Finset.univ.image b₀).exists_ge
    refine ⟨B, fun a ha => Polynomial.ext fun z => ?_⟩
    rw [hv, Polynomial.coeff_zero, Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [hb₀ i a (lt_of_lt_of_le ha (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) z,
      zero_smul]
  have hTfin : ∀ u, (Function.support fun a => T (Φ u a)).Finite := by
    intro u
    obtain ⟨b₁, hb₁⟩ := hcbd u.1.1 (u.2.1.1, u.2.2)
    obtain ⟨b₂, hb₂⟩ := hvbd u.1.2 (u.2.1.2, ν.2 \ u.2.2)
    refine (Set.finite_Icc b₁ (k - b₂)).subset fun a ha => ?_
    obtain ⟨-, -, -, h4, h5⟩ := hTne _ ha
    refine ⟨not_lt.mp fun h => h4 (hb₁ a h), ?_⟩
    have : ¬ k - a < b₂ := fun h => h5 (hb₂ _ h)
    omega
  have hsupp : (Function.support T).Finite := by
    refine (Set.finite_iUnion fun u : ↥U => (hTfin u.1).image (Φ u.1)).subset fun t ht => ?_
    by_contra hn
    refine ht (hrange t ?_)
    rintro ⟨⟨u, a⟩, rfl⟩
    exact hn (Set.mem_iUnion.mpr ⟨u, a, ht, rfl⟩)
  refine ⟨hsupp, Polynomial.ext fun z => ?_⟩
  -- One coefficient of one term.
  let R (i : K) (u : (M × M) × (({a // Even (d a)} →₀ ℕ) × ({a // Even (d a)} →₀ ℕ)) ×
      Finset {a // Odd (d a)}) (a : ℤ) : ℂ := ∑ q ∈ Finset.antidiagonal z,
    coeffS q.1 a (coneBulkCoefficient data u.1.1 (u.2.1.1, u.2.2) x) *
      coeffS q.2 (k - a) (coneBulkCoefficient data u.1.2 (u.2.1.2, ν.2 \ u.2.2) (y i))
  have hRfin : ∀ i u, (Function.support (R i u)).Finite := fun i u => (hS _ _ z k).1
  have hT : ∀ u ∈ U, ∀ a, (T (Φ u a)).coeff z =
      ∑ i, (((sgn ν * oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℤ) : ℂ) * R i u a) • b i := by
    intro u hu a
    obtain ⟨h1, h2, h3⟩ := hmem u hu
    have hexp' : E (u.2.1.1, u.2.2) + E (u.2.1.2, ν.2 \ u.2.2) = E ν :=
      (hsplit ν _ _).mpr ⟨h2, h3, rfl⟩
    have hcond : (Φ u a).1.1 + (Φ u a).2.1 = (val β, k) ∧
        (Φ u a).1.2 + (Φ u a).2.2 = E ν ∧ (∀ j, Odd (θ j) → E ν j ≤ 1) :=
      ⟨Prod.ext (by simp [Φ, ← h1, hvadd]) (by simp [Φ]), hexp', hle⟩
    have hTeq : T (Φ u a) = bulkKoszulSign θ
        ((E (u.2.1.1, u.2.2)).toMultiset.sort ++ (E (u.2.1.2, ν.2 \ u.2.2)).toMultiset.sort).get •
        ((c (val u.1.1, a) (E (u.2.1.1, u.2.2))).map (algebraMap ℂ H) *
          v (val u.1.2, k - a) (E (u.2.1.2, ν.2 \ u.2.2))) := ite_eq_left hcond
    have hsign := enumerationSign_mul d e θ hθ ν (u.2.1.1, u.2.2) (u.2.1.2, ν.2 \ u.2.2)
      (by simpa only [hE] using hexp')
    rw [← hE, ← hE, ← hsgn, ← hsgn, ← hsgn] at hsign
    have hsign' := congrArg (Int.cast : ℤ → ℂ) hsign
    push_cast at hsign'
    rw [hTeq, ← Int.cast_smul_eq_zsmul ℂ]
    refine (Polynomial.coeff_smul _ _ _).trans ?_
    rw [Polynomial.coeff_mul]
    have hq : ∀ q : ℕ × ℕ, ((c (val u.1.1, a) (E (u.2.1.1, u.2.2))).map (algebraMap ℂ H)).coeff q.1 *
        (v (val u.1.2, k - a) (E (u.2.1.2, ν.2 \ u.2.2))).coeff q.2 =
        ∑ i, (((sgn (u.2.1.1, u.2.2) : ℂ) * (sgn (u.2.1.2, ν.2 \ u.2.2) : ℂ)) *
          (coeffS q.1 a (coneBulkCoefficient data u.1.1 (u.2.1.1, u.2.2) x) *
            coeffS q.2 (k - a) (coneBulkCoefficient data u.1.2 (u.2.1.2, ν.2 \ u.2.2) (y i)))) •
              b i := by
      intro q
      rw [Polynomial.coeff_map, hc, hv, ← Algebra.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_smul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, smul_smul, ← Finset.mul_sum]
    congr 1
    change _ * (_ * R i u a) = _ * R i u a
    push_cast
    linear_combination (-R i u a) * hsign'
  have hright : (∑ᶠ t, T t) = ∑ u ∈ U, ∑ᶠ a, T (Φ u a) := by
    rw [← TauCeti.finsum_comp_eq_of_injective hinj T hrange]
    exact finsum_product_subtype U (fun u a => T (Φ u a)) fun u _ => hTfin u
  have hcoeff : ∀ u ∈ U, (∑ᶠ a, T (Φ u a)).coeff z =
      ∑ i, (((sgn ν * oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℤ) : ℂ) * ∑ᶠ a, R i u a) • b i := by
    intro u hu
    refine ((Polynomial.lcoeff H z).toAddMonoidHom.map_finsum (hTfin u)).trans ?_
    refine (finsum_congr (hT u hu)).trans ?_
    have hfin2 : ∀ i, (Function.support fun a =>
        (((sgn ν * oddMonomialSign d u.2.2 (ν.2 \ u.2.2) : ℤ) : ℂ) * R i u a) • b i).Finite :=
      fun i => (hRfin i u).subset fun a ha h0 => ha (by simp [h0])
    rw [finsum_sum_comm _ _ fun i _ => hfin2 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_finsum]
    exact ((LinearMap.toSpanSingleton ℂ H (b i)).toAddMonoidHom.map_finsum
      ((hRfin i u).subset fun a ha => right_ne_zero_of_mul ha)).symm
  rw [hright, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hcoeff, ho, Finset.sum_comm,
    ← Int.cast_smul_eq_zsmul ℂ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  rw [coneBulkCoefficient_mul data x (y i) β ν]
  simp only [map_sum, map_zsmul, Finset.mul_sum]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  rw [(hS _ _ z k).2, zsmul_eq_mul]
  push_cast
  ring

end HodgeAtoms.BlowupCoefficientRings
