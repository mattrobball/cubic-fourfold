module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {L J : Type*} [AddCommGroup L] [LinearOrder J]

/-- The signed convolution ring of the complex families on Novikov exponents and bulk monomials
which are supported in a submonoid `A` with finite decompositions and vanish at repeated odd
variables. -/
def familyTwist (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite) :
    TwistData (L × (J →₀ ℕ)) where
  K := A
  anti s := (bulkPairFinite A hA s).toFinset
  mem_anti s p := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩
  good s := ∀ j, Odd (θ j) → s.2 j ≤ 1
  good_zero j _ := Nat.zero_le _
  good_left a b h j hj := le_trans (Nat.le_add_right _ _) (h j hj)
  sgn p q := (-1 : ℂ) ^ bulkCrossExp θ p.2 q.2
  sgn_add_left a b d := by
    show (-1 : ℂ) ^ bulkCrossExp θ (a.2 + b.2) d.2 = _
    rw [bulkCrossExp_add_left, pow_add]
  sgn_add_right a b d := by
    show (-1 : ℂ) ^ bulkCrossExp θ a.2 (b.2 + d.2) = _
    rw [bulkCrossExp_add_right, pow_add]
  sgn_zero_left d := by
    show (-1 : ℂ) ^ bulkCrossExp θ 0 d.2 = 1
    rw [bulkCrossExp_def, Finsupp.sum_zero_index, pow_zero]
  sgn_zero_right d := by
    show (-1 : ℂ) ^ bulkCrossExp θ d.2 0 = 1
    rw [bulkCrossExp_def]
    simp

variable (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

theorem familyTwist_mem_K (s : L × (J →₀ ℕ)) : s ∈ (familyTwist θ A hA).K ↔ s ∈ A := by
  rfl

theorem familyTwist_good (s : L × (J →₀ ℕ)) :
    (familyTwist θ A hA).good s ↔ ∀ j, Odd (θ j) → s.2 j ≤ 1 := by
  rfl

theorem familyTwist_sgn (p q : L × (J →₀ ℕ)) :
    (familyTwist θ A hA).sgn p q = (-1 : ℂ) ^ bulkCrossExp θ p.2 q.2 := by
  rfl

/-- A family as a series. -/
def familySeries (F : L × (J →₀ ℕ) → ℂ) : TwistSeries (familyTwist θ A hA) where
  coeff s := if s ∈ (familyTwist θ A hA).K ∧ (familyTwist θ A hA).good s then F s else 0
  coeff_eq_zero _ h := ite_eq_right h

theorem familySeries_coeff (F : L × (J →₀ ℕ) → ℂ) (s : L × (J →₀ ℕ)) :
    (familySeries θ A hA F).coeff s =
      if s ∈ (familyTwist θ A hA).K ∧ (familyTwist θ A hA).good s then F s else 0 := by
  rfl

/-- At a monomial without repeated odd variables the coefficient is the value of the family. -/
theorem familySeries_coeff_eq (F : L × (J →₀ ℕ) → ℂ) (hF : ∀ s, s ∉ A → F s = 0)
    (s : L × (J →₀ ℕ)) (hs : ∀ j, Odd (θ j) → s.2 j ≤ 1) :
    (familySeries θ A hA F).coeff s = F s := by
  rw [familySeries_coeff]
  by_cases h : s ∈ A
  · exact ite_eq_left ⟨h, hs⟩
  · rw [ite_eq_right fun h' => h h'.1, hF s h]

theorem familySeries_one : familySeries θ A hA (fun s => if s = 0 then 1 else 0) = 1 := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_one, familySeries_coeff, ite_eq_left ⟨hK, hg⟩]
  by_cases h : s = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem familySeries_mul (F G : L × (J →₀ ℕ) → ℂ) (hF : ∀ s, s ∉ A → F s = 0)
    (hG : ∀ s, s ∉ A → G s = 0) :
    familySeries θ A hA F * familySeries θ A hA G = familySeries θ A hA (bulkFamilyProd θ F G) := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_mul _ _ ⟨hK, hg⟩, familySeries_coeff, ite_eq_left ⟨hK, hg⟩,
    bulkFamilyProd_def]
  symm
  rw [finsum_eq_sum_of_support_subset (s := (familyTwist θ A hA).anti s) _ ?_]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := ((familyTwist θ A hA).mem_anti _ _).mp hp
    have hg' : (familyTwist θ A hA).good (p.1 + p.2) := h3.symm ▸ hg
    rw [ite_eq_left h3, familySeries_coeff, familySeries_coeff,
      ite_eq_left ⟨h1, (familyTwist θ A hA).good_left _ _ hg'⟩,
      ite_eq_left ⟨h2, TwistSeries.good_right hg'⟩, familyTwist_sgn, bulkProdSign_eq]
    push_cast
    rfl
  · intro p hp
    have h3 : p.1 + p.2 = s := by
      by_contra h
      exact hp (ite_eq_right h)
    have hp' : (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * G p.2 ≠ 0 := fun h0 =>
      hp ((ite_eq_left h3).trans h0)
    refine Finset.mem_coe.mpr (((familyTwist θ A hA).mem_anti _ _).mpr ⟨?_, ?_, h3⟩)
    · by_contra h
      exact hp' (by rw [hF _ h, mul_zero, zero_mul])
    · by_contra h
      exact hp' (by rw [hG _ h, mul_zero])

/-- The product of a list of families is the series of their iterated signed product. -/
theorem familySeries_prodList (Fs : List (L × (J →₀ ℕ) → ℂ))
    (hFs : ∀ F ∈ Fs, ∀ s, s ∉ A → F s = 0) :
    (Fs.map (familySeries θ A hA)).prod = familySeries θ A hA (bulkFamilyProdList θ Fs) := by
  induction Fs with
  | nil => rw [List.map_nil, List.prod_nil, bulkFamilyProdList_nil, familySeries_one]
  | cons F Fs ih =>
    have hFs' : ∀ F' ∈ Fs, ∀ s, s ∉ A → F' s = 0 := fun F' h =>
      hFs F' (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.prod_cons, ih hFs', bulkFamilyProdList_cons,
      familySeries_mul θ A hA _ _ (hFs F List.mem_cons_self)
        (bulkFamilyProdList_support θ A Fs hFs')]

variable {D : Type*} (e : D → L) (χ : D → ℂ)

/-- The Novikov monomial of a class with its character. -/
def novikovSeries (d : D) : TwistSeries (familyTwist θ A hA) :=
  familySeries θ A hA fun s => if s = (e d, 0) then χ d else 0

theorem novikovSeries_def (d : D) : novikovSeries θ A hA e χ d =
    familySeries θ A hA fun s => if s = (e d, 0) then χ d else 0 := by
  rfl

theorem novikovSeries_coeff_ne_zero (d : D) (s : L × (J →₀ ℕ))
    (h : (novikovSeries θ A hA e χ d).coeff s ≠ 0) : s = (e d, 0) := by
  by_contra hs
  refine h ?_
  rw [novikovSeries_def, familySeries_coeff, ite_eq_right hs, ite_self]

/-- Multiplication by the Novikov monomial of a class shifts the exponent. -/
theorem novikovSeries_mul_coeff (he : ∀ d, (e d, 0) ∈ A) (d : D)
    (f : TwistSeries (familyTwist θ A hA)) {l : L} {m : J →₀ ℕ}
    (hs : (l, m) ∈ A ∧ ∀ j, Odd (θ j) → m j ≤ 1) :
    (novikovSeries θ A hA e χ d * f).coeff (l, m) = χ d * f.coeff (l - e d, m) := by
  have hg0 : (familyTwist θ A hA).good (e d, 0) := fun j _ => Nat.zero_le _
  have hc : (novikovSeries θ A hA e χ d).coeff (e d, 0) = χ d := by
    rw [novikovSeries_def, familySeries_coeff, ite_eq_left ⟨he d, hg0⟩, ite_eq_left rfl]
  have hsum : ((e d, 0) : L × (J →₀ ℕ)) + (l - e d, m) = (l, m) :=
    Prod.ext (add_sub_cancel _ _) (zero_add _)
  rw [TwistSeries.coeff_mul _ _ hs, Finset.sum_eq_single ((e d, 0), (l - e d, m))]
  · have h1 : (familyTwist θ A hA).sgn (e d, 0) (l - e d, m) = 1 := by
      rw [familyTwist_sgn, bulkCrossExp_def, Finsupp.sum_zero_index, pow_zero]
    rw [h1, one_mul, hc]
  · rintro ⟨a, b⟩ hp hne
    obtain ⟨-, -, h3⟩ := ((familyTwist θ A hA).mem_anti _ _).mp hp
    dsimp only at h3 ⊢
    have ha : (novikovSeries θ A hA e χ d).coeff a = 0 := by
      by_contra h
      have h4 := novikovSeries_coeff_ne_zero θ A hA e χ d a h
      subst h4
      refine hne (Prod.ext rfl ?_)
      exact add_left_cancel (h3.trans hsum.symm)
    rw [ha, mul_zero, zero_mul]
  · intro h
    have h1 : (l - e d, m) ∉ A := fun h1 =>
      h (((familyTwist θ A hA).mem_anti _ _).mpr ⟨he d, h1, hsum⟩)
    rw [f.coeff_eq_zero _ fun h2 => h1 h2.1, mul_zero]

variable {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℂ V]

/-- The sums of signed products of families which occur in the definition of `M(τ)v`, in terms of
the ring of families. -/
theorem finsum_prodList_eq_twistValue (he : ∀ d, (e d, 0) ∈ A)
    (S : I → D × (I →₀ ℕ) → ℕ → V) (x : I → L × (J →₀ ℕ) → ℂ) (w : ℕ → I → L × (J →₀ ℕ) → ℂ)
    (hx : ∀ i s, s ∉ A → x i s = 0) (hw : ∀ k t s, s ∉ A → w k t s = 0)
    (l : L) (m : J →₀ ℕ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) (z : ℤ) :
    ∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
        (χ q.1 * bulkFamilyProdList θ (w q.2.1 q.2.2.1 ::
          (q.2.2.2.toMultiset.sort (· ≤ ·)).map x) (l - e q.1, m)) •
          S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0) =
      twistValue (novikovSeries θ A hA e χ) S (fun i => familySeries θ A hA (x i))
        (fun k t => familySeries θ A hA (w k t)) z (l, m) := by
  rw [twistValue_def]
  let r : (D × (I →₀ ℕ)) × (ℕ × I) ≃ D × ℕ × I × (I →₀ ℕ) :=
    { toFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv r]
  refine finsum_congr ?_
  rintro ⟨⟨d, P⟩, ⟨k, t⟩⟩
  show (if z ≤ (k : ℤ) then _ • S t (d, P) ((k : ℤ) - z).toNat else 0) =
    if z ≤ (k : ℤ) then _ • S t (d, P) ((k : ℤ) - z).toNat else 0
  congr 2
  let Fs := w k t :: (P.toMultiset.sort (· ≤ ·)).map x
  have hFs : ∀ F ∈ Fs, ∀ s, s ∉ A → F s = 0 := by
    intro F hF s hs
    rcases List.mem_cons.mp hF with rfl | hF
    · exact hw k t s hs
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hF
      exact hx i s hs
  have h1 : familySeries θ A hA (w k t) * superMonomial (fun i => familySeries θ A hA (x i)) P =
      familySeries θ A hA (bulkFamilyProdList θ Fs) := by
    rw [← familySeries_prodList θ A hA Fs hFs, List.map_cons, List.prod_cons, List.map_map,
      superMonomial_def]
    rfl
  show χ d * bulkFamilyProdList θ Fs (l - e d, m) =
    (novikovSeries θ A hA e χ d * familySeries θ A hA (w k t) *
      superMonomial (fun i => familySeries θ A hA (x i)) P).coeff (l, m)
  rw [mul_assoc, h1]
  by_cases hlm : (l, m) ∈ A
  · rw [novikovSeries_mul_coeff θ A hA e χ he d _ ⟨hlm, hm⟩,
      familySeries_coeff_eq θ A hA _ (bulkFamilyProdList_support θ A Fs hFs) _ hm]
  · rw [TwistSeries.coeff_eq_zero _ _ fun h => hlm h.1,
      bulkFamilyProdList_support θ A Fs hFs (l - e d, m) fun h => hlm ?_, mul_zero]
    have h2 := A.add_mem (he d) h
    have h3 : ((e d, 0) : L × (J →₀ ℕ)) + (l - e d, m) = (l, m) :=
      Prod.ext (add_sub_cancel _ _) (zero_add _)
    rwa [h3] at h2

end

end HodgeAtoms
