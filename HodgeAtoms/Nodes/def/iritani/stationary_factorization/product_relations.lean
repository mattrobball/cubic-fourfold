module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_degree_zero
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

/-- The bulk coefficient at the trivial monomial is the value at the empty word. -/
theorem descendantBulkCoefficient_at_zero {I R : Type*} [LinearOrder I] [AddCommGroup R]
    [Module ℚ R] (odd : I → Bool) (f : List I → R) :
    descendantBulkCoefficient odd 0 f = f [] := by
  have h0 : ¬ ∃ i ∈ (0 : I →₀ ℕ).support, odd i = true ∧ 1 < (0 : I →₀ ℕ) i := by
    rintro ⟨i, hi, -⟩
    rw [Finsupp.support_zero] at hi
    exact absurd hi (Finset.notMem_empty i)
  have h1 : (0 : I →₀ ℕ).toMultiset.toList = [] := by
    rw [map_zero, Multiset.toList_zero]
  have h2 : ([] : List I).permutations.toFinset = {[]} := by
    ext w
    rw [List.mem_toFinset, List.mem_permutations, Finset.mem_singleton, List.perm_nil]
  have h3 : monomialInversionCount odd ([] : List I) = 0 := by
    rw [monomialInversionCount_eq_tails]
    simp
  rw [descendantBulkCoefficient_eq_sum_words odd 0 f h0, h1, h2, Finset.sum_singleton, h3]
  simp

/-- The bulk coefficient only depends on the words with the given monomial. -/
theorem descendantBulkCoefficient_congr {I R : Type*} [LinearOrder I] [AddCommGroup R]
    [Module ℚ R] (odd : I → Bool) (m : I →₀ ℕ) (f g : List I → R)
    (h : ∀ word : List I, word.length = m.degree → f word = g word) :
    descendantBulkCoefficient odd m f = descendantBulkCoefficient odd m g := by
  by_cases hm : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · rw [descendantBulkCoefficient_of_repeated odd m f hm,
      descendantBulkCoefficient_of_repeated odd m g hm]
  · rw [descendantBulkCoefficient_eq_sum_words odd m f hm,
      descendantBulkCoefficient_eq_sum_words odd m g hm]
    refine congrArg _ (Finset.sum_congr rfl fun word hw => ?_)
    rw [h word ?_]
    have hp : List.Perm word m.toMultiset.toList :=
      List.mem_permutations.mp (List.mem_toFinset.mp hw)
    rw [hp.length_eq, Multiset.length_toList, Finsupp.card_toMultiset]
    rfl

variable (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

variable {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) x)
    (B : (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)

include hb hIn

/-- The quantum product coefficient at the trivial exponents is the cup product. -/
theorem bulkProdOrd_zero (i t : Fin N) :
    bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor (b i) (decide (deg i % 2 = 1)) (b t)
      0 0 = b i * b t := by
  have hn : TauCeti.oddDegree
      (fun t : Fin N => if decide (deg t % 2 = 1) = true then (1 : ZMod 2) else 0) 0 = 0 := by
    rw [oddDegree_eq_countP (fun t => decide (deg t % 2 = 1)) 0, map_zero, Multiset.toList_zero,
      List.countP_nil]
  rw [bulkProdOrd_def, descendantBulkCoefficient_at_zero, gradedSign_basis Y b deg hb, hn,
    ite_self, pow_zero, one_zsmul,
    ite_eq_right (fun h => Nat.not_odd_zero h.2), one_smul]
  refine B.injective ?_
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun z => ?_
  have h := cor_zero_pair Y B cor hIn 0 (b i) (b t) z
  rw [ite_eq_left rfl] at h
  exact h

/-- The unit of the cohomology ring is a right unit of the quantum product. -/
theorem bulkProdOrd_unit (u : Fin N) (hu : b u = 1) (hdu : deg u = 0) (i : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) :
    bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor (b i) (decide (deg i % 2 = 1)) (b u)
      d P = if d = 0 ∧ P = 0 then b i else 0 := by
  by_cases h0 : d = 0 ∧ P = 0
  · rw [ite_eq_left h0, h0.1, h0.2, bulkProdOrd_zero Y b deg hb B cor hIn, hu, mul_one]
  rw [ite_eq_right h0, bulkProdOrd_def, gradedSign_basis Y b deg hb,
    ite_eq_right (c := Odd (deg u) ∧ _) (fun h => Nat.not_odd_zero (hdu ▸ h.1)), one_smul,
    descendantBulkCoefficient_congr _ P _ (fun _ => 0) fun word hw => ?_,
    descendantBulkCoefficient_zero, map_zero, smul_zero]
  have hswap := ordinaryCor_adjacent_swap Y b deg (fun t => decide (deg t % 2 = 1))
    (fun _ => rfl) hb B cor hIn d [] i u word
  have h1 : cor d 0 (b i :: b u :: word.map b) =
      ((-1 : ℂ) ^ (if decide (deg i % 2 = 1) = true ∧ decide (deg u % 2 = 1) = true then 1 else 0)) •
        cor d 0 (b u :: b i :: word.map b) := hswap
  have h2 : cor d 0 (b u :: b i :: word.map b) = 0 := by
    refine LinearMap.ext fun z => ?_
    rw [hu, cor_unit Y B cor hIn d 0 (b i :: word.map b) ?_ z, ite_eq_left rfl]
    · rfl
    · by_cases hd : d = 0
      · right
        have hP : P.degree ≠ 0 := fun h => h0 ⟨hd, (Finsupp.degree_eq_zero_iff P).mp h⟩
        rw [List.length_cons, List.length_map, hw]
        omega
      · exact Or.inl hd
  rw [h1, h2, smul_zero]

/-- A class of even degree commutes with every class for the quantum product. -/
theorem bulkProdOrd_comm (r : Fin N) (hr : Even (deg r)) (t : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) :
    bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor (b r) (decide (deg r % 2 = 1)) (b t)
      d P =
    bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor (b t) (decide (deg t % 2 = 1)) (b r)
      d P := by
  have hr' : decide (deg r % 2 = 1) = false := by
    rw [decide_eq_false_iff_not, ← Nat.odd_iff, Nat.not_odd_iff_even]
    exact hr
  rw [bulkProdOrd_def, bulkProdOrd_def, gradedSign_basis Y b deg hb, gradedSign_basis Y b deg hb,
    ite_eq_right (c := Odd (deg r) ∧ _) (fun h => Nat.not_odd_iff_even.mpr hr h.1), one_smul, hr']
  generalize TauCeti.oddDegree
    (fun t : Fin N => if decide (deg t % 2 = 1) = true then (1 : ZMod 2) else 0) P = n
  let c : ℂ := if Odd (deg t) ∧ Odd n then -1 else 1
  have hword : (fun word : List (Fin N) => cor d 0 (b r :: (c • b t) :: word.map b)) =
      fun word => c • cor d 0 (b t :: b r :: word.map b) := by
    funext word
    have h1 := ordinaryCor_smul_insert Y B cor hIn d 0 [b r] (word.map b) c (b t)
    have h2 := ordinaryCor_adjacent_swap Y b deg (fun t => decide (deg t % 2 = 1))
      (fun _ => rfl) hb B cor hIn d [] r t word
    rw [ite_eq_right (fun h => Bool.false_ne_true (hr'.symm.trans h.1)), pow_zero, one_smul] at h2
    have h3 : cor d 0 (b r :: b t :: word.map b) = cor d 0 (b t :: b r :: word.map b) := h2
    refine Eq.trans h1 ?_
    exact congrArg (c • ·) h3
  have hsmul : descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) P
      (fun word => c • cor d 0 (b t :: b r :: word.map b)) =
      c • descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) P
        (fun word => cor d 0 (b t :: b r :: word.map b)) :=
    (descendantBulkCoefficient_map ((LinearMap.lsmul ℂ (Module.Dual ℂ HC) c).restrictScalars ℚ)
      (fun k => decide (deg k % 2 = 1)) P
      (fun word => cor d 0 (b t :: b r :: word.map b))).symm
  have hleft : descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) P
      (fun word => cor d 0 (b r :: ((if Odd (deg t) ∧ Odd n then (-1 : ℂ) else 1) • b t) ::
        word.map b)) =
      c • descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) P
        (fun word => cor d 0 (b t :: b r :: word.map b)) :=
    (congrArg _ hword).trans hsmul
  rw [hleft, map_smul, ite_eq_right Bool.false_ne_true, pow_zero, one_zsmul]
  by_cases ht : deg t % 2 = 1
  · rw [ite_eq_left (decide_eq_true ht)]
    by_cases hn : Odd n
    · rw [hn.neg_one_pow, show c = -1 from ite_eq_left ⟨Nat.odd_iff.mpr ht, hn⟩, neg_smul,
        one_smul, neg_smul, one_smul]
    · rw [(Nat.not_odd_iff_even.mp hn).neg_one_pow, show c = 1 from ite_eq_right fun h => hn h.2,
        one_smul, one_smul]
  · rw [ite_eq_right (fun h => ht (of_decide_eq_true h)), pow_zero,
      show c = 1 from ite_eq_right fun h => ht (Nat.odd_iff.mp h.1), one_smul, one_smul]

end HodgeAtoms
