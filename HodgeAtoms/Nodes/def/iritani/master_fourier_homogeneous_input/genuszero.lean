module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient_public.fundamentalSolutionPolynomialCoefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api

public section

namespace HodgeAtoms

variable {A H D I J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
  [Zero D] [LinearOrder I] [LinearOrder J]

/-- The genus-zero fundamental solution coefficient is additive in the input
class when the correlator is additive in its first insertion. -/
theorem genusZeroFundamentalSolution_add
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H) (odd : I → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (hadd : ∀ (d : D) (k : ℕ) (x y : H) (xs : List H),
      correlator d k ((x + y) :: xs) = correlator d k (x :: xs) + correlator d k (y :: xs))
    (a b : H) (aOdd : Bool) (d : D) (m : I →₀ ℕ) (t : ℕ) :
    genusZeroFundamentalSolution pairing insertion odd correlator (a + b) aOdd d m t =
      genusZeroFundamentalSolution pairing insertion odd correlator a aOdd d m t +
        genusZeroFundamentalSolution pairing insertion odd correlator b aOdd d m t := by
  classical
  cases t with
  | zero =>
    rw [genusZeroFundamentalSolution_zero, genusZeroFundamentalSolution_zero,
      genusZeroFundamentalSolution_zero]
    by_cases hdm : d = 0 ∧ m = 0 <;> simp [hdm]
  | succ k =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ,
      genusZeroFundamentalSolution_succ]
    by_cases hdm : d = 0 ∧ m = 0
    · simp [hdm]
    · simp only [hdm, if_false]
      rw [← smul_add, ← map_add]
      congr 1
      congr 1
      rw [← descendantBulkCoefficient_add]
      exact congrArg (descendantBulkCoefficient odd m) (funext fun w => hadd d k a b _)

/-- The genus-zero fundamental solution coefficient is homogeneous in the input
class for scalars of `A` when the correlator is homogeneous in its first
insertion. -/
theorem genusZeroFundamentalSolution_smul
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H) (odd : I → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (hsmul : ∀ (d : D) (k : ℕ) (p : A) (x : H) (xs : List H),
      correlator d k ((p • x) :: xs) = p • correlator d k (x :: xs))
    (p : A) (a : H) (aOdd : Bool) (d : D) (m : I →₀ ℕ) (t : ℕ) :
    genusZeroFundamentalSolution pairing insertion odd correlator (p • a) aOdd d m t =
      p • genusZeroFundamentalSolution pairing insertion odd correlator a aOdd d m t := by
  classical
  cases t with
  | zero =>
    rw [genusZeroFundamentalSolution_zero, genusZeroFundamentalSolution_zero]
    by_cases hdm : d = 0 ∧ m = 0 <;> simp [hdm]
  | succ k =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ]
    by_cases hdm : d = 0 ∧ m = 0
    · simp [hdm]
    · simp only [hdm, if_false]
      have hdesc : descendantBulkCoefficient odd m
            (fun w => correlator d k ((p • a) :: w.map insertion)) =
          p • descendantBulkCoefficient odd m
            (fun w => correlator d k (a :: w.map insertion)) := by
        have heval : (fun w : List I => correlator d k ((p • a) :: w.map insertion)) =
            (fun w : List I => p • correlator d k (a :: w.map insertion)) :=
          funext fun w => hsmul d k p a _
        rw [heval]
        unfold descendantBulkCoefficient
        dsimp only
        by_cases hodd : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
        · simp only [hodd, ite_true, smul_zero]
        · simp only [hodd, ite_false]
          have hcomm : ∀ (q : ℚ) (x : Module.Dual A H), q • (p • x) = p • (q • x) := by
            intro q x
            exact smul_comm q p x
          rw [smul_comm p, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro w _
          rw [hcomm]
      rw [hdesc, map_smul]
      exact smul_comm _ _ _

/-- Transport of the genus-zero fundamental solution coefficient along an
equivalence of bulk coordinate types: the coefficient over `I` at the pushed
monomial is the epsilon sign times the coefficient over `J`. -/
theorem genusZeroFundamentalSolution_transport (e : J ≃ I)
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulkJ : J → H) (bulkI : I → H)
    (oddJ : J → Bool) (oddI : I → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (hbulk : ∀ j, bulkI (e j) = bulkJ j) (hodd : ∀ j, oddI (e j) = oddJ j)
    (a : H) (aOdd : Bool) (d : D) (v : J →₀ ℕ) (t : ℕ)
    (hm : ∀ j, oddI (e j) = true → v j ≤ 1) :
    genusZeroFundamentalSolution pairing bulkI oddI correlator a aOdd d (v.mapDomain e) t =
      monomialEpsilonSign e oddI v •
        genusZeroFundamentalSolution pairing bulkJ oddJ correlator a aOdd d v t := by
  classical
  cases t with
  | zero =>
    rw [genusZeroFundamentalSolution_zero, genusZeroFundamentalSolution_zero]
    have hmap0 : v.mapDomain e = 0 ↔ v = 0 := by
      constructor
      · intro h0
        ext x
        have h2 := congrFun (congrArg DFunLike.coe h0) (e x)
        rw [Finsupp.mapDomain_apply_of_injective e.injective] at h2
        simpa using h2
      · intro h0
        rw [h0, Finsupp.mapDomain_zero]
    by_cases hdm : d = 0 ∧ v = 0
    · obtain ⟨hd0, hv0⟩ := hdm
      have hε : monomialEpsilonSign e oddI v = 1 := by
        rw [hv0, monomialEpsilonSign_eq]
        have hsort : (0 : J →₀ ℕ).toMultiset.sort (· ≤ ·) = [] := by simp
        rw [hsort, monomialDiscordanceSum_nil]
        simp
      rw [if_pos ⟨hd0, hmap0.mpr hv0⟩, if_pos ⟨hd0, hv0⟩, hε, one_smul]
    · by_cases hd0 : d = 0
      · have hv0 : v ≠ 0 := fun hv => hdm ⟨hd0, hv⟩
        have hmap : v.mapDomain e ≠ 0 := fun h0 => hv0 (hmap0.mp h0)
        simp [hd0, hv0, hmap, hdm]
      · simp [hd0, hdm]
  | succ k =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ]
    have hmap0 : v.mapDomain e = 0 ↔ v = 0 := by
      constructor
      · intro h0
        ext x
        have h2 := congrFun (congrArg DFunLike.coe h0) (e x)
        rw [Finsupp.mapDomain_apply_of_injective e.injective] at h2
        simpa using h2
      · intro h0
        rw [h0, Finsupp.mapDomain_zero]
    by_cases hdm : d = 0 ∧ v = 0
    · obtain ⟨hd0, hv0⟩ := hdm
      simp [hd0, hv0, hmap0.mpr hv0]
    · have hdmI : ¬ (d = 0 ∧ v.mapDomain e = 0) := by
        rintro ⟨hd0, hv0⟩
        exact hdm ⟨hd0, hmap0.mp hv0⟩
      simp only [hdm, hdmI, if_false]
      have hcount : (v.mapDomain e).toMultiset.toList.countP oddI =
          v.toMultiset.toList.countP oddJ := by
        have hcoeI : ∀ (s : Multiset I) (q : I → Bool), s.toList.countP q =
            s.countP (fun a => q a = true) := by
          intro s q
          conv_rhs => rw [← Multiset.coe_toList s, Multiset.coe_countP]
          refine List.countP_congr fun x _ => ?_
          cases q x <;> simp
        have hcoeJ : ∀ (s : Multiset J) (q : J → Bool), s.toList.countP q =
            s.countP (fun a => q a = true) := by
          intro s q
          conv_rhs => rw [← Multiset.coe_toList s, Multiset.coe_countP]
          refine List.countP_congr fun x _ => ?_
          cases q x <;> simp
        rw [hcoeI, ← Finsupp.toMultiset_map, Multiset.countP_map, hcoeJ]
        rw [← Multiset.countP_eq_card_filter]
        congr 1
        funext x
        rw [hodd x]
      have hdesc := descendantBulkCoefficient_mapDomain_equiv e oddI v hm
        (fun word => correlator d k (a :: word.map bulkJ))
        (fun word => correlator d k (a :: word.map bulkI))
        (fun w => by
          congr 1
          congr 1
          rw [List.map_map]
          exact List.map_congr_left fun j _ => hbulk j)
      have hoddJ : (fun j => oddI (e j)) = oddJ := funext hodd
      rw [hoddJ] at hdesc
      have hεQ : ((-1 : ℚ) ^ monomialDiscordanceSum e oddI v.toMultiset.sort) •
          descendantBulkCoefficient oddJ v
            (fun word => correlator d k (a :: word.map bulkJ)) =
          monomialEpsilonSign e oddI v •
            descendantBulkCoefficient oddJ v
              (fun word => correlator d k (a :: word.map bulkJ)) := by
        rw [monomialEpsilonSign_eq, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow,
          Int.cast_neg, Int.cast_one]
      have hmapz : pairing.symm (((monomialEpsilonSign e oddI v : ℤ) : A) •
            descendantBulkCoefficient oddJ v
              (fun word => correlator d k (a :: word.map bulkJ))) =
          ((monomialEpsilonSign e oddI v : ℤ) : A) • pairing.symm
            (descendantBulkCoefficient oddJ v
              (fun word => correlator d k (a :: word.map bulkJ))) := by
        exact map_smul _ _ _
      rw [hdesc, hεQ, hcount, ← Int.cast_smul_eq_zsmul A, hmapz,
        Int.cast_smul_eq_zsmul, smul_comm]

end HodgeAtoms
