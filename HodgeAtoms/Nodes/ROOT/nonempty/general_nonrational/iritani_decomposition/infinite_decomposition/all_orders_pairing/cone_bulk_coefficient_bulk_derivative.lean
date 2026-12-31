module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivative_grading_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivative_filtration_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivative_parity_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_shifted_twisted_family_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.bulk_weight_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_canonical_adjoin_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.bounded_prodlist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import TauCeti.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

public noncomputable section

open CategoryTheory
open scoped TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" d "]" =>
  (MvPolynomial EvenIdx[d] ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))
local notation "Raw[" S "," C "," d "]" =>
  ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d])
local notation "OddBasis[" d "]" =>
  Module.Basis.ExteriorAlgebra
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))
local notation "BulkBasis[" d "]" =>
  Module.Basis.tensorProduct (MvPolynomial.basisMonomials EvenIdx[d] ℂ) OddBasis[d]

/-- The explicit left bulk derivative on the natural-parity bulk superpolynomial algebra:
the partial derivative in an even coordinate and contraction with the coordinate vector in an
odd coordinate. -/
noncomputable def bulkSuperPDerivative (d : Pos → ℕ) (k : Pos) :
    NatBulkSuperPolynomialAlgebra ℂ d →ₗ[ℂ] NatBulkSuperPolynomialAlgebra ℂ d :=
  if hk : Even (d k) then
    TensorProduct.map
      ((MvPolynomial.pderiv (R := ℂ) (⟨k, hk⟩ : EvenIdx[d])) :
        MvPolynomial EvenIdx[d] ℂ →ₗ[ℂ] MvPolynomial EvenIdx[d] ℂ)
      LinearMap.id
  else
    let hk' : Odd (d k) := Nat.not_even_iff_odd.mp hk
    let b : Module.Basis OddIdx[d] ℂ (OddIdx[d] →₀ ℂ) :=
      Finsupp.basisSingleOne (R := ℂ)
    TensorProduct.map LinearMap.id
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (OddIdx[d] →₀ ℂ)))
        (b.coord ⟨k, hk'⟩))

/-- The explicit left bulk derivative on the raw cone-and-bulk algebra. -/
noncomputable def rawConeBulkDerivative (S : Type) [CommRing S] [Algebra ℂ S]
    (C : Type) [AddCommMonoid C] (d : Pos → ℕ) (k : Pos) :
    Raw[S, C, d] →ₗ[ℂ] Raw[S, C, d] :=
  TensorProduct.map LinearMap.id (bulkSuperPDerivative d k)

/-- The raw cone-bulk derivative is the identity on the cone factor and the explicit bulk
derivative on the bulk factor. -/
theorem rawConeBulkDerivative_eq_map (S : Type) [CommRing S] [Algebra ℂ S]
    (C : Type) [AddCommMonoid C] (d : Pos → ℕ) (k : Pos) :
    rawConeBulkDerivative S C d k =
      TensorProduct.map LinearMap.id (bulkSuperPDerivative d k) := by
  rw [rawConeBulkDerivative]

/-- The explicit left bulk derivative kills the first tensor factor. -/
theorem rawConeBulkDerivative_kill (S : Type) [CommRing S] [Algebra ℂ S]
    (C : Type) [AddCommMonoid C] (d : Pos → ℕ) (k : Pos)
    (x : S ⊗[ℂ] AddMonoidAlgebra ℂ C) :
    rawConeBulkDerivative S C d k (x ⊗ₜ[ℂ] (1 : BulkPoly[d])) = 0 := by
  classical
  have h1 : bulkSuperPDerivative d k (1 : BulkPoly[d]) = 0 := by
    by_cases hk : Even (d k)
    · rw [bulkSuperPDerivative, dite_eq_left hk]
      rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
      simp
    · rw [bulkSuperPDerivative, dite_eq_right hk]
      dsimp only
      rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
      simp [CliffordAlgebra.contractLeft_one]
  rw [rawConeBulkDerivative, TensorProduct.map_tmul]
  simp only [LinearMap.id_apply]
  rw [h1, TensorProduct.tmul_zero]

/-- The explicit left bulk derivative takes Kronecker values on the bulk generators. -/
theorem rawConeBulkDerivative_gen (S : Type) [CommRing S] [Algebra ℂ S]
    (C : Type) [AddCommMonoid C] (d : Pos → ℕ) (k l : Pos) :
    rawConeBulkDerivative S C d k
        (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d l) =
      if k = l then 1 else 0 := by
  classical
  have hbulk : bulkSuperPDerivative d k (natBulkGenerator ℂ d l) =
      if k = l then 1 else 0 := by
    by_cases hk : Even (d k)
    · rw [bulkSuperPDerivative, dite_eq_left hk]
      by_cases hl : Even (d l)
      · rw [natBulkGenerator_of_even ℂ d l hl, TensorProduct.map_tmul]
        by_cases hkl : k = l
        · subst hkl
          simp [MvPolynomial.pderiv_X, Algebra.TensorProduct.one_def]
        · have hne : (⟨l, hl⟩ : EvenIdx[d]) ≠ (⟨k, hk⟩ : EvenIdx[d]) := by
            intro h
            exact hkl (congrArg Subtype.val h).symm
          simp [MvPolynomial.pderiv_X, hkl, hne]
      · have hlodd : Odd (d l) := Nat.not_even_iff_odd.mp hl
        rw [natBulkGenerator_of_odd ℂ d l hlodd, TensorProduct.map_tmul]
        have hkl : k ≠ l := by
          intro h
          have hk' : Odd (d k) := by simpa only [h] using hlodd
          exact (Nat.not_odd_iff_even.mpr hk) hk'
        simp [hkl]
    · have hkodd : Odd (d k) := Nat.not_even_iff_odd.mp hk
      rw [bulkSuperPDerivative, dite_eq_right hk]
      dsimp only
      let b : Module.Basis OddIdx[d] ℂ (OddIdx[d] →₀ ℂ) :=
        Finsupp.basisSingleOne (R := ℂ)
      by_cases hl : Even (d l)
      · rw [natBulkGenerator_of_even ℂ d l hl, TensorProduct.map_tmul]
        have hkl : k ≠ l := by
          intro h
          exact hk (by simpa only [h] using hl)
        simp [hkl]
      · have hlodd : Odd (d l) := Nat.not_even_iff_odd.mp hl
        rw [natBulkGenerator_of_odd ℂ d l hlodd, TensorProduct.map_tmul]
        rw [CliffordAlgebra.contractLeft_ι]
        have hcoord :
            (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).coord
                (⟨k, hkodd⟩ : OddIdx[d])
              (Finsupp.single (⟨l, hlodd⟩ : OddIdx[d]) 1) =
              if k = l then 1 else 0 := by
          rw [Module.Basis.coord_apply, Finsupp.basisSingleOne_repr]
          simp only [LinearEquiv.refl_apply, Finsupp.single_apply]
          by_cases hkl : k = l
          · subst hkl
            simp
          · have hne : (⟨l, hlodd⟩ : OddIdx[d]) ≠ (⟨k, hkodd⟩ : OddIdx[d]) := by
              intro h
              exact hkl (congrArg Subtype.val h).symm
            simp [hne, hkl]
        rw [hcoord]
        by_cases hkl : k = l
        · subst hkl
          simp [Algebra.TensorProduct.one_def]
        · simp [hkl]
  rw [rawConeBulkDerivative, TensorProduct.map_tmul]
  simp only [LinearMap.id_apply]
  rw [hbulk]
  by_cases hkl : k = l
  · subst hkl
    simp [Algebra.TensorProduct.one_def]
  · simp [hkl]

/-- The explicit left bulk derivative satisfies the parity-twisted product rule. -/
theorem rawConeBulkDerivative_mul (S : Type) [CommRing S] [Algebra ℂ S]
    (C : Type) [AddCommMonoid C] (d : Pos → ℕ) (k : Pos)
    (f g : Raw[S, C, d]) :
    rawConeBulkDerivative S C d k (f * g) =
      rawConeBulkDerivative S C d k f * g +
        (if Odd (d k) then
          TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) f else f) *
          rawConeBulkDerivative S C d k g := by
  classical
  letI : Ring (S ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instRing
  letI : Algebra ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instAlgebra
  letI : Ring (BulkPoly[d]) := Algebra.TensorProduct.instRing
  letI : Algebra ℂ (BulkPoly[d]) := Algebra.TensorProduct.instAlgebra
  letI : Ring (Raw[S, C, d]) := Algebra.TensorProduct.instRing
  letI : Algebra ℂ (Raw[S, C, d]) := Algebra.TensorProduct.instAlgebra
  have hbulk_mul : ∀ b1 b2 : BulkPoly[d],
      bulkSuperPDerivative d k (b1 * b2) =
        bulkSuperPDerivative d k b1 * b2 +
          (if Odd (d k) then natBulkSuperParityMap ℂ d b1 else b1) *
            bulkSuperPDerivative d k b2 := by
    intro b1 b2
    by_cases hk : Even (d k)
    · have hno : ¬ Odd (d k) := by
        intro ho
        obtain ⟨a, ha⟩ := hk
        obtain ⟨b, hb⟩ := ho
        omega
      rw [ite_eq_right hno]
      rw [bulkSuperPDerivative, dite_eq_left hk]
      induction b1 using TensorProduct.inductionOn generalizing b2 with
      | add x y hx hy =>
          simp only [add_mul, map_add]
          rw [hx b2, hy b2]
          abel
      | tmul x y =>
          induction b2 using TensorProduct.inductionOn with
          | add u v hu hv =>
              simp only [mul_add, map_add]
              rw [hu, hv]
              abel
          | tmul u v =>
              simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
                LinearMap.id_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_mul,
                TensorProduct.add_tmul]
    · have ho : Odd (d k) := Nat.not_even_iff_odd.mp hk
      rw [ite_eq_left ho]
      rw [bulkSuperPDerivative, dite_eq_right hk]
      dsimp only
      induction b1 using TensorProduct.inductionOn generalizing b2 with
      | add x y hx hy =>
          simp only [add_mul, map_add]
          rw [hx b2, hy b2]
          abel
      | tmul x y =>
          induction b2 using TensorProduct.inductionOn with
          | add u v hu hv =>
              simp only [mul_add, map_add]
              rw [hu, hv]
              abel
          | tmul u v =>
              simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
                LinearMap.id_apply, CliffordAlgebra.contractLeft_mul,
                natBulkSuperParityMap_tmul, TensorProduct.tmul_add]
  induction f using TensorProduct.inductionOn with
  | add f1 f2 ih1 ih2 =>
      simp only [add_mul, map_add, ih1, ih2]
      split_ifs with hodd
      · simp only [map_add, add_mul]
        abel
      · simp only [add_mul]
        abel
  | tmul a b =>
      induction g using TensorProduct.inductionOn with
      | add g1 g2 ih1 ih2 =>
          simp only [mul_add, map_add, ih1, ih2]
          split_ifs with hodd
          · abel
          · abel
      | tmul c e =>
          simp only [rawConeBulkDerivative, Algebra.TensorProduct.tmul_mul_tmul,
            TensorProduct.map_tmul, LinearMap.id_apply, hbulk_mul]
          split_ifs with hodd
          · simp only [Algebra.TensorProduct.tmul_mul_tmul, natBulkSuperParityMap_tmul,
              TensorProduct.tmul_add]
          · simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add]

/-- Extracting a bulk index from an exponent and re-encoding it via `enum.symm` recovers the
exponent when all odd coordinates are at most one. -/
theorem reconstruct_idx {J : Type*} [LinearOrder J] (enum : J ≃ Pos) (d : Pos → ℕ)
    (m : J →₀ ℕ) (hm : ∀ j, Odd (d (enum j)) → m j ≤ 1) :
    let n : Pos →₀ ℕ := Finsupp.domCongr enum m
    (n.subtypeDomain (fun a => Even (d a))).sum
        (fun a k => Finsupp.single (enum.symm a.val) k) +
      ∑ a ∈ n.support.subtype (fun a => Odd (d a)),
        Finsupp.single (enum.symm a.val) 1 = m := by
  classical
  let n : Pos →₀ ℕ := Finsupp.domCongr enum m
  let ν : BulkIndex[d] :=
    (n.subtypeDomain (fun a => Even (d a)),
      n.support.subtype (fun a => Odd (d a)))
  change ν.1.sum (fun a k => Finsupp.single (enum.symm a.val) k) +
      ∑ a ∈ ν.2, Finsupp.single (enum.symm a.val) 1 = m
  apply Finsupp.ext
  intro j
  rcases Nat.even_or_odd (d (enum j)) with he | ho
  · have h := enumerationExponent_apply_even (I := Pos) (J := J) (d := d)
      (e := enum.symm) ν (⟨enum j, he⟩ : {a : Pos // Even (d a)})
    simp only [Equiv.symm_apply_apply] at h
    rw [h]
    have hν : ν.1 ⟨enum j, he⟩ = m j := by
      simp [ν, n, Finsupp.subtypeDomain_apply, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply]
    exact hν
  · have h := enumerationExponent_apply_odd (I := Pos) (J := J) (d := d)
      (e := enum.symm) ν (⟨enum j, ho⟩ : {a : Pos // Odd (d a)})
    simp only [Equiv.symm_apply_apply] at h
    rw [h]
    have hle := hm j ho
    by_cases hmj : m j = 0
    · simp [ν, n, hmj, Finsupp.mem_support_iff, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply]
    · have hmem : (⟨enum j, ho⟩ : {a : Pos // Odd (d a)}) ∈ ν.2 := by
        simp [ν, n, hmj, Finsupp.mem_support_iff, Finsupp.domCongr_apply,
          Finsupp.equivMapDomain_apply]
      simp only [hmem, ite_true]
      omega

/-- The Koszul sign of an exponent sorted in `J`-order and mapped by `enum` is the Koszul sign
of its odd support sorted in the natural order of the positive integers and mapped back by
`enum.symm`. -/
theorem bulkKoszulSign_sgn_eq {J : Type*} [LinearOrder J] (enum : J ≃ Pos) (d : Pos → ℕ)
    (m : J →₀ ℕ) (hm : ∀ j, Odd (d (enum j)) → m j ≤ 1) (θ : J → ℤ)
    (hθ : ∀ j, θ j = 2 - (d (enum j) : ℤ)) :
    let n : Pos →₀ ℕ := Finsupp.domCongr enum m
    bulkKoszulSign (fun b : Pos => (d b : ℤ))
        (enum ∘ (m.toMultiset.sort (· ≤ ·)).get) =
      bulkKoszulSign θ
        (((n.support.subtype (fun a => Odd (d a))).sort (· ≤ ·)).map
          (fun a => enum.symm a.val)).get := by
  classical
  let n : Pos →₀ ℕ := Finsupp.domCongr enum m
  let ν : BulkIndex[d] :=
    (n.subtypeDomain (fun a => Even (d a)),
      n.support.subtype (fun a => Odd (d a)))
  change bulkKoszulSign (fun b : Pos => (d b : ℤ))
      (enum ∘ (m.toMultiset.sort (· ≤ ·)).get) =
    bulkKoszulSign θ (((ν.2.sort (· ≤ ·)).map (fun a => enum.symm a.val)).get)
  have h := bulkKoszulSign_enum_eq (I := Pos) (J := J) d enum θ hθ ν
  dsimp only at h
  have hrec : (ν.1.sum (fun a k => Finsupp.single (enum.symm a.val) k) +
      ∑ a ∈ ν.2, Finsupp.single (enum.symm a.val) 1) = m := by
    simpa [ν, n] using reconstruct_idx enum d m hm
  rw [hrec] at h
  exact h

/-- The weighted sum of odd labels below `j` in an exponent is the number of odd labels of its
support below `j`, for an exponent with odd coordinates at most one. -/
theorem m_sum_odd_lt_eq_card {J : Type*} [LinearOrder J] (enum : J ≃ Pos) (d : Pos → ℕ)
    (m : J →₀ ℕ) (hm : ∀ j, Odd (d (enum j)) → m j ≤ 1) (j : J) :
    m.sum (fun i n => if i < j ∧ Odd (2 - (d (enum i) : ℤ)) then n else 0) =
      let n : Pos →₀ ℕ := Finsupp.domCongr enum m
      ((n.support.subtype (fun a => Odd (d a))).filter
        (fun a => enum.symm a.val < j)).card := by
  classical
  let n : Pos →₀ ℕ := Finsupp.domCongr enum m
  change m.sum (fun i k => if i < j ∧ Odd (2 - (d (enum i) : ℤ)) then k else 0) =
    ((n.support.subtype (fun a => Odd (d a))).filter
      (fun a => enum.symm a.val < j)).card
  have hodd_sub : ∀ n : ℕ, Odd (2 - (n : ℤ)) ↔ Odd n := by
    intro n
    constructor
    · intro h
      by_contra hn
      have heZ : Even (n : ℤ) :=
        (Int.even_natCast n).mpr (Nat.not_odd_iff_even.mp hn)
      rw [Int.odd_sub] at h
      exact (by decide : ¬ Odd (2 : ℤ)) (h.mpr heZ)
    · intro hn
      rw [Int.odd_sub]
      constructor
      · intro ho
        exact False.elim ((by decide : ¬ Odd (2 : ℤ)) ho)
      · intro heZ
        exact False.elim ((Nat.not_odd_iff_even.mpr ((Int.even_natCast n).mp heZ)) hn)
  have hpar : ∀ i : J, Odd (2 - (d (enum i) : ℤ)) ↔ Odd (d (enum i)) :=
    fun i => hodd_sub (d (enum i))
  have hL : m.sum (fun i k => if i < j ∧ Odd (2 - (d (enum i) : ℤ)) then k else 0) =
      (m.support.filter (fun i => i < j ∧ Odd (d (enum i)))).card := by
    rw [Finset.card_filter]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    by_cases hc : i < j ∧ Odd (d (enum i))
    · have hm1 : m i = 1 := by
        have hle := hm i hc.2
        omega
      have hc' : i < j ∧ Odd (2 - (d (enum i) : ℤ)) :=
        ⟨hc.1, (hpar i).mpr hc.2⟩
      simp [hc, hc', hm1]
    · have hc' : ¬ (i < j ∧ Odd (2 - (d (enum i) : ℤ))) := by
        rwa [hpar i]
      simp [hc, hc']
  have hR : ((n.support.subtype (fun a => Odd (d a))).filter
        (fun a => enum.symm a.val < j)).card =
      (m.support.filter (fun i => i < j ∧ Odd (d (enum i)))).card := by
    classical
    let T : Finset {x : Pos // Odd (d x)} :=
      (n.support.subtype (fun a => Odd (d a))).filter
        (fun a => enum.symm a.val < j)
    let S : Finset J :=
      m.support.filter (fun i => i < j ∧ Odd (d (enum i)))
    change T.card = S.card
    refine Finset.card_bij (fun a _ => enum.symm a.val) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha_sub, ha_lt⟩ := Finset.mem_filter.mp ha
      have hval : a.val ∈ n.support := Finset.mem_subtype.mp ha_sub
      have hmval : m (enum.symm a.val) ≠ 0 := by
        have h1 : n a.val ≠ 0 := Finsupp.mem_support_iff.mp hval
        have h2 : n a.val = m (enum.symm a.val) := by
          simp [n, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
        rwa [h2] at h1
      have hodd : Odd (d (enum (enum.symm a.val))) := by simpa using a.2
      simp only [S, Finset.mem_filter, Finsupp.mem_support_iff, hodd, and_true]
      exact ⟨hmval, ha_lt⟩
    · intro a1 _ a2 _ h
      exact Subtype.ext (enum.symm.injective h)
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_supp, hb_lt, hb_odd⟩
      refine ⟨⟨enum b, hb_odd⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_subtype.mpr ?_
          change enum b ∈ n.support
          rw [Finsupp.mem_support_iff]
          have h2 : n (enum b) = m b := by
            simp [n, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
          rw [h2]
          exact Finsupp.mem_support_iff.mp hb_supp
        · simpa using hb_lt
      · simp
  rw [hL, hR]

/-- Inserting an odd label into a finite set of odd labels changes the Koszul sign of its
sorted image by the parity of the number of labels whose order is reversed. -/
theorem bulkKoszulSign_odd_insert {J : Type*} [LinearOrder J] (enum : J ≃ Pos) (d : Pos → ℕ)
    (θ : J → ℤ) (hθ : ∀ j, θ j = 2 - (d (enum j) : ℤ))
    (s : Finset OddIdx[d]) (k : OddIdx[d]) (hk : k ∉ s) :
    let φ : OddIdx[d] → J := fun a => enum.symm a.val
    (-1 : ℤ) ^ (s.filter (fun a => a < k)).card *
        bulkKoszulSign θ ((s.sort (· ≤ ·)).map φ).get *
        bulkKoszulSign θ (((insert k s).sort (· ≤ ·)).map φ).get =
      (-1 : ℤ) ^ (s.filter (fun a => φ a < φ k)).card := by
  classical
  let φ : OddIdx[d] → J := fun a => enum.symm a.val
  change (-1 : ℤ) ^ (s.filter (fun a => a < k)).card *
      bulkKoszulSign θ ((s.sort (· ≤ ·)).map φ).get *
      bulkKoszulSign θ (((insert k s).sort (· ≤ ·)).map φ).get =
    (-1 : ℤ) ^ (s.filter (fun a => φ a < φ k)).card
  let S : ℤ := bulkKoszulSign θ ((s.sort (· ≤ ·)).map φ).get
  let S' : ℤ := bulkKoszulSign θ (((insert k s).sort (· ≤ ·)).map φ).get
  let A : ℕ := (s.filter (fun a => a < k)).card
  let B : ℕ := (s.filter (fun a => φ a < φ k)).card
  let C : ℕ := (s.filter (fun a => k < a)).card
  let D : ℕ := (s.filter (fun a => φ k < φ a)).card
  change (-1 : ℤ) ^ A * S * S' = (-1 : ℤ) ^ B
  have hφinj : Function.Injective φ := by
    intro a b h
    exact Subtype.ext (enum.symm.injective h)
  have hodd_sub : ∀ n : ℕ, Odd (2 - (n : ℤ)) ↔ Odd n := by
    intro n
    constructor
    · intro h
      by_contra hn
      have heZ : Even (n : ℤ) :=
        (Int.even_natCast n).mpr (Nat.not_odd_iff_even.mp hn)
      rw [Int.odd_sub] at h
      exact (by decide : ¬ Odd (2 : ℤ)) (h.mpr heZ)
    · intro hn
      rw [Int.odd_sub]
      constructor
      · intro ho
        exact False.elim ((by decide : ¬ Odd (2 : ℤ)) ho)
      · intro heZ
        exact False.elim ((Nat.not_odd_iff_even.mpr ((Int.even_natCast n).mp heZ)) hn)
  have hw : ∀ i : OddIdx[d], Odd (θ (φ i)) := by
    intro i
    rw [hθ]
    simp only [φ, Equiv.apply_symm_apply]
    exact (hodd_sub (d i.val)).mpr i.2
  have hdisj : Disjoint s ({k} : Finset OddIdx[d]) := by
    rw [Finset.disjoint_singleton_right]
    exact hk
  have hu : ∀ i : OddIdx[d], i ∈ insert k s ↔
      i ∈ s ∨ i ∈ ({k} : Finset OddIdx[d]) := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_comm
  have hsingle : bulkKoszulSign θ ((({k} : Finset OddIdx[d]).sort (· ≤ ·)).map φ).get = 1 := by
    rw [Finset.sort_singleton]
    change bulkKoszulSign θ (fun _ : Fin 1 => φ k) = 1
    exact bulkKoszulSign_one θ (φ k)
  have hsum1 : (∑ i ∈ s, ∑ j ∈ ({k} : Finset OddIdx[d]), if j < i then 1 else 0) =
      (s.filter (fun a => k < a)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_singleton]
  have hsum2 : (∑ i ∈ s, ∑ j ∈ ({k} : Finset OddIdx[d]), if φ j < φ i then 1 else 0) =
      (s.filter (fun a => φ k < φ a)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_singleton]
  have hsort := bulkKoszulSign_sort_union θ φ hφinj s {k} (insert k s) hdisj hu hw
  rw [hsum1, hsum2, hsingle, mul_one] at hsort
  change S' * (-1 : ℤ) ^ C = S * (-1 : ℤ) ^ D at hsort
  have hsq : S * S = 1 := by
    dsimp only [S]
    exact HodgeAtoms.QRR.bulkKoszulSign_mul_self θ ((s.sort (· ≤ ·)).map φ).get
  have hS' : S' = S * (-1 : ℤ) ^ D * (-1 : ℤ) ^ C := by
    have hpC : ((-1 : ℤ) ^ C) * (-1 : ℤ) ^ C = 1 := by
      rw [← pow_add]
      have h2C : C + C = 2 * C := by omega
      rw [h2C, pow_mul]
      norm_num
    calc S' = S' * 1 := by ring
      _ = S' * (((-1 : ℤ) ^ C) * (-1 : ℤ) ^ C) := by rw [hpC]
      _ = (S' * (-1 : ℤ) ^ C) * (-1 : ℤ) ^ C := by ring
      _ = (S * (-1 : ℤ) ^ D) * (-1 : ℤ) ^ C := by rw [hsort]
      _ = S * (-1 : ℤ) ^ D * (-1 : ℤ) ^ C := by ring
  have hrel : S * S' = (-1 : ℤ) ^ (C + D) := by
    rw [hS']
    have hre : S * (S * (-1 : ℤ) ^ D * (-1 : ℤ) ^ C) =
        (S * S) * ((-1 : ℤ) ^ D * (-1 : ℤ) ^ C) := by ring
    rw [hre, hsq, one_mul, ← pow_add, add_comm]
  have hAC : A + C = s.card := by
    dsimp only [A, C]
    have hCeq : s.filter (fun a => k < a) = s.filter (fun a => ¬ a < k) := by
      refine Finset.filter_congr fun a ha => ?_
      have hne : a ≠ k := fun h => hk (h ▸ ha)
      constructor
      · intro h h'
        exact lt_asymm h h'
      · intro h
        exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    rw [hCeq]
    exact Finset.card_filter_add_card_filter_not (s := s) (p := fun a => a < k)
  have hBD : B + D = s.card := by
    dsimp only [B, D]
    have hDeq : s.filter (fun a => φ k < φ a) = s.filter (fun a => ¬ φ a < φ k) := by
      refine Finset.filter_congr fun a ha => ?_
      have hne : φ a ≠ φ k := fun h => hk (hφinj h ▸ ha)
      constructor
      · intro h h'
        exact lt_asymm h h'
      · intro h
        exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    rw [hDeq]
    exact Finset.card_filter_add_card_filter_not (s := s) (p := fun a => φ a < φ k)
  rw [mul_assoc ((-1 : ℤ) ^ A) S S', hrel, ← pow_add]
  have hexp : A + (C + D) = B + 2 * D := by omega
  rw [hexp, pow_add]
  have h2D : (-1 : ℤ) ^ (2 * D) = 1 := by
    rw [pow_mul]
    norm_num
  rw [h2D, mul_one]

/-- The representation of the explicit bulk derivative of a basis monomial at another basis
monomial in an even coordinate. -/
theorem bulkBasis_repr_bulkSuperPDerivative_even (d : Pos → ℕ) (k : Pos) (hk : Even (d k))
    (mb mb' : BulkIndex[d]) :
    BulkBasis[d].repr (bulkSuperPDerivative d k (BulkBasis[d] mb')) mb =
      if mb.2 = mb'.2 ∧ mb.1 = mb'.1 - Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1
      then (mb'.1 ⟨k, hk⟩ : ℂ) else 0 := by
  classical
  rcases mb with ⟨e, S⟩
  rcases mb' with ⟨e', S'⟩
  change BulkBasis[d].repr (bulkSuperPDerivative d k (BulkBasis[d] (e', S'))) (e, S) =
    if S = S' ∧ e = e' - Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1
    then (e' ⟨k, hk⟩ : ℂ) else 0
  rw [bulkSuperPDerivative, dite_eq_left hk]
  change BulkBasis[d].repr
    (TensorProduct.map
      ((MvPolynomial.pderiv (R := ℂ) (⟨k, hk⟩ : EvenIdx[d])) :
        MvPolynomial EvenIdx[d] ℂ →ₗ[ℂ] MvPolynomial EvenIdx[d] ℂ) LinearMap.id
      (BulkBasis[d] (e', S'))) (e, S) =
    if S = S' ∧ e = e' - Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1
    then (e' ⟨k, hk⟩ : ℂ) else 0
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    Module.Basis.tensorProduct_repr_tmul_apply]
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  rw [MvPolynomial.basisMonomials_repr_apply]
  simp only [MvPolynomial.coe_basisMonomials, Derivation.coeFn_coe]
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
  by_cases hS : S = S'
  · subst hS
    by_cases he : e = e' - Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1
    · subst he
      simp
    · have hne : ¬ e' - Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1 = e :=
        fun h => he h.symm
      simp [he, hne]
  · have hSne' : ¬ S' = S := fun h => hS h.symm
    simp [hS, hSne']

/-- The representation of the explicit bulk derivative of a basis monomial at another basis
monomial in an odd coordinate. -/
theorem bulkBasis_repr_bulkSuperPDerivative_odd (d : Pos → ℕ) (k : Pos) (hk : Odd (d k))
    (mb mb' : BulkIndex[d]) :
    BulkBasis[d].repr (bulkSuperPDerivative d k (BulkBasis[d] mb')) mb =
      if mb.1 = mb'.1 ∧
        mb.2 = @Finset.erase (OddIdx[d]) (LinearOrder.toDecidableEq) mb'.2
          (⟨k, hk⟩ : OddIdx[d]) ∧
        (⟨k, hk⟩ : OddIdx[d]) ∈ mb'.2
      then
        (-1 : ℂ) ^ (mb'.2.filter (fun a => a < (⟨k, hk⟩ : OddIdx[d]))).card
      else 0 := by
  rcases mb with ⟨e, S⟩
  rcases mb' with ⟨e', S'⟩
  let A : Finset OddIdx[d] :=
    @Finset.erase (OddIdx[d]) (LinearOrder.toDecidableEq) S' (⟨k, hk⟩ : OddIdx[d])
  change BulkBasis[d].repr (bulkSuperPDerivative d k (BulkBasis[d] (e', S'))) (e, S) =
    if e = e' ∧ S = A ∧ (⟨k, hk⟩ : OddIdx[d]) ∈ S'
    then (-1 : ℂ) ^ (S'.filter (fun a => a < (⟨k, hk⟩ : OddIdx[d]))).card
    else 0
  classical
  have hne : ¬ Even (d k) := Nat.not_even_iff_odd.mpr hk
  rw [bulkSuperPDerivative, dite_eq_right hne]
  dsimp only
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    Module.Basis.tensorProduct_repr_tmul_apply]
  rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) (⟨k, hk⟩ : OddIdx[d]) S']
  by_cases hi : (⟨k, hk⟩ : OddIdx[d]) ∈ S'
  · rw [ite_eq_left hi]
    rw [map_zsmul_unit]
    rw [Finsupp.smul_apply]
    have hu_cast : ∀ (u : ℤˣ) (z : ℂ), u • z = (((u : ℤ) : ℂ)) • z := by
      intro u z
      rw [Units.smul_def]
      exact (Int.cast_smul_eq_zsmul (R := ℂ) (u : ℤ) z).symm
    rw [hu_cast]
    simp only [Module.Basis.repr_self]
    rw [show ((((TauCeti.ExteriorAlgebra.basisEraseSign
          (⟨k, hk⟩ : OddIdx[d]) S' : ℤˣ) : ℤ) : ℂ)) =
        (-1 : ℂ) ^ (S'.filter (fun a => a < (⟨k, hk⟩ : OddIdx[d]))).card by
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
      norm_num [Units.val_pow_eq_pow_val]]
    by_cases he : e = e'
    · rw [show e' = e from he.symm, Finsupp.single_eq_same]
      by_cases hS : S = A
      · have hA : A = S := hS.symm
        dsimp only [A] at hA ⊢
        simp only [hA]
        rw [Finsupp.single_eq_same]
        simp [he, hi]
      · have hAn : A ≠ S := fun h => hS h.symm
        have hSn : ¬ S = A := hS
        dsimp only [A] at hSn ⊢
        rw [Finsupp.single_eq_of_ne hSn]
        have hcond : ¬ (e = e ∧ S = A ∧ (⟨k, hk⟩ : OddIdx[d]) ∈ S') :=
          fun hc => hS hc.2.1
        dsimp only [A] at hcond
        rw [ite_eq_right hcond]
        simp
    · have hcond : ¬ (e = e' ∧ S = A ∧ (⟨k, hk⟩ : OddIdx[d]) ∈ S') :=
        fun hc => he hc.1
      rw [Finsupp.single_eq_of_ne he, ite_eq_right hcond]
      simp
  · rw [ite_eq_right hi]
    simp [hi]

/-- The cone-tensor coefficient of the explicit raw bulk derivative on a pure basis tensor. -/
theorem coneTensorCoefficient_bulkSuperPDerivative_basis
    {S : Type} [CommRing S] [Algebra ℂ S] {C : Type} [AddCommMonoid C] [DecidableEq C]
    (d : Pos → ℕ) (k : Pos) (c c' : C) (s : S) (mb mb' : BulkIndex[d]) :
    coneTensorCoefficient (R := ℂ) (S := S) (M := C) d c mb
        (((s ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ]
          bulkSuperPDerivative d k (BulkBasis[d] mb'))) =
      (BulkBasis[d].repr (bulkSuperPDerivative d k (BulkBasis[d] mb')) mb) •
        (if c' = c then s else 0) := by
  rw [coneTensorCoefficient_tmul]
  by_cases h : c' = c
  · subst h
    simp
  · simp [h]

end HodgeAtoms
