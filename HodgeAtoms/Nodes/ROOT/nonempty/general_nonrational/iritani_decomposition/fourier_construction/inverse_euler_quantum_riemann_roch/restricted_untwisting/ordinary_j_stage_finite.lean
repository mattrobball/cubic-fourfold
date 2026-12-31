module

public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyBasis
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyDegree
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

public section

open scoped TensorProduct DirectSum Classical

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

/-- Shorthand for the odd-variable subtype of the bulk variables. -/
abbrev oddVar (degx : J → ℤ) := {j : J // Odd (degx j)}

/-- Shorthand for the even-variable subtype of the bulk variables. -/
abbrev evenVar (degx : J → ℤ) := {j : J // Even (degx j)}

omit [LinearOrder J] in
theorem polyMonomial_self_mem_filtration (n : ℕ) :
    polyMonomial Γ degx (n + 1) 0 ∈ filtration ω degx pos n := by
  have hgen : polyMonomial Γ degx (n + 1) 0 ∈ filtrationGenerators ω degx pos (n + 1) := Or.inl rfl
  show _ ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)))
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hgen)

omit [LinearOrder J] in
theorem polyMonomial_mem_filtration_of_energy_le (n : ℕ) {d : Γ}
    (h : ((n + 1 : ℕ) : ℝ) ≤ ω d) :
    polyMonomial Γ degx 0 d ∈ filtration ω degx pos n := by
  have hgen : polyMonomial Γ degx 0 d ∈ filtrationGenerators ω degx pos (n + 1) :=
    Or.inr (Or.inl ⟨d, h, rfl⟩)
  show _ ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)))
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hgen)

omit [LinearOrder J] in
theorem polyVar_mem_filtration_of_le (n : ℕ) {j : J} (h : n + 1 ≤ pos j) :
    polyVar Γ degx j ∈ filtration ω degx pos n := by
  have hgen : polyVar Γ degx j ∈ filtrationGenerators ω degx pos (n + 1) :=
    Or.inr (Or.inr (Or.inr ⟨j, h, rfl⟩))
  show _ ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)))
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hgen)

omit [LinearOrder J] in
theorem polyVarProd_mem_filtration_of_le (n : ℕ) {ℓ : List J}
    (hℓlen : n + 1 ≤ ℓ.length) (hℓpos : ∀ j ∈ ℓ, pos j < n + 1) :
    (ℓ.map (polyVar Γ degx)).prod ∈ filtration ω degx pos n := by
  have hgen : (ℓ.map (polyVar Γ degx)).prod ∈ filtrationGenerators ω degx pos (n + 1) :=
    Or.inr (Or.inr (Or.inl ⟨ℓ, hℓlen, hℓpos, rfl⟩))
  show _ ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)))
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hgen)

omit [LinearOrder J] in
theorem mul_mem_filtration_left (n : ℕ) {x : Poly Γ degx} (hx : x ∈ filtration ω degx pos n)
    (r : Poly Γ degx) : r * x ∈ filtration ω degx pos n := by
  change x ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1))) at hx
  change r * x ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)))
  exact TwoSidedIdeal.mem_asIdeal.mpr
    (TwoSidedIdeal.mul_mem_left _ r x (TwoSidedIdeal.mem_asIdeal.mp hx))

omit [LinearOrder J] in
theorem mul_mem_filtration_right (n : ℕ) {x : Poly Γ degx} (hx : x ∈ filtration ω degx pos n)
    (r : Poly Γ degx) : x * r ∈ filtration ω degx pos n := by
  change x ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1))) at hx
  change x * r ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)))
  exact TwoSidedIdeal.mem_asIdeal.mpr
    (TwoSidedIdeal.mul_mem_right _ x r (TwoSidedIdeal.mem_asIdeal.mp hx))

/-- Every basis monomial of `P` is the product, in tensor-factor order, of its `λ⁻¹, Q` part, its
even-variable part and its odd-variable part. -/
theorem polyBasis_eq_three_factors (i : PolyIndex Γ degx) :
    polyBasis Γ degx i =
      ((AddMonoidAlgebra.single i.1 (1 : ℂ) : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        ((1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ (oddVar degx →₀ ℂ)))) *
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        (MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ i.2.1 ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ (oddVar degx →₀ ℂ)))) *
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        ((1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra i.2.2)) := by
  have h1 : polyBasis Γ degx i =
      ((AddMonoidAlgebra.basis (ℕ × Γ) ℂ i.1 ⊗ₜ[ℂ]
        (MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ i.2.1 ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra i.2.2) :
            Poly Γ degx)) := polyBasis_apply degx i
  rw [h1]
  change
    (AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ]
      (MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ i.2.1 ⊗ₜ[ℂ]
        (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra i.2.2) :
        AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) = _
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]


section MonomialSplit

/-- The list of even variables of an even exponent vector, with multiplicities. -/
noncomputable def evenExpList (e : {j : J // Even (degx j)} →₀ ℕ) :
    List {j : J // Even (degx j)} :=
  e.support.toList.flatMap (fun j => List.replicate (e j) j)

theorem prod_X_pow_replicate_flatMap (l : List {j : J // Even (degx j)})
    (m : {j : J // Even (degx j)} → ℕ) :
    ((l.flatMap (fun j => List.replicate (m j) j)).map
        (fun j => (MvPolynomial.X j : MvPolynomial {j : J // Even (degx j)} ℂ))).prod =
      (l.map (fun j => (MvPolynomial.X j) ^ m j)).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, List.map_replicate, List.prod_replicate, ih]

theorem prod_X_eq_monomial (e : {j : J // Even (degx j)} →₀ ℕ) :
    ((evenExpList degx e).map
        (fun j => (MvPolynomial.X j : MvPolynomial {j : J // Even (degx j)} ℂ))).prod =
      MvPolynomial.monomial e (1 : ℂ) := by
  unfold evenExpList
  rw [prod_X_pow_replicate_flatMap degx, Finset.prod_map_toList]
  exact MvPolynomial.prod_X_pow_eq_monomial

theorem polyVar_even_tmul (j : J) (h : Even (degx j)) :
    polyVar Γ degx j =
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        (MvPolynomial.X ⟨j, h⟩ ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ (oddVar degx →₀ ℂ))) : Poly Γ degx) := by
  rw [polyVar_eq]
  simp only [HodgeAtoms.bulkGenerator, dif_pos h]
  rfl

theorem polyVar_odd_tmul (j : J) (h : Odd (degx j)) :
    polyVar Γ degx j =
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        ((1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single ⟨j, h⟩ (1 : ℂ))) : Poly Γ degx) := by
  rw [polyVar_eq]
  simp only [HodgeAtoms.bulkGenerator, dif_neg (Int.not_even_iff_odd.mpr h)]
  rfl

theorem prod_polyVar_even_eq (l : List {j : J // Even (degx j)}) :
    (l.map (fun j => polyVar Γ degx j.1)).prod =
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        ((l.map (fun j => (MvPolynomial.X j : MvPolynomial {j : J // Even (degx j)} ℂ))).prod ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ (oddVar degx →₀ ℂ))) : Poly Γ degx) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      polyVar_even_tmul degx j.1 j.2, ih]
    show ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
          (MvPolynomial.X ⟨j.1, j.2⟩ ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (oddVar degx →₀ ℂ))) :
            Poly Γ degx) *
        ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
          ((l.map (fun j => (MvPolynomial.X j :
            MvPolynomial {j : J // Even (degx j)} ℂ))).prod ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ (oddVar degx →₀ ℂ))) : Poly Γ degx) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_mul, mul_one]

theorem prod_polyVar_odd_eq (l : List (oddVar degx)) :
    (l.map (fun j => polyVar Γ degx j.1)).prod =
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        ((1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
          ((l.map (fun j =>
            ExteriorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ)))).prod)) : Poly Γ degx) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      polyVar_odd_tmul degx j.1 j.2, ih]
    show ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
          ((1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
            ExteriorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ))) : Poly Γ degx) *
        ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
          ((1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
            ((l.map (fun j =>
              ExteriorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ)))).prod)) : Poly Γ degx) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_mul, mul_one]

theorem exteriorAlgebra_basisSingleOne_ofCard {n : ℕ} (s' : Set.powersetCard (oddVar degx) n) :
    (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra s'.1 =
      ((s'.1.sort).map
        (fun f => ExteriorAlgebra.ι ℂ (Finsupp.single f (1 : ℂ)))).prod := by
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  show ExteriorAlgebra.ιMulti ℂ n
      (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx) ∘
        Finset.orderEmbOfFin s'.1 s'.prop) = _
  rw [Finsupp.coe_basisSingleOne, Function.comp_def, ExteriorAlgebra.ιMulti_apply,
    List.ofFn_eq_map, ← Finset.listMap_orderEmbOfFin_finRange s'.1 s'.prop, List.map_map]
  congr 1

theorem exteriorAlgebra_basisSingleOne_eq (s : Finset (oddVar degx)) :
    (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra s =
      ((s.sort).map
        (fun f => ExteriorAlgebra.ι ℂ (Finsupp.single f (1 : ℂ)))).prod :=
  exteriorAlgebra_basisSingleOne_ofCard degx
    (Set.powersetCard.ofCard (rfl : s.card = s.card))

theorem polyVar_evenExpList_prod (e : {j : J // Even (degx j)} →₀ ℕ) :
    ((evenExpList degx e).map (fun j => polyVar Γ degx j.1)).prod =
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        (MvPolynomial.monomial e (1 : ℂ) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ (oddVar degx →₀ ℂ))) : Poly Γ degx) := by
  rw [prod_polyVar_even_eq degx, prod_X_eq_monomial degx]

theorem polyVar_oddSort_prod (s : Finset (oddVar degx)) :
    ((s.sort (· ≤ ·)).map (fun f => polyVar Γ degx f.1)).prod =
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        ((1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra s) : Poly Γ degx) := by
  rw [prod_polyVar_odd_eq degx, exteriorAlgebra_basisSingleOne_eq degx]

/-- The full variable product of a basis monomial, in even-then-odd order. -/
noncomputable def varList (i : PolyIndex Γ degx) : List J :=
  (evenExpList degx i.2.1).map (·.1) ++ (i.2.2.sort (· ≤ ·)).map (·.1)

/-- A basis monomial times the product of its even-then-odd variables is the raw tensor
product of its `λ⁻¹, Q` part and its variable part. -/
theorem polyRaw_mul_varprod (a : ℕ × Γ) (m : {j : J // Even (degx j)} →₀ ℕ)
    (e : Finset {j : J // Odd (degx j)}) :
    (((AddMonoidAlgebra.single a (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx)) : Poly Γ degx) *
      ((((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
          ((MvPolynomial.monomial m) 1 ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ)))) : Poly Γ degx) *
        (((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
          (1 ⊗ₜ[ℂ] (Finsupp.basisSingleOne (R := ℂ)
            (ι := {j : J // Odd (degx j)})).ExteriorAlgebra e)) : Poly Γ degx))) =
      (((AddMonoidAlgebra.single a (1 : ℂ) ⊗ₜ[ℂ]
        (((MvPolynomial.monomial m) 1) ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ)
            (ι := {j : J // Odd (degx j)})).ExteriorAlgebra e)) : Poly Γ degx)) := by
  rw [show (1 : BulkSuperPolynomialAlgebra ℂ degx) =
      ((1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ))) from by
    rw [Algebra.TensorProduct.one_def]]
  rw [show (1 : AddMonoidAlgebra ℂ (ℕ × Γ)) = AddMonoidAlgebra.single 0 (1 : ℂ) from by
    rw [AddMonoidAlgebra.one_def]]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
    mul_one, one_mul, add_zero]

/-- The basis tensor of a basis monomial equals the tensor with the monomial and variable
factor written as single-monomial and basis elements. -/
theorem polyBasis_tensor_eq (i : PolyIndex Γ degx) :
    (((AddMonoidAlgebra.basis (ℕ × Γ) ℂ i.1 ⊗ₜ[ℂ]
      (MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ i.2.1 ⊗ₜ[ℂ]
        (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra i.2.2)) :
          Poly Γ degx)) =
    (((AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ]
      (((MvPolynomial.monomial i.2.1) 1) ⊗ₜ[ℂ]
        (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra i.2.2)) :
          Poly Γ degx)) := by
  rw [MvPolynomial.coe_basisMonomials, AddMonoidAlgebra.basis_apply]

/-- A basis monomial is its `λ⁻¹, Q` part times the product of its variables. -/
theorem polyBasis_eq_prod (i : PolyIndex Γ degx) :
    polyBasis Γ degx i =
      polyMonomial Γ degx i.1.1 i.1.2 *
        ((varList degx i).map (fun j => polyVar Γ degx j)).prod := by
  have h1 : polyBasis Γ degx i =
      ((AddMonoidAlgebra.basis (ℕ × Γ) ℂ i.1 ⊗ₜ[ℂ]
        (MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ i.2.1 ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar degx)).ExteriorAlgebra i.2.2) :
            Poly Γ degx)) := polyBasis_apply degx i
  unfold varList
  rw [h1, List.map_append, List.prod_append]
  simp only [List.map_map, Function.comp_def]
  rw [polyVar_evenExpList_prod, polyVar_oddSort_prod]
  have hbase := polyBasis_tensor_eq (Γ := Γ) (degx := degx) i
  have hraw := polyRaw_mul_varprod (Γ := Γ) (degx := degx) i.1 i.2.1 i.2.2
  have hpm : polyMonomial Γ degx i.1.1 i.1.2 =
      ((AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx)) : Poly Γ degx) := rfl
  refine hbase.trans ?_
  rw [← hraw]
  rw [← hpm]
  rfl
/-- Allowed basis monomials at stage `n` (with `N = n + 1`): `λ`-power below `N`, energy below
`N`, variables with index below `N`, and even exponents below `N`. -/
def stageAllowedIndex (ω : Γ → ℝ) (pos : J → ℕ) (Dn : Finset Γ) (N : ℕ)
    (degx : J → ℤ) (i : PolyIndex Γ degx) : Prop :=
  i.1.1 < N ∧ i.1.2 ∈ Dn ∧
    (∀ j : {j : J // Even (degx j)}, i.2.1 j ≠ 0 → pos j.1 < N) ∧
    (∀ j ∈ i.2.2, pos j.1 < N) ∧
    (∀ j : {j : J // Even (degx j)}, i.2.1 j < N)

/-- A variable product containing a variable with index at least `N` lies in the stage ideal. -/
theorem polyVarProd_mem_filtration_of_mem (n : ℕ) {l : List J} {j : J}
    (hjl : j ∈ l) (hpos : n + 1 ≤ pos j) :
    (l.map (polyVar Γ degx)).prod ∈ filtration ω degx pos n := by
  induction l with
  | nil => simp at hjl
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hjl with rfl | hmem
    · exact Ideal.mul_mem_right _ _ (polyVar_mem_filtration_of_le (ω := ω) (degx := degx) (pos := pos) (n := n) hpos)
    · exact Ideal.mul_mem_left _ _ (ih hmem)

/-- The length of the list of even variables with multiplicities is the total even exponent. -/
theorem evenExpList_length (e : {j : J // Even (degx j)} →₀ ℕ) :
    (evenExpList degx e).length = e.sum (fun _ n => n) := by
  classical
  unfold evenExpList
  rw [List.length_flatMap]
  simp only [List.length_replicate, List.map_map, Function.comp_def]
  rw [Finsupp.sum]
  simp [Finset.sum_attach]

/-- The stage `P / I_(n+1)` is finite-dimensional. -/
theorem stage_moduleFinite (n : ℕ) (Dn : Finset Γ)
    (hDn : ∀ d, d ∈ Dn ↔ ω d < (n + 1 : ℝ))
    (hVfin : Set.Finite {j : J | pos j < n + 1}) :
    Module.Finite ℂ (Stage ω degx pos n) := by
  classical
  let N := n + 1
  let V := {j : J // pos j < N}
  haveI : Fintype V := hVfin.fintype
  let EV := {j : V // Even (degx j.1)}
  let OV := {j : V // Odd (degx j.1)}
  haveI : Fintype EV := Fintype.ofFinite EV
  haveI : Fintype OV := Fintype.ofFinite OV
  let Allowed := stageAllowedIndex ω pos Dn N degx
  let T := {i : PolyIndex Γ degx // Allowed i}
  let Target := (Fin N × {d : Γ // d ∈ Dn}) × ((EV → Fin N) × (OV → Bool))
  let enc : T → Target := fun x =>
    let i := x.1
    let ha := x.2.1
    let hd := x.2.2.1
    let hmN := x.2.2.2.2.2
    ( (⟨i.1.1, ha⟩, ⟨i.1.2, hd⟩),
      ( (fun j : EV => ⟨i.2.1 ⟨j.1.1, j.2⟩, hmN ⟨j.1.1, j.2⟩⟩),
        (fun j : OV => decide (⟨j.1.1, j.2⟩ ∈ i.2.2)) ) )
  have henc : Function.Injective enc := by
    intro x y hxy
    have h1 := congrArg (fun p : Target => p.1.1) hxy
    have h2s := congrArg (fun p : Target => p.1.2) hxy
    have h3 := congrArg (fun p : Target => p.2.1) hxy
    have h4 := congrArg (fun p : Target => p.2.2) hxy
    have ha : x.1.1.1 = y.1.1.1 := congrArg (fun z : Fin N => (z : ℕ)) h1
    have hd : x.1.1.2 = y.1.1.2 := congrArg Subtype.val h2s
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · exact ha
      · exact hd
    · apply Prod.ext
      · apply Finsupp.ext
        intro j
        by_cases hj : pos j.1 < N
        · let jV : V := ⟨j.1, hj⟩
          let jE : EV := ⟨jV, j.2⟩
          have h := congrFun h3 jE
          have hval := congrArg (fun z : Fin N => (z : ℕ)) h
          simpa [enc, jE, jV] using hval
        · have hx0 : x.1.2.1 j = 0 := by
            by_contra hne
            exact hj (x.2.2.2.1 j hne)
          have hy0 : y.1.2.1 j = 0 := by
            by_contra hne
            exact hj (y.2.2.2.1 j hne)
          rw [hx0, hy0]
      · apply Finset.ext
        intro j
        by_cases hxj : j ∈ x.1.2.2
        · have hjN : pos j.1 < N := x.2.2.2.2.1 j hxj
          let jV : V := ⟨j.1, hjN⟩
          let jO : OV := ⟨jV, j.2⟩
          have h := congrFun h4 jO
          dsimp only [enc] at h
          have hxdec : decide (⟨jO.1.1, jO.2⟩ ∈ x.1.2.2) = true := by
            simpa [jO, jV, hxj]
          rw [hxdec] at h
          have hyj : j ∈ y.1.2.2 := by
            have := (decide_eq_true_iff.mp h.symm)
            simpa [jO, jV] using this
          simp [hxj, hyj]
        · have hyj : j ∉ y.1.2.2 := by
            intro hy
            have hjN : pos j.1 < N := y.2.2.2.2.1 j hy
            let jV : V := ⟨j.1, hjN⟩
            let jO : OV := ⟨jV, j.2⟩
            have h := congrFun h4 jO
            dsimp only [enc] at h
            have hxdec : decide (⟨jO.1.1, jO.2⟩ ∈ x.1.2.2) = false := by
              simp [jO, jV, hxj]
            rw [hxdec] at h
            have hydec : decide (⟨jO.1.1, jO.2⟩ ∈ y.1.2.2) = false := h.symm
            have hyt : decide (⟨jO.1.1, jO.2⟩ ∈ y.1.2.2) = true := by
              simpa [jO, jV] using hy
            rw [hyt] at hydec
            exact Bool.noConfusion hydec
          simp [hxj, hyj]
  haveI : Fintype T := by
    haveI : Finite T := Finite.of_injective enc henc
    exact Fintype.ofFinite T
  let allowedFinset : Finset (PolyIndex Γ degx) :=
    Finset.univ.image (fun x : T => x.1)
  have hallowed : ∀ i, i ∈ allowedFinset ↔ Allowed i := by
    intro i
    simp [allowedFinset, T, Allowed]
  have hnotallowed_mem : ∀ i : PolyIndex Γ degx, ¬ Allowed i →
      polyBasis Γ degx i ∈ filtration ω degx pos n := by
    intro i hnot
    rw [polyBasis_eq_prod]
    let prodVar : Poly Γ degx :=
      ((varList degx i).map (fun j => polyVar Γ degx j)).prod
    by_cases ha : i.1.1 < N
    · by_cases hd : i.1.2 ∈ Dn
      · by_cases hmv : ∀ j : {j : J // Even (degx j)}, i.2.1 j ≠ 0 → pos j.1 < N
        · by_cases hsv : ∀ j ∈ i.2.2, pos j.1 < N
          · -- must be an even exponent at least N
            have hmN : ¬ ∀ j : {j : J // Even (degx j)}, i.2.1 j < N := by
              intro hmN
              exact hnot ⟨ha, hd, hmv, hsv, hmN⟩
            push_neg at hmN
            obtain ⟨j, hj⟩ := hmN
            have hjpos : pos j.1 < N := hmv j (by omega)
            have hlen : N ≤ (varList degx i).length := by
              unfold varList
              rw [List.length_append]
              simp only [List.length_map]
              have hlen_even : N ≤ (evenExpList degx i.2.1).length := by
                rw [evenExpList_length]
                have hcoeffpos : 0 < i.2.1 j := by omega
                have hmem : j ∈ i.2.1.support := Finsupp.mem_support_iff.mpr (by omega)
                rw [Finsupp.sum]
                have hle : i.2.1 j ≤ ∑ x ∈ i.2.1.support, i.2.1 x := by
                  refine Finset.single_le_sum (f := fun x => i.2.1 x) (fun _ _ => Nat.zero_le _) hmem
                omega
              exact le_trans hlen_even (Nat.le_add_right _ _)
            have hposall : ∀ j' ∈ varList degx i, pos j' < N := by
              intro j' hj'
              unfold varList at hj'
              rw [List.mem_append] at hj'
              rcases hj' with h | h
              · rw [List.mem_map] at h
                obtain ⟨jE, hjE, rfl⟩ := h
                unfold evenExpList at hjE
                rw [List.mem_flatMap] at hjE
                obtain ⟨x, hx, hjx⟩ := hjE
                obtain ⟨-, hjeq⟩ := List.mem_replicate.mp hjx
                rw [hjeq]
                rw [Finset.mem_toList] at hx
                exact hmv x (Finsupp.mem_support_iff.mp hx)
              · rw [List.mem_map] at h
                obtain ⟨jO, hjO, rfl⟩ := h
                rw [Finset.mem_sort] at hjO
                exact hsv jO hjO
            have hprod : prodVar ∈ filtration ω degx pos n :=
              polyVarProd_mem_filtration_of_le (ω := ω) (degx := degx) (pos := pos) (n := n) (ℓ := varList degx i) hlen (by simpa [N] using hposall)
            change polyMonomial Γ degx i.1.1 i.1.2 * prodVar ∈ _
            exact Ideal.mul_mem_left _ (polyMonomial Γ degx i.1.1 i.1.2) hprod
          · push_neg at hsv
            obtain ⟨j, hjmem, hjpos⟩ := hsv
            have hjvar : j.1 ∈ varList degx i := by
              unfold varList
              rw [List.mem_append]
              right
              rw [List.mem_map]
              exact ⟨j, by rw [Finset.mem_sort]; exact hjmem, rfl⟩
            have hprod : prodVar ∈ filtration ω degx pos n :=
              polyVarProd_mem_filtration_of_mem (ω := ω) (degx := degx) (pos := pos) (n := n) hjvar (by simpa [N] using hjpos)
            change polyMonomial Γ degx i.1.1 i.1.2 * prodVar ∈ _
            exact Ideal.mul_mem_left _ (polyMonomial Γ degx i.1.1 i.1.2) hprod
        · push_neg at hmv
          obtain ⟨j, hjne, hjpos⟩ := hmv
          have hjvar : j.1 ∈ varList degx i := by
            unfold varList
            rw [List.mem_append]
            left
            rw [List.mem_map]
            refine ⟨j, ?_, rfl⟩
            unfold evenExpList
            rw [List.mem_flatMap]
            have hsup : j ∈ i.2.1.support := Finsupp.mem_support_iff.mpr hjne
            refine ⟨j, by simpa using hsup, ?_⟩
            exact List.mem_replicate.mpr ⟨hjne, rfl⟩
          have hprod : prodVar ∈ filtration ω degx pos n :=
            polyVarProd_mem_filtration_of_mem (ω := ω) (degx := degx) (pos := pos) (n := n) hjvar (by simpa [N] using hjpos)
          change polyMonomial Γ degx i.1.1 i.1.2 * prodVar ∈ _
          exact Ideal.mul_mem_left _ (polyMonomial Γ degx i.1.1 i.1.2) hprod
      · have hw : ((n + 1 : ℕ) : ℝ) ≤ ω i.1.2 := by
          by_contra hlt
          have hlt' : ω i.1.2 < (n : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_one] at hlt
            exact not_le.mp hlt
          exact hd ((hDn i.1.2).mpr hlt')
        have hmono0 := polyMonomial_mem_filtration_of_energy_le (ω := ω) (degx := degx)
          (pos := pos) (n := n) hw
        have hmul : polyMonomial Γ degx i.1.1 i.1.2 =
            polyMonomial Γ degx i.1.1 0 * polyMonomial Γ degx 0 i.1.2 := by
          rw [polyMonomial_mul, add_zero, zero_add]
        have hmono : polyMonomial Γ degx i.1.1 i.1.2 ∈ filtration ω degx pos n := by
          rw [hmul]
          exact Ideal.mul_mem_left _ _ hmono0
        change polyMonomial Γ degx i.1.1 i.1.2 * prodVar ∈ _
        exact Ideal.mul_mem_right prodVar _ hmono
    · have haN : n + 1 ≤ i.1.1 := Nat.le_of_not_lt ha
      have hmono0 := polyMonomial_self_mem_filtration (ω := ω) (degx := degx) (pos := pos) n
      have hmul : polyMonomial Γ degx i.1.1 i.1.2 =
          polyMonomial Γ degx (n + 1) 0 * polyMonomial Γ degx (i.1.1 - (n + 1)) i.1.2 := by
        have hEq : (n + 1) + (i.1.1 - (n + 1)) = i.1.1 := by omega
        rw [polyMonomial_mul, hEq, zero_add]
      have hmono : polyMonomial Γ degx i.1.1 i.1.2 ∈ filtration ω degx pos n := by
        rw [hmul]
        exact Ideal.mul_mem_right (polyMonomial Γ degx (i.1.1 - (n + 1)) i.1.2) _ hmono0
      change polyMonomial Γ degx i.1.1 i.1.2 * prodVar ∈ _
      exact Ideal.mul_mem_right prodVar _ hmono
  let allowedImages : Set (Stage ω degx pos n) :=
    ((allowedFinset.image (fun i => Ideal.Quotient.mk (filtration ω degx pos n)
      (polyBasis Γ degx i)) : Finset (Stage ω degx pos n)) : Set _)
  have hspan : Submodule.span ℂ allowedImages = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem_span :
        Ideal.Quotient.mk (filtration ω degx pos n) p ∈
          Submodule.span ℂ ((Ideal.Quotient.mk (filtration ω degx pos n)) ''
            ((polyBasis Γ degx) '' ((polyBasis Γ degx).repr p).support)) := by
      have hp' := (polyBasis Γ degx).mem_span_repr_support p
      have hclosed :
          Submodule.span ℂ ((polyBasis Γ degx) '' ((polyBasis Γ degx).repr p).support) ≤
            (Submodule.span ℂ ((Ideal.Quotient.mk (filtration ω degx pos n)) ''
              ((polyBasis Γ degx) '' ((polyBasis Γ degx).repr p).support))).comap
              (Ideal.Quotient.mkₐ ℂ (filtration ω degx pos n)).toLinearMap := by
        rw [Submodule.span_le]
        rintro x ⟨i, hi, rfl⟩
        exact Submodule.subset_span ⟨polyBasis Γ degx i, ⟨i, hi, rfl⟩, rfl⟩
      exact hclosed hp'
    have hle :
        Submodule.span ℂ ((Ideal.Quotient.mk (filtration ω degx pos n)) ''
            ((polyBasis Γ degx) '' ((polyBasis Γ degx).repr p).support)) ≤
          Submodule.span ℂ allowedImages := by
      rw [Submodule.span_le]
      rintro x ⟨y, ⟨i, hi, rfl⟩, rfl⟩
      by_cases hAi : Allowed i
      · refine Submodule.subset_span ?_
        have himg : Ideal.Quotient.mk (filtration ω degx pos n) (polyBasis Γ degx i) ∈
            (allowedFinset.image (fun i => Ideal.Quotient.mk (filtration ω degx pos n)
              (polyBasis Γ degx i)) : Finset (Stage ω degx pos n)) :=
          Finset.mem_image.mpr ⟨i, (hallowed i).mpr hAi, rfl⟩
        simpa [allowedImages] using himg
      · have hzero : Ideal.Quotient.mk (filtration ω degx pos n) (polyBasis Γ degx i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (hnotallowed_mem i hAi)
        simp [hzero]
    exact hle hmem_span
  rw [Module.finite_def]
  refine ⟨allowedFinset.image (fun i =>
    Ideal.Quotient.mk (filtration ω degx pos n) (polyBasis Γ degx i)), ?_⟩
  simpa [allowedImages] using hspan

end MonomialSplit

end HodgeAtoms.QRR

namespace HodgeAtoms.QRR

/-- A finite-dimensional graded vector space with an internal direct-sum decomposition has only
finitely many nonzero graded pieces. -/
theorem finite_nonzero_graded_pieces
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A : ℤ → Submodule ℂ V} (hInt : DirectSum.IsInternal A) :
    {u : ℤ | A u ≠ ⊥}.Finite := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hInt
  let b := Module.finBasis ℂ V
  let z : Fin (Module.finrank ℂ V) → (⨁ u : ℤ, A u) := fun j => e.symm (b j)
  let W : Finset ℤ := Finset.univ.biUnion fun j => (z j).support
  refine (W.finite_toSet).subset ?_
  intro u hu
  by_contra huW
  apply hu
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hxsum : x = ∑ j : Fin (Module.finrank ℂ V), b.repr x j • b j := by
    simpa using (b.sum_repr x).symm
  have hlin : e.symm x = ∑ j : Fin (Module.finrank ℂ V), b.repr x j • z j := by
    calc e.symm x = e.symm (∑ j : Fin (Module.finrank ℂ V), b.repr x j • b j) :=
          congrArg (fun y : V => e.symm y) hxsum
      _ = ∑ j : Fin (Module.finrank ℂ V), b.repr x j • z j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
  have hzu : ∀ j, (z j) u = 0 := by
    intro j
    have hnotmem : u ∉ (z j).support := by
      intro hmem
      exact huW (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
    exact DFinsupp.notMem_support_iff.mp hnotmem
  have hcomp : (e.symm x) u = 0 := by
    change (DirectSum.component ℂ ℤ (fun u => A u) u) (e.symm x) = 0
    rw [hlin, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    have hzj : (DirectSum.component ℂ ℤ (fun u => A u) u) (z j) = 0 := by
      change (z j) u = 0
      exact hzu j
    rw [hzj, smul_zero]
  have hof : e.symm x = DirectSum.of (fun u : ℤ => A u) u ⟨x, hx⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (fun u : ℤ => A u) u ⟨x, hx⟩).symm
  have hx0 : x = 0 := by
    have h := congrArg (fun w : (⨁ u : ℤ, A u) => w u) hof
    rw [hcomp] at h
    simpa using h.symm
  exact hx0

end HodgeAtoms.QRR

namespace HodgeAtoms.QRR

/-- Only finitely many homogeneous pieces of a stage are nonzero. -/
theorem stage_finite_nonzero_pieces
    {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (n : ℕ) (Dn : Finset Γ)
    (hDn : ∀ d, d ∈ Dn ↔ ω d < (n + 1 : ℝ))
    (hVfin : Set.Finite {j : J | pos j < n + 1}) :
    {u : ℤ | TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) u ≠ ⊥}.Finite := by
  classical
  haveI hfin : Module.Finite ℂ (Stage ω degx pos n) :=
    stage_moduleFinite (ω := ω) (degx := degx) (pos := pos) n Dn hDn hVfin
  haveI hInt : DirectSum.IsInternal (TauCeti.GradedAlgebra.quotientPiece
      (polyGrading degΓ degx).piece (filtration ω degx pos n)) := by
    letI := polyGradedAlgebra degx degΓ
    exact TauCeti.GradedAlgebra.isInternal_quotientPiece _ _
      (filtration_isHomogeneous ω degx pos degΓ n)
  exact finite_nonzero_graded_pieces hInt

end HodgeAtoms.QRR
