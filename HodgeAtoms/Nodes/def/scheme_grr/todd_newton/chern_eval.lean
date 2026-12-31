module

public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.ChernPolynomial
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import TauCeti.Data.Finsupp.MapDomain

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The value of a polynomial at `E` computed over any finset containing its support. -/
theorem chernEval_eq_sum_of_support_subset (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    (P : MvPolynomial (Fin r) ℚ) {F : Finset (Fin r →₀ ℕ)} (hF : P.support ⊆ F) :
    chernEval C sX E P = ∑ m ∈ F, (P.coeff m) ⊗ₜ[ℤ] chernPolynomialClass C sX E
      (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1) := by
  rw [chernEval_eq]
  refine Finset.sum_subset hF fun m _ hm => ?_
  simp [MvPolynomial.notMem_support_iff.mp hm]

/-- The value of a sum of polynomials at `E` is the sum of the values. -/
theorem chernEval_add (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    (P Q : MvPolynomial (Fin r) ℚ) :
    chernEval C sX E (P + Q) = chernEval C sX E P + chernEval C sX E Q := by
  have h1 : (P + Q).support ⊆ (P + Q).support ∪ P.support ∪ Q.support :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have h2 : P.support ⊆ (P + Q).support ∪ P.support ∪ Q.support :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have h3 : Q.support ⊆ (P + Q).support ∪ P.support ∪ Q.support :=
    Finset.subset_union_right
  rw [chernEval_eq_sum_of_support_subset C sX E (P + Q) h1,
    chernEval_eq_sum_of_support_subset C sX E P h2,
    chernEval_eq_sum_of_support_subset C sX E Q h3,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, TensorProduct.add_tmul]

/-- The value of a finite sum of polynomials at `E` is the sum of the values. -/
theorem chernEval_sum (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin r) ℚ) :
    chernEval C sX E (∑ i ∈ s, f i) = ∑ i ∈ s, chernEval C sX E (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [chernEval_eq]
  | insert a s has ih =>
    rw [Finset.sum_insert has, chernEval_add, ih, Finset.sum_insert has]

/-- The value of a constant multiple of a polynomial at `E`. -/
theorem chernEval_C_mul (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    (a : ℚ) (P : MvPolynomial (Fin r) ℚ) :
    chernEval C sX E (MvPolynomial.C a * P) = a • chernEval C sX E P := by
  have h1 : (MvPolynomial.C a * P).support ⊆ P.support ∪ (MvPolynomial.C a * P).support :=
    Finset.subset_union_right
  have h2 : P.support ⊆ P.support ∪ (MvPolynomial.C a * P).support :=
    Finset.subset_union_left
  rw [chernEval_eq_sum_of_support_subset C sX E (MvPolynomial.C a * P) h1,
    chernEval_eq_sum_of_support_subset C sX E P h2,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_C_mul, TensorProduct.smul_tmul', smul_eq_mul]

/-- The value of a natural multiple of a polynomial at `E`. -/
theorem chernEval_natCast_mul (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    (k : ℕ) (P : MvPolynomial (Fin r) ℚ) :
    chernEval C sX E ((k : MvPolynomial (Fin r) ℚ) * P) = (k : ℚ) • chernEval C sX E P := by
  rw [show ((k : MvPolynomial (Fin r) ℚ)) = MvPolynomial.C (k : ℚ) from
    (map_natCast MvPolynomial.C k).symm, chernEval_C_mul]

/-- The degree-`p` cap product of a finite sum of total classes. -/
theorem totalCap_sum_finset (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] {ι : Type*} (s : Finset ι)
    (f : ι → rationalTotalChowClass C sX) (p : ℕ) :
    totalCap C sX p (∑ i ∈ s, f i) = ∑ i ∈ s, totalCap C sX p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, totalCap_eq, map_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has, totalCap_add, ih, Finset.sum_insert has]

/-- The degree-`p` cap product commutes with rational scalars. -/
theorem totalCap_smul (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (a : ℚ) (c : rationalTotalChowClass C sX)
    (p : ℕ) :
    totalCap C sX p (a • c) = a • totalCap C sX p c := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [smul_zero, totalCap_eq, map_zero]
  | tmul x y =>
    have e1 : a • (x ⊗ₜ[ℤ] y) = (a * x) ⊗ₜ[ℤ] y := by
      rw [TensorProduct.smul_tmul', smul_eq_mul]
    rw [e1, totalCap_tmul, totalCap_tmul, ← map_smul]
    congr 2
  | add y z ihy ihz =>
    rw [smul_add, totalCap_add, ihy, ihz, totalCap_add, smul_add]

/-- The degree-`p` part of the value of a polynomial at `E`, expanded over its monomials. -/
theorem totalCap_chernEval_eq (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    (P : MvPolynomial (Fin r) ℚ) (p : ℕ) :
    totalCap C sX p (chernEval C sX E P) =
      ∑ m ∈ P.support, rationalChowCap C (gysinSystemOfInvertible C) sX p
        ((P.coeff m) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX p
          (chernPolynomialClass C sX E
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))) := by
  rw [chernEval_eq, totalCap_sum_finset]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [totalCap_tmul]

/-- A weighted homogeneous polynomial of degree `a` acts only in degree `a`. -/
theorem totalCap_chernEval_eq_zero_of_isWeightedHomogeneous (C : ChowSituation.{u})
    {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r a : ℕ}
    {P : MvPolynomial (Fin r) ℚ}
    (hP : MvPolynomial.IsWeightedHomogeneous (fun i : Fin r => (i : ℕ) + 1) P a)
    {i : ℕ} (hi : i ≠ a) :
    totalCap C sX i (chernEval C sX E P) = 0 := by
  rw [totalCap_chernEval_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg : Finsupp.weight (fun i : Fin r => (i : ℕ) + 1) m = a :=
    hP (MvPolynomial.mem_support_iff.mp hm)
  have hmono : (MvPolynomial.monomial (m.mapDomain fun i : Fin r => some (Nat.succPNat i.val))
      (1 : ℤ)) ∈ AlgebraicGeometry.ChernPolynomial.homogeneousSubmodule a := by
    rw [AlgebraicGeometry.ChernPolynomial.homogeneousSubmodule,
      MvPolynomial.mem_weightedHomogeneousSubmodule]
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    rw [Finsupp.weight_mapDomain]
    exact hdeg
  have hcomp : TotalChowClass.componentAddHom C sX i
      (chernPolynomialClass C sX E
        (MvPolynomial.monomial (m.mapDomain fun i : Fin r => some (Nat.succPNat i.val)) 1)) = 0 :=
    chernPolynomialClass_isHomogeneous C sX E hmono i hi
  rw [hcomp]
  simp only [TensorProduct.tmul_zero, map_zero]

end HodgeAtoms.SchemeGRR
