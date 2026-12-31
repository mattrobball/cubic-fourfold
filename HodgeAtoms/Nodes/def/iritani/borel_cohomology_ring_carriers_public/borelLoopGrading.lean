module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section BorelCup



end BorelCup

section BorelRing

variable {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



end BorelRing

section BorelRingApplications

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]




/-- The total-degree-`d` subgroup of the polynomial model, with the variable in degree two. -/
def borelLoopGrading {R : Type} [CommRing R] (d : ℕ) :
    AddSubgroup (Polynomial (BorelCohomologyRing Y R)) where
  carrier := {p | ∀ n k, k + 2 * n ≠ d → (p.coeff n) k = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq n k h
    rw [Polynomial.coeff_add]
    change (p.coeff n) k + (q.coeff n) k = 0
    rw [hp n k h, hq n k h, add_zero]
  neg_mem' := by
    intro p hp n k h
    rw [Polynomial.coeff_neg]
    change -(p.coeff n) k = 0
    rw [hp n k h, neg_zero]

/-- The total-degree subgroups give a grading of the polynomial model. -/
instance borelLoopGradedRing {R : Type} [CommRing R] : GradedRing (borelLoopGrading (R := R) Y) := by
  classical
  let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of R R) Y k : Type)
  have hmonomial (n k : ℕ) (a : A k) :
      Polynomial.monomial n (DirectSum.of A k a) ∈ borelLoopGrading Y (k + 2 * n) := by
    intro m l h
    change ((Polynomial.monomial n (DirectSum.of A k a)).coeff m) l = 0
    by_cases hm : m = n
    · subst m
      rw [Polynomial.coeff_monomial_same]
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hm]
      rfl
  have hone : (1 : Polynomial (BorelCohomologyRing Y R)) ∈ borelLoopGrading Y 0 := by
    simpa only [Nat.mul_zero, Nat.add_zero, ← DirectSum.one_def, Polynomial.monomial_zero_left,
      map_one] using hmonomial 0 0 GradedMonoid.GOne.one
  have hmul : ∀ {i j : ℕ} {p q : Polynomial (BorelCohomologyRing Y R)},
      p ∈ borelLoopGrading Y i → q ∈ borelLoopGrading Y j →
      p * q ∈ borelLoopGrading Y (i + j) := by
    intro i j p q hp hq n k h
    rw [Polynomial.coeff_mul, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    rw [DirectSum.mul_eq_sum_support_ghas_mul, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun st hst => ?_
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    have hs' : st.1 + 2 * ab.1 = i := by
      by_contra hne
      exact (DFinsupp.mem_support_iff.mp hs) (hp ab.1 st.1 hne)
    have ht' : st.2 + 2 * ab.2 = j := by
      by_contra hne
      exact (DFinsupp.mem_support_iff.mp ht) (hq ab.2 st.2 hne)
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  let G := borelLoopGrading (R := R) Y
  have hinternal : DirectSum.IsInternal G := by
    let f := DirectSum.coeAddMonoidHom G
    have hcoord (v : DirectSum ℕ (fun d => G d)) (n k : ℕ) :
        ((f v).coeff n) k = (((v (k + 2 * n)).val).coeff n) k := by
      induction v using DirectSum.induction_on with
      | zero =>
        simp only [map_zero, Polynomial.coeff_zero, DirectSum.zero_apply, AddSubgroup.coe_zero]
      | add v w hv hw =>
        rw [map_add, Polynomial.coeff_add]
        change ((f v).coeff n) k + ((f w).coeff n) k =
          (((v (k + 2 * n)).val + (w (k + 2 * n)).val).coeff n) k
        rw [Polynomial.coeff_add]
        change ((f v).coeff n) k + ((f w).coeff n) k = _ + _
        rw [hv, hw]
      | of d x =>
        change ((DirectSum.coeAddMonoidHom G (DirectSum.of (fun d => G d) d x)).coeff n) k = _
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases hd : k + 2 * n = d
        · subst d
          rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ hd, AddSubgroup.coe_zero, Polynomial.coeff_zero]
          exact x.property n k hd
    constructor
    · intro v w h
      apply DirectSum.ext
      intro d
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro n
      apply DirectSum.ext
      intro k
      by_cases hd : k + 2 * n = d
      · subst d
        rw [← hcoord v, ← hcoord w, h]
      · exact ((v d).property n k hd).trans ((w d).property n k hd).symm
    · intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨v, rfl⟩ := hp
        obtain ⟨w, rfl⟩ := hq
        exact ⟨v + w, f.map_add _ _⟩
      | monomial n a =>
        induction a using DirectSum.induction_on with
        | zero => exact ⟨0, by simp⟩
        | add a b ha hb =>
          obtain ⟨v, hv⟩ := ha
          obtain ⟨w, hw⟩ := hb
          exact ⟨v + w, by rw [f.map_add, hv, hw, map_add]⟩
        | of k a =>
          exact ⟨DirectSum.of (fun d => G d) (k + 2 * n) ⟨_, hmonomial n k a⟩,
            DirectSum.coeAddMonoidHom_of G _ _⟩
  exact { one_mem := hone, mul_mem := @hmul, toDecomposition := hinternal.chooseDecomposition }






end BorelRingApplications

end HodgeAtoms
