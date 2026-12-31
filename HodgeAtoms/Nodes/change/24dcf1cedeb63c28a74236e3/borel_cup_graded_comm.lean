module
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms
open scoped DirectSum

/-- Borel cup product is graded-commutative, with its two target degrees identified. -/
theorem borelCup_gradedComm.{u} (R : Type u) [CommRing R]
    (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (p q : ℕ) (a : borelCohomology (ModuleCat.of R R) Y p)
    (b : borelCohomology (ModuleCat.of R R) Y q) :
    HEq (borelCup R Y q p b a) (((-1 : ℤ) ^ (p * q)) • borelCup R Y p q a b) := by
  have hc := TopCat.singularCup_gradedComm_tensorUnit (borelApproximation Y (p + q)) R
    (μ := (λ_ (ModuleCat.of R R)).hom)
    (by rw [braiding_tensorUnit_left]; simp only [Category.assoc]; rw [unitors_equal]; simp)
    (p := p) (q := q) (n := p + q) rfl
    ((borelStabilityEquiv (ModuleCat.of R R) Y p (p + q) (Nat.le_add_right p q)).symm a)
    ((borelStabilityEquiv (ModuleCat.of R R) Y q (p + q) (Nat.le_add_left q p)).symm b)
  have hstage : ∀ (n : ℕ) (e : q + p = n),
      HEq (borelCup R Y q p b a)
        ((borelApproximation Y n).singularCup R (λ_ (ModuleCat.of R R)).inv
          (λ_ (ModuleCat.of R R)).hom q p n e
          ((borelStabilityEquiv (ModuleCat.of R R) Y q n (by omega)).symm b)
          ((borelStabilityEquiv (ModuleCat.of R R) Y p n (by omega)).symm a)) := by
    intro n e
    subst n
    exact heq_of_eq (borelCup_apply R Y q p b a)
  have hp := borelCup_apply R Y p q a b
  exact (hstage (p + q) (Nat.add_comm q p)).trans
    ((heq_of_eq hc).trans (heq_of_eq (congrArg (fun z => ((-1 : ℤ) ^ (p * q)) • z) hp.symm)))

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (p q : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) Y p)
  (b : borelCohomology (ModuleCat.of ℂ ℂ) Y q)

/-- Homogeneous Borel cohomology classes satisfy the Koszul sign rule. -/
theorem borelCohomologyRing_lof_gradedComm :
    (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) q b) *
      (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) p a) =
    ((-1 : ℤ) ^ (p * q)) •
      ((DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) p a) *
      (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) q b)) := by
  have hcomm := borelCup_gradedComm ℂ Y p q a b
  have hgm : GradedMonoid.mk (A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type))
      (q + p) (borelCup ℂ Y q p b a) =
      GradedMonoid.mk (p + q) (((-1 : ℤ) ^ (p * q)) • borelCup ℂ Y p q a b) := by
    exact Sigma.ext (Nat.add_comm q p) hcomm
  have hof := DirectSum.of_eq_of_gradedMonoid_eq hgm
  simpa only [DirectSum.lof_eq_of, DirectSum.of_mul_of, borelCohomologyGRing_mul, map_zsmul] using hof

end HodgeAtoms
