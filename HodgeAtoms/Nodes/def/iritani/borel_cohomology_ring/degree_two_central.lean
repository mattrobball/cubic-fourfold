module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- A Borel class which vanishes outside degree `n` is the class of its component. -/
theorem eq_of_component_eq_zero {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] {R : Type} [CommRing R] (c : BorelCohomologyRing Y R) (n : ℕ)
    (hc : ∀ q, q ≠ n → c q = 0) :
    c = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) n (c n) := by
  classical
  refine DFinsupp.ext fun q => ?_
  by_cases h : q = n
  · subst h
    exact (DirectSum.of_eq_same (β := fun k : ℕ =>
      (borelCohomology (ModuleCat.of R R) Y k : Type)) q (c q)).symm
  · exact (hc q h).trans (DirectSum.of_eq_of_ne (β := fun k : ℕ =>
      (borelCohomology (ModuleCat.of R R) Y k : Type)) n q (c n) h).symm

/-- A Borel cohomology class of degree two commutes with every class. -/
@[blueprint "borel_cohomology_ring_degree_two_central"]
theorem borelCohomologyRing_degree_two_central (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] (c x : BorelCohomologyRing Y R)
    (hc : ∀ q, q ≠ 2 → c q = 0) : c * x = x * c := by
  classical
  let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of R R) Y k : Type)
  have hcast : ∀ {p q n : ℕ} (h : p + q = n) (a : A p) (b : A q),
      GradedMonoid.mk (A := A) n
        ((borelApproximation Y n).singularCup R (λ_ _).inv (λ_ _).hom p q n h
          ((borelStabilityEquiv (ModuleCat.of R R) Y p n (by omega)).symm a)
          ((borelStabilityEquiv (ModuleCat.of R R) Y q n (by omega)).symm b)) =
      GradedMonoid.mk (A := A) (p + q) (borelCup R Y p q a b) := by
    intro p q n h a b; subst h; rw [borelCup_apply R Y p q a b]
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | of q b =>
    obtain ⟨lam, hlam⟩ : ∃ lam : A 2, c = DirectSum.of A 2 lam :=
      ⟨c 2, eq_of_component_eq_zero c 2 hc⟩
    rw [hlam, DirectSum.of_mul_of, DirectSum.of_mul_of]
    have hcomm :
        (borelApproximation Y (2 + q)).singularCup R (λ_ (ModuleCat.of R R)).inv
            (λ_ (ModuleCat.of R R)).hom 2 q (2 + q) rfl
            ((borelStabilityEquiv (ModuleCat.of R R) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam)
            ((borelStabilityEquiv (ModuleCat.of R R) Y q (2 + q) (Nat.le_add_left q 2)).symm b) =
          (borelApproximation Y (2 + q)).singularCup R (λ_ (ModuleCat.of R R)).inv
            (λ_ (ModuleCat.of R R)).hom q 2 (2 + q) (Nat.add_comm q 2)
            ((borelStabilityEquiv (ModuleCat.of R R) Y q (2 + q) (Nat.le_add_left q 2)).symm b)
            ((borelStabilityEquiv (ModuleCat.of R R) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam) := by
      have h := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} R)
        (borelApproximation Y (2 + q)) R
        (μ := (λ_ (𝟙_ (ModuleCat.{0} R))).hom)
        (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
          Category.comp_id])
        (p := 2) (q := q) (n := 2 + q) rfl
        ((borelStabilityEquiv (ModuleCat.of R R) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam)
        ((borelStabilityEquiv (ModuleCat.of R R) Y q (2 + q) (Nat.le_add_left q 2)).symm b)
      have hsign : (-1 : ℤ) ^ (2 * q) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hsign, one_zsmul] at h
      exact h.symm
    have hmk : GradedMonoid.mk (A := A) (2 + q) (borelCup R Y 2 q lam b) =
        GradedMonoid.mk (A := A) (q + 2) (borelCup R Y q 2 b lam) := by
      rw [borelCup_apply R Y 2 q lam b]
      exact (congrArg (GradedMonoid.mk (A := A) (2 + q)) hcomm).trans
        (hcast (Nat.add_comm q 2) b lam)
    have hof : ∀ (x y : GradedMonoid A), x = y → DirectSum.of A x.1 x.2 = DirectSum.of A y.1 y.2 := by
      rintro x _ rfl; rfl
    exact hof ⟨2 + q, borelCup R Y 2 q lam b⟩ ⟨q + 2, borelCup R Y q 2 b lam⟩ hmk

end HodgeAtoms
