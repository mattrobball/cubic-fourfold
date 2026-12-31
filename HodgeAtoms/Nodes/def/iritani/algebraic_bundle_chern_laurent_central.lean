module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import Mathlib.Algebra.Polynomial.Laurent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.Data.Int.Range
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Complex Chern classes are even. Their constant Laurent polynomials act
centrally on all cohomology coefficients, also on classes of odd degree. -/
@[blueprint "algebraic_bundle_chern_laurent_central"]
theorem algebraicBundleChernLaurentCentral (Y : Over (Spec (CommRingCat.of ℂ)))
    (r : ℕ) (N : FiniteLocallyFreeSheaf.FixedRank Y.left r) (i : Fin r) :
    let F := ComplexPoint Y
    let c := algebraicBundleChernClass Y r N ℂ
    let index := i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)
    LaurentPolynomial.C (c index) ∈ Subalgebra.center ℂ
      (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := by
  let X := TopCat.of (ComplexPoint Y)
  let A : ℕ → Type := fun n => X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
  let idx := i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)
  let c := algebraicBundleChernClass Y r N ℂ idx
  have hc : ∃ a : A (2 * idx.val), c = DirectSum.of A (2 * idx.val) a := by
    obtain ⟨atlas⟩ := exists_topologicalVectorBundleOnPointsAtlas Y r N
    change ∃ a : A (2 * idx.val), algebraicBundleChernClass Y r N ℂ idx = _
    rw [algebraicBundleChernClass_eq Y r N atlas ℂ]
    exact (masterNormalChernClass_spec (ComplexPoint Y) (Fin r → ℂ)
      (topologicalVectorBundleOnPoints Y r N atlas).Fiber ℂ).2.1 idx
  obtain ⟨a, ha⟩ := hc
  have hcentral : ∀ z : OrdinaryCohomologyRing (ComplexPoint Y) ℂ, c * z = z * c := by
    intro z
    rw [ha]
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | of j b =>
      have hmul1 : DirectSum.of A (2 * idx.val) a * DirectSum.of A j b =
          DirectSum.of A (2 * idx.val + j)
            (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * idx.val) j (2 * idx.val + j) rfl a b) := by
        rw [DirectSum.of_mul_of]
        congr 1
      have hmul2 : DirectSum.of A j b * DirectSum.of A (2 * idx.val) a =
          DirectSum.of A (j + 2 * idx.val)
            (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              j (2 * idx.val) (j + 2 * idx.val) rfl b a) := by
        rw [DirectSum.of_mul_of]
        congr 1
      rw [hmul1, hmul2]
      have hsign : (-1 : ℤ) ^ ((2 * idx.val) * j) = 1 := by
        rw [Nat.mul_assoc, pow_mul]
        norm_num
      have hcomm := TopCat.singularCup_gradedComm_tensorUnit X ℂ
        (μ := (λ_ (ModuleCat.of ℂ ℂ)).hom)
        (by rw [braiding_tensorUnit_left]; simp only [Category.assoc]; rw [unitors_equal]; simp)
        (p := 2 * idx.val) (q := j) (n := 2 * idx.val + j) rfl a b
      rw [hsign, one_zsmul] at hcomm
      refine DirectSum.of_eq_of_gradedMonoid_eq ?_
      calc GradedMonoid.mk (A := A) (2 * idx.val + j)
            (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * idx.val) j (2 * idx.val + j) rfl a b)
          = GradedMonoid.mk (A := A) (2 * idx.val + j)
            (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              j (2 * idx.val) (2 * idx.val + j) (by omega) b a) := by
                exact congrArg (GradedMonoid.mk (A := A) (2 * idx.val + j)) hcomm.symm
        _ = GradedMonoid.mk (A := A) (2 * idx.val + j)
            (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              j (2 * idx.val) (2 * idx.val + j) (Nat.add_comm j (2 * idx.val)) b a) := by congr 1
        _ = GradedMonoid.mk (A := A) (j + 2 * idx.val)
            (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              j (2 * idx.val) (j + 2 * idx.val) rfl b a) :=
                singularCup_gradedMonoid_mk (k := ℂ) (X := X) (Nat.add_comm j (2 * idx.val)) b a
  apply Subalgebra.mem_center_iff.mpr
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, mul_add, hp, hq]
  | C_mul_T n b =>
    calc
      (LaurentPolynomial.C b * LaurentPolynomial.T n) * LaurentPolynomial.C c =
          (LaurentPolynomial.C b * LaurentPolynomial.C c) * LaurentPolynomial.T n := by
            rw [mul_assoc, LaurentPolynomial.T_mul, ← mul_assoc]
      _ = (LaurentPolynomial.C c * LaurentPolynomial.C b) * LaurentPolynomial.T n := by
            rw [← map_mul, ← map_mul, hcentral b]
      _ = LaurentPolynomial.C c * (LaurentPolynomial.C b * LaurentPolynomial.T n) := by rw [mul_assoc]

end HodgeAtoms
