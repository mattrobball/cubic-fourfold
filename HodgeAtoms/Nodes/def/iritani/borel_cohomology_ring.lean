module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section Pullback

variable {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']

/-- Pullback of Borel cohomology rings with coefficients in a commutative ring `R` along a continuous `ℂˣ`-equivariant map. -/
def borelCohomologyRingPullback {R : Type} [CommRing R] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    BorelCohomologyRing Y' R →ₐ[R] BorelCohomologyRing Y R :=
  let A : ℕ → Type := fun n => (borelCohomology (ModuleCat.of R R) Y n : Type)
  let A' : ℕ → Type := fun n => (borelCohomology (ModuleCat.of R R) Y' n : Type)
  have hnatMap : ∀ {k n : ℕ} (hkn : k ≤ n),
      finiteModelInclusion Y k n hkn ≫ borelApproximationMap f hf n =
        borelApproximationMap f hf k ≫ finiteModelInclusion Y' k n hkn := by
    intro k n hkn
    ext x
    refine Quotient.inductionOn' x fun ⟨e, y⟩ => ?_
    change borelApproximationMap f hf n
        (finiteModelInclusion Y k n hkn (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelInclusion Y' k n hkn
        (borelApproximationMap f hf k (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk Y k n hkn e y, borelApproximationMap_mk,
      borelApproximationMap_mk, finiteModelInclusion_mk Y' k n hkn e (f y)]
  DirectSum.toAlgebra R A' (fun k =>
    (DirectSum.lof R ℕ A k).comp (borelRestriction (ModuleCat.of R R) f hf k).hom)
    (by
      change DirectSum.of A 0 ((borelRestriction (ModuleCat.of R R) f hf 0).hom
          ((borelApproximation Y' 0).singularCohomologyZeroOne (k := R))) =
        DirectSum.of A 0 ((borelApproximation Y 0).singularCohomologyZeroOne (k := R))
      exact congrArg (DirectSum.of A 0)
        (TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := R)
          (borelApproximationMap f hf 0)))
    (fun {p q} a b => by
      change DirectSum.of A (p + q) ((borelRestriction (ModuleCat.of R R) f hf (p + q)).hom
          (borelCup R Y' p q a b)) =
        DirectSum.of A p ((borelRestriction (ModuleCat.of R R) f hf p).hom a) *
          DirectSum.of A q ((borelRestriction (ModuleCat.of R R) f hf q).hom b)
      rw [DirectSum.of_mul_of]
      congr 1
      rw [borelCohomologyGRing_mul R Y, borelCup_apply R Y' p q a b]
      change ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
        (M := ModuleCat.of R R) (borelApproximationMap f hf (p + q)) (p + q))
        ((borelApproximation Y' (p + q)).singularCup R (λ_ _).inv (λ_ _).hom p q (p + q) rfl
          ((borelStabilityEquiv (ModuleCat.of R R) Y' p (p + q) (Nat.le_add_right p q)).symm a)
          ((borelStabilityEquiv (ModuleCat.of R R) Y' q (p + q) (Nat.le_add_left q p)).symm b)) =
        borelCup R Y p q ((borelRestriction (ModuleCat.of R R) f hf p).hom a)
          ((borelRestriction (ModuleCat.of R R) f hf q).hom b)
      rw [← TopCat.singularCup_naturality]
      have hnat : ∀ (k n : ℕ) (hkn : k ≤ n) (c : borelCohomology (ModuleCat.of R R) Y' k),
          ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
            (M := ModuleCat.of R R) (borelApproximationMap f hf n) k)
            ((borelStabilityEquiv (ModuleCat.of R R) Y' k n hkn).symm c) =
          (borelStabilityEquiv (ModuleCat.of R R) Y k n hkn).symm
            ((borelRestriction (ModuleCat.of R R) f hf k).hom c) := by
        intro k n hkn c
        apply (borelStabilityEquiv (ModuleCat.of R R) Y k n hkn).injective
        have h1 : (ModuleCat.Hom.hom (TopCat.singularCohomologyMap
            (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
            (finiteModelInclusion Y k n hkn ≫ borelApproximationMap f hf n) k))
            ((borelStabilityEquiv (ModuleCat.of R R) Y' k n hkn).symm c) =
          (borelStabilityEquiv (ModuleCat.of R R) Y k n hkn)
            (ConcreteCategory.hom (TopCat.singularCohomologyMap
              (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
              (borelApproximationMap f hf n) k)
              ((borelStabilityEquiv (ModuleCat.of R R) Y' k n hkn).symm c)) := by
          rw [borelStabilityEquiv_apply R (ModuleCat.of R R) Y k n hkn,
            TopCat.singularCohomologyMap_comp]
          rfl
        have h2 : (ModuleCat.Hom.hom (TopCat.singularCohomologyMap
            (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
            (borelApproximationMap f hf k ≫ finiteModelInclusion Y' k n hkn) k))
            ((borelStabilityEquiv (ModuleCat.of R R) Y' k n hkn).symm c) =
          (borelRestriction (ModuleCat.of R R) f hf k).hom
            ((borelStabilityEquiv (ModuleCat.of R R) Y' k n hkn)
              ((borelStabilityEquiv (ModuleCat.of R R) Y' k n hkn).symm c)) := by
          rw [borelStabilityEquiv_apply R (ModuleCat.of R R) Y' k n hkn,
            TopCat.singularCohomologyMap_comp]
          rfl
        rw [← h1, hnatMap hkn, h2, LinearEquiv.apply_symm_apply]
        simp only [LinearEquiv.apply_symm_apply]
      exact (congrArg₂
        (fun u v => (borelApproximation Y (p + q)).singularCup R (λ_ (ModuleCat.of R R)).inv
          (λ_ (ModuleCat.of R R)).hom p q (p + q) rfl u v)
        (hnat p (p + q) (Nat.le_add_right p q) a)
        (hnat q (p + q) (Nat.le_add_left q p) b)).trans
        (borelCup_apply R Y p q _ _).symm)




end Pullback

end HodgeAtoms
