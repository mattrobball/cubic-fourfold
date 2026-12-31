module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.FieldTheory.PurelyInseparable.Basic

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms


/-- For a space `F` with trivial `ℂˣ`-action, pullback along `E_k ×_T F → F` gives a `ℂ`-algebra
homomorphism `H^*(F; ℂ) → H^*_T(F; ℂ)`. -/
def ordinaryToBorelCohomology (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    OrdinaryCohomologyRing F ℂ →ₐ[ℂ] BorelCohomologyRing F ℂ :=
  let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)
  let O : ℕ → Type := fun k =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  have hprojCompat : ∀ {k n : ℕ} (hkn : k ≤ n),
      finiteModelInclusion F k n hkn ≫ finiteModelProjection F htriv n =
        finiteModelProjection F htriv k := by
    intro k n hkn
    ext x
    refine Quotient.inductionOn' x fun ⟨e, y⟩ => ?_
    change finiteModelProjection F htriv n
        (finiteModelInclusion F k n hkn (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelProjection F htriv k (TauCeti.BalancedProduct.mk ℂˣ e y)
    rw [finiteModelInclusion_mk F k n hkn e y]
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _ (Quotient.mk (MulAction.orbitRel ℂˣ _) _) =
      TauCeti.MulAction.orbitRelQuotientLift Prod.snd _ (Quotient.mk (MulAction.orbitRel ℂˣ _) _)
    rw [TauCeti.MulAction.orbitRelQuotientLift_mk, TauCeti.MulAction.orbitRelQuotientLift_mk]
  DirectSum.toAlgebra ℂ O (fun k =>
    (DirectSum.lof ℂ ℕ A k).comp
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelProjection F htriv k) k).hom)
    (by
      let unit : O 0 := GradedMonoid.GOne.one
      have hunit : unit = (TopCat.of F).singularCohomologyZeroOne (k := ℂ) :=
        (TopCat.singularCup_singularCohomologyZeroOne_left (k := ℂ)
          (TopCat.of F) rfl unit).symm.trans
          (TopCat.singularCup_constSingularCocycle_right (TopCat.of F) ℂ (e := 𝟙 _) (η := 𝟙 _)
            (by simp [unitors_inv_equal]) (by
              rw [whiskerLeft_id, Category.id_comp]
              exact unitors_equal) rfl
            ((TopCat.of F).singularCohomologyZeroOne (k := ℂ)))
      change DirectSum.of A 0
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelProjection F htriv 0) 0).hom unit) =
        DirectSum.of A 0 ((borelApproximation F 0).singularCohomologyZeroOne (k := ℂ))
      rw [hunit]
      exact congrArg (DirectSum.of A 0)
        (TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ)
          (finiteModelProjection F htriv 0)))
    (fun {p q} a b => by
      change DirectSum.of A (p + q) _ = DirectSum.of A p _ * DirectSum.of A q _
      rw [DirectSum.of_mul_of]
      congr 1
      change ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv (p + q)) (p + q))
        ((TopCat.of F).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p q (p + q) rfl a b) =
        borelCup ℂ F p q
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelProjection F htriv p) p).hom a)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelProjection F htriv q) q).hom b)
      rw [← TopCat.singularCup_naturality]
      have hlift : ∀ (k n : ℕ) (hkn : k ≤ n) (c : O k),
          ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv n) k) c =
          (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k n hkn).symm
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (finiteModelProjection F htriv k) k).hom c) := by
        intro k n hkn c
        apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k n hkn).injective
        have hcomp : (ModuleCat.Hom.hom (TopCat.singularCohomologyMap
            (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion F k n hkn ≫ finiteModelProjection F htriv n) k)) c =
          (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k n hkn)
            (ConcreteCategory.hom (TopCat.singularCohomologyMap
              (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (finiteModelProjection F htriv n) k) c) := by
          rw [borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) F k n hkn,
            TopCat.singularCohomologyMap_comp]
          rfl
        rw [hprojCompat hkn] at hcomp
        exact hcomp.symm.trans
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k n hkn).apply_symm_apply _).symm
      exact (congrArg₂
        (fun u v => (borelApproximation F (p + q)).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl u v)
        (hlift p (p + q) (Nat.le_add_right p q) a)
        (hlift q (p + q) (Nat.le_add_left q p) b)).trans
        (borelCup_apply ℂ F p q _ _).symm)







end HodgeAtoms
