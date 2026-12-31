module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients_of_isManifold
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.tower
import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- Changing coefficients twice is changing coefficients along the composite. -/
theorem coefficientMap_coefficientMap {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (T : TopCat.{0}) (n : ℕ)
    (a : T.singularCohomology (ModuleCat.of A A) A (ModuleCat.of A A) n) :
    coefficientMap g T n (coefficientMap f T n a) = coefficientMap (g.comp f) T n a := by
  rw [coefficientMap_apply, coefficientMap_apply, coefficientMap_apply]
  refine congrArg (singularCohomologyULiftEquiv C T n) ?_
  refine (congrArg ((singularCoefficientChange g T).1.2 n)
    ((singularCohomologyULiftEquiv B T n).symm_apply_apply _)).trans ?_
  exact singularCoefficientChange_tower T n f g _

/-- Changing coefficients is semilinear. -/
theorem coefficientMap_smul {k k' : Type} [CommRing k] [CommRing k'] (ψ : k →+* k')
    (T : TopCat.{0}) (n : ℕ) (c : k)
    (a : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    coefficientMap ψ T n (c • a) = ψ c • coefficientMap ψ T n a := by
  rw [coefficientMap_apply, coefficientMap_apply]
  refine (congrArg (fun x => singularCohomologyULiftEquiv k' T n
    ((singularCoefficientChange ψ T).1.2 n x))
      (map_smul (singularCohomologyULiftEquiv k T n).symm c a)).trans ?_
  refine (congrArg (singularCohomologyULiftEquiv k' T n)
    (map_smul ((singularCoefficientChange ψ T).1.2 n).hom c _)).trans ?_
  exact map_smul (singularCohomologyULiftEquiv k' T n) (ψ c) _

/-- The map from integral to rational cohomology is the change of coefficients. -/
theorem integralCoefficientMap_eq_coefficientMap (T : TopCat.{0}) (n : ℕ)
    (a : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) :
    (integralCoefficientMap T n).hom a = coefficientMap (Int.castRingHom ℚ) T n a := by
  have hmap : integralCoefficientMap T n =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℤ T).1).inv ≫
          (singularCoefficientChange (Int.castRingHom ℚ) T).1.2 n ≫
        (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ T).1).hom := by
    rw [integralCoefficientMap_eq, (singularCoefficientChange (Int.castRingHom ℚ) T).2.2 n]
    simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
    have nat := (ShortComplex.homologyFunctorIso
        (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ))).hom.naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).map
        (singularCochainULiftIso ℚ T).1.hom)
    exact congrArg (fun u => HomologicalComplex.homologyMap (singularCochainULiftIso ℤ T).1.inv n ≫
      HomologicalComplex.homologyMap
        (singularCoefficientChange (Int.castRingHom ℚ) T).1.1 n ≫ u) nat
  rw [coefficientMap_apply, hmap]
  rfl

/-- On a compact manifold, a rational class whose complex image is a complex multiple of the complex
image of a rational class `p` is a rational multiple of `p`. -/
@[blueprint "nl_rational_line"]
theorem mem_span_of_coefficientMap_eq_smul
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (T : Type) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace H T] [IsManifold I ∞ T] (n : ℕ)
    (u p : (TopCat.of T).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) (z : ℂ)
    (h : coefficientMap (algebraMap ℚ ℂ) (TopCat.of T) n u =
      z • coefficientMap (algebraMap ℚ ℂ) (TopCat.of T) n p) :
    u ∈ Submodule.span ℚ {p} := by
  by_contra hu
  obtain ⟨φ, hφu, hφp⟩ := Submodule.exists_le_ker_of_notMem hu
  have hp0 : φ p = 0 := LinearMap.mem_ker.1 (hφp (Submodule.mem_span_singleton_self p))
  let eQ := singularCohomologyULiftEquiv ℚ (TopCat.of T) n
  have hj : (singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of T)).1.2 n (eQ.symm u) =
      z • (show (TopCat.of T).singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n from
          (singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of T)).1.2 n (eQ.symm p)) := by
    apply (singularCohomologyULiftEquiv ℂ (TopCat.of T) n).injective
    refine (coefficientMap_apply _ _ _ _).symm.trans (h.trans ?_)
    refine Eq.trans ?_ (map_smul (singularCohomologyULiftEquiv ℂ (TopCat.of T) n) z _).symm
    exact congrArg (z • ·) (coefficientMap_apply _ _ _ _)
  let _ (m : ℕ) : Module ℚ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op (TopCat.of T))) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨⟨e, he⟩, -⟩ := (complexCoefficients_of_isManifold I T n).2.2.2.2
  have hten : (1 : ℂ) ⊗ₜ[ℚ] (eQ.symm u) = z ⊗ₜ[ℚ] (eQ.symm p) := by
    apply e.injective
    refine (congrArg (fun f => f ((1 : ℂ) ⊗ₜ[ℚ] (eQ.symm u))) he).trans ?_
    refine Eq.trans ?_ (congrArg (fun f => f (z ⊗ₜ[ℚ] (eQ.symm p))) he).symm
    refine (LinearMap.liftBaseChange_tmul ..).trans ?_
    refine Eq.trans ?_ (LinearMap.liftBaseChange_tmul ..).symm
    exact (one_smul ℂ _).trans hj
  have hφ := congrArg (LinearMap.lTensor ℂ (φ.comp eQ.toLinearMap)) hten
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hp0,
    TensorProduct.tmul_zero] at hφ
  have h2 := congrArg (TensorProduct.rid ℚ ℂ) hφ
  rw [TensorProduct.rid_tmul, map_zero, smul_eq_zero] at h2
  exact h2.elim hφu one_ne_zero

end HodgeAtoms
