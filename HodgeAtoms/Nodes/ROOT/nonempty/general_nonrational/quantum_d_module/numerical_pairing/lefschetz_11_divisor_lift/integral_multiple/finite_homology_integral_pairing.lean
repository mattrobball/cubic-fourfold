module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.integral_kronecker_rational_coefficients

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "finite_homology_integral_pairing"]
theorem exists_integral_cohomology_pairing
    (T : TopCat.{0}) (k : ℕ)
    (g : ↑(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj T) →ₗ[ℤ] ℤ) :
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    let HZ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).obj T
    let HQ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj R).obj T
    let h : (↑HZ) →ₗ[ℤ] ↑(res.obj HQ) :=
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map coeff).app T ≫
        (res.singularHomologyFunctorObjCompIso R k).inv.app T).hom)
    ∃ a : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k,
      ∀ z : ↑HZ,
        ((T.singularCohomologyDualEquiv (k := ℚ) k)
          ((integralCoefficientMap T k).hom a)) (h z) = (g z : ℚ) := by
  classical
  -- integral Kronecker surjectivity over the hereditary ring ℤ: realize the transported
  -- functional `g ∘ iso.inv` by an integral cohomology class
  obtain ⟨a, ha⟩ :
      ∃ a : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k,
        (T.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ k a)
          = ModuleCat.ofHom (g.comp (TauCeti.uliftIntHomologyIso T k).inv.hom) :=
    ⟨TauCeti.ChainComplex.kroneckerSection ℤ ((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℤ ℤ))
      (ModuleCat.of ℤ ℤ) k (ModuleCat.ofHom (g.comp (TauCeti.uliftIntHomologyIso T k).inv.hom)),
      by
        rw [TopCat.singularKronecker_def]
        exact TauCeti.ChainComplex.kronecker_kroneckerSection
          (X := (TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℤ ℤ)) k
          (ModuleCat.ofHom (g.comp (TauCeti.uliftIntHomologyIso T k).inv.hom))⟩
  refine ⟨a, fun z => ?_⟩
  have hE : (T.singularCohomologyDualEquiv (k := ℚ) k) ((integralCoefficientMap T k).hom a)
      = (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ k
        ((integralCoefficientMap T k).hom a)).hom :=
    TopCat.singularCohomologyDualEquiv_apply T k ((integralCoefficientMap T k).hom a)
  rw [hE]
  have hConv := integralKronecker_rationalCoefficients T k a z
  have haEval : (T.singularKronecker ℤ k a).hom
      ((TauCeti.uliftIntHomologyIso T k).hom z) = g z := by
    rw [ha]
    exact congrArg g (ModuleCat.inv_hom_apply (TauCeti.uliftIntHomologyIso T k) z)
  exact hConv.symm.trans (congrArg (fun x : ℤ => (x : ℚ)) haEval)

end HodgeAtoms
