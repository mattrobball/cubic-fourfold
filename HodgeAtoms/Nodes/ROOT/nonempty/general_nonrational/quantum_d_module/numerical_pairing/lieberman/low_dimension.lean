module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import HodgeAtoms.Nodes.«def».geometry.ample_integral_curve_positive_euler_degree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.integral_kronecker_rational_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic


public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- In complex dimension zero, degree-two cohomology vanishes. In dimension one, the
first Chern class of an ample invertible sheaf spans complex degree-two cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.low_dimension"]
theorem liebermanLowDimension
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (hN : N ≤ 1) (A : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left) (hA : IsAmple X.left A) :
    let T := TopCat.of (ComplexPoint X)
    let ample := (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X N A))
    ∀ ξ : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      ∃ z : ℂ, ξ = z • rationalToComplexCohomology T 2 ample := by
  rcases N with _ | n
  · intro T ample ξ
    have : Subsingleton (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :=
      (topological_duality 0 X).2.2.1 2 (by decide)
    exact ⟨0, Subsingleton.elim _ _⟩
  · obtain rfl : n = 0 := by omega
    intro T ample ξ
    have hRank : Module.finrank ℂ
        (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) = 1 := by
      haveI : AlgebraicGeometry.Smooth X.hom :=
        AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) X.hom
      let htop := topological_duality 1 X
      letI : CompactSpace (ComplexPoint X) := htop.1.1.1
      have hPath : PathConnectedSpace (ComplexPoint X) := by
        rw [AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace]
        exact htop.1.1.2.1
      haveI : PathConnectedSpace (ComplexPoint X) := hPath
      have hH0 : Module.finrank ℂ
          (AlgebraicTopology.Singular.Homology ℂ T 0) = 1 :=
        TauCeti.finrank_singularHomology₀_eq_one T
      obtain ⟨hRealCharts, o, _⟩ := complexChartTauOrientation 1 (ComplexPoint X)
      letI := hRealCharts
      let μ := HodgeAtoms.coefficientFundamentalClass ℂ 2 (ComplexPoint X) o
      let cap : AlgebraicTopology.Singular.Cohomology ℂ T 2 →ₗ[ℂ]
          AlgebraicTopology.Singular.Homology ℂ T 0 :=
        (AlgebraicTopology.Singular.standardCapCohomologyLinear ℂ T 2 0).flip μ
      have hcap : Function.Bijective cap := by
        change Function.Bijective (fun α : AlgebraicTopology.Singular.Cohomology ℂ T 2 =>
          AlgebraicTopology.Singular.standardCapCohomologyLinear ℂ T 2 0 α μ)
        exact standardCap_coefficientFundamentalClass_bijective ℂ 2 0
          (ComplexPoint X) o
      have hcapRank : Module.finrank ℂ (AlgebraicTopology.Singular.Cohomology ℂ T 2) =
          Module.finrank ℂ (AlgebraicTopology.Singular.Homology ℂ T 0) :=
        (LinearEquiv.ofBijective cap hcap).finrank_eq
      let e : ∀ j : ℕ,
          (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) j).obj (Opposite.op T) ≃ₗ[ℂ]
              AlgebraicTopology.Singular.Cohomology ℂ T j :=
        fun j =>
          ((Iso.refl _).trans
            ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
      calc
        Module.finrank ℂ (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) 2) =
          Module.finrank ℂ (AlgebraicTopology.Singular.Cohomology ℂ T 2) :=
            (e 2).finrank_eq
        _ = Module.finrank ℂ (AlgebraicTopology.Singular.Homology ℂ T 0) := hcapRank
        _ = 1 := hH0
    have hChern : rationalToComplexCohomology T 2 ample ≠ 0 := by
      haveI : AlgebraicGeometry.Smooth X.hom :=
        AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) X.hom
      letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
      have hcurve : Order.krullDim (X.left : Type) = (1 : WithBot ℕ∞) := by
        simpa using AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex
          (f := X.hom) (d := 1)
      have hTopEq : topologicalKrullDim X.left = 1 := by
        rw [topologicalKrullDim_eq_krullDim, hcurve]
      have hProperC : AlgebraicGeometry.IsProper X.hom := inferInstance
      letI : AlgebraicGeometry.IsProper (X.left ↘ Spec ↧ℂ) := hProperC
      letI : X.left.IsCurveOver ℂ := ⟨hTopEq⟩
      let V : AlgebraicGeometry.SmoothProjectiveComplexVariety := ⟨X.left, X.hom⟩
      have hAdeg : 0 < TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ A := by
        have hbase : (𝟙 X.left) ≫ V.structureMap = (X.left ↘ Spec ↧ℂ) := by
          change X.hom = X.hom
          rfl
        have hpos : 0 <
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (𝟙 X.left)).obj A).eulerDegree ℂ :=
          HodgeAtoms.eulerDegree_pos_of_isAmple_restrict_integralProjectiveCurve
            V X.left (𝟙 X.left) inferInstance hbase A hA
        have hIso :
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (𝟙 X.left)).obj A).obj ≅ A.obj :=
          asIso (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId X.left).app A).hom.hom)
        rw [← TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr ℂ hIso]
        exact hpos
      have htop := topological_duality 1 X
      letI : CompactSpace (ComplexPoint X) := htop.1.1.1
      have hfinite : ∀ k : ℕ,
          FiniteDimensional ℚ
            ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
              (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology k) := by
        intro k
        haveI : IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ (ComplexPoint X) :=
          IsManifold.restrictScalars ℝ
            (inferInstance : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ (ComplexPoint X))
        exact HodgeAtoms.finiteDimensional_singularHomology_of_compactManifold
          (𝓘(ℝ, Fin 1 → ℂ)) k (ComplexPoint X)
      have hRinj :=
        (HodgeAtoms.finiteComparison_rationalToComplexCoefficients
          (ComplexPoint X) hfinite 2).2.1
      let integral : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
        (cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X 1 A)
      let cZ : AlgebraicTopology.Singular.Homology ℤ T 2 :=
        Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 X))
      let cU := (TauCeti.uliftIntHomologyIso T 2).inv cZ
      let R := ModuleCat.of ℚ ℚ
      let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
      let res := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
      let coeff : Z ⟶ res.obj R :=
        ModuleCat.ofHom
          ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
            ULift.moduleEquiv.toLinearMap)
      let cQ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj R).obj T :=
        (((res.singularHomologyFunctorObjCompIso R 2).inv.app T).hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map coeff).app T).hom
            cU))
      have hEval : (T.singularKronecker ℤ 2 integral).hom cZ =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ A :=
        HodgeAtoms.normalizedCurveDegree X A
      have hPair : ((T.singularKronecker ℤ 2 integral).hom cZ : ℚ) =
          (T.singularKronecker ℚ 2 ample).hom cQ := by
        have h := HodgeAtoms.integralKronecker_rationalCoefficients T 2 integral cU
        have hcZ : (TauCeti.uliftIntHomologyIso T 2).hom cU = cZ :=
          CategoryTheory.Iso.inv_hom_id_apply (TauCeti.uliftIntHomologyIso T 2) cZ
        rw [hcZ] at h
        simpa [cU, cQ, coeff, res, R, Z] using h
      have hAmpRat : ample ≠ 0 := by
        intro hz
        have hMapZero :
            T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2
              (0 : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) = 0 :=
          map_zero _
        have hqzero : (T.singularKronecker ℚ 2 ample).hom cQ = 0 := by
          rw [hz]
          exact congrArg
            (fun f : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj
                (ModuleCat.of ℚ ℚ)).obj T ⟶ ModuleCat.of ℚ ℚ => f.hom cQ) hMapZero
        have hcast : ((T.singularKronecker ℤ 2 integral).hom cZ : ℚ) = 0 :=
          hPair.trans hqzero
        have hdegree : (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ A : ℚ) = 0 := by
          rw [← hEval]
          exact hcast
        have hdegreeNe : (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ A : ℚ) ≠ 0 := by
          exact_mod_cast (ne_of_gt hAdeg)
        exact hdegreeNe hdegree
      let HQ := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) 2).obj (Opposite.op T)
      let HC := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) 2).obj (Opposite.op T)
      letI : Module ℚ HC := Module.compHom HC (algebraMap ℚ ℂ)
      let eQ : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 ≃ₗ[ℚ] HQ :=
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ T).1).toLinearEquiv.symm
      let eC : HC ≃ₗ[ℂ]
          T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ T).1).toLinearEquiv
      let j : HQ →ₗ[ℚ] HC := ((rationalToComplexBettiCoefficients T).1.2.1 2).hom
      have hcomplexify (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 2) :
          rationalToComplexCohomology T 2 a = eC (j (eQ a)) := rfl
      have hChern : rationalToComplexCohomology T 2 ample ≠ 0 := by
        intro hz
        have hcompzero : eC (j (eQ ample)) = eC (j 0) := by
          calc
            eC (j (eQ ample)) = rationalToComplexCohomology T 2 ample :=
              (hcomplexify ample).symm
            _ = 0 := hz
            _ = eC (j 0) := by simp
        have hjzero : j (eQ ample) = j 0 := eC.injective hcompzero
        have hqzero : eQ ample = eQ 0 := hRinj (by simpa [j] using hjzero)
        exact hAmpRat (eQ.injective hqzero)
      exact hChern
    obtain ⟨z, hz⟩ := exists_smul_eq_of_finrank_eq_one hRank hChern ξ
    exact ⟨z, hz.symm⟩

end HodgeAtoms
