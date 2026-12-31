module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.tangent.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.tangent.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.pullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree.api
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.ordinary_apply.api

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open scoped AlgebraicGeometry MonObj
namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "C₂" => ModuleCat.of ℂ ℂ
local notation "pb" => TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂)

/-- An invertible sheaf on a Seidel variety yields a common additive functional measuring
section degrees and the degrees of ordinary curves in the zero fibre. -/
theorem SeidelVariety.exists_ample_character {k : ℤ} (hk : k = 1 ∨ k = -1)
    {Y : SmoothProjectiveComplexVariety} [ModObj (T₁).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (action : IsRankOneTorusAction Y)
    (desc : let B := borelApproximation (ComplexPoint Y.over) 2
            let H := borelGeneratedCurveSubgroup Y.over
            let K := equivariantDivisorPairingKernel (ComplexPoint Y.over) H
            ∀ ξB : B.singularCohomology C₂ ℂ C₂ 2,
              ∃ χ : EquivariantNumericalCurveGroup Y.over →+ ℂ, ∀ b : H,
                χ (QuotientAddGroup.mk' K b) =
                  (B.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξB).hom
                    (integralToComplexHomology B 2 b.val))
    (L : InvertibleSheaf E.variety.scheme) :
    ∃ (j : Y.over ⟶ E.variety.over),
      (∀ y : ComplexPoint Y.over, Point.map j y =
        E.points (seidelFibreZero k (ComplexPoint Y.over) y)) ∧
      ∃ χ : EquivariantNumericalCurveGroup Y.over →+ ℂ,
        (∀ ε sec, E.IsSectionClass ε sec →
          (degreeOnNumericalQuotient E.variety.structureMap L ε.1 : ℂ) = χ sec) ∧
        ∀ (q : effectiveNumericalCurveClasses Y.structureMap)
          (b : ↥(projectiveEffectiveCurveHomology Y.over)),
          integralToNumericalCurveClass Y.over b = q.val →
            (degreeOnNumericalQuotient Y.structureMap
              ((InvertibleSheaf.pullback j.left).obj L) q.1 : ℂ) =
              χ (ordinaryEquivariantCurveClass Y.over b) := by
  let _ := ComplexPoint.secondCountableTopology Y.over
  let _ := ComplexPoint.secondCountableTopology E.variety.over
  let X := TopCat.of (ComplexPoint E.variety.over)
  let Z := TopCat.of (ComplexPoint Y.over)
  let B := borelApproximation (ComplexPoint Y.over) 2
  let e := TopologicalSpace.dim E.variety.over.left
  let d := TopologicalSpace.dim Y.over.left
  have : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.over.hom)
  have : SmoothOfRelativeDimension e (E.variety.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension e E.variety.over.hom)
  let ξ := complexIntegralClass X 2 (algebraicLineBundleFirstChernClass E.variety.over e L)
  obtain ⟨eta, heta, hf⟩ := E.exists_borel_two_lift hk ξ
  obtain ⟨χ, hχ⟩ := desc eta
  have hχ' (b : borelGeneratedCurveSubgroup Y.over) :
      χ (QuotientAddGroup.mk b) =
        (B.singularKronecker (R := C₂) (M := C₂) ℂ 2 eta).hom
          (integralToComplexHomology B 2 b.val) := hχ b
  have nat (A : TopCat.{0}) (f : A ⟶ B) (b : Singular.Homology ℤ A 2) :
      (A.singularKronecker (R := C₂) (M := C₂) ℂ 2 ((pb f 2).hom eta)).hom
        (integralToComplexHomology A 2 b) =
      (B.singularKronecker (R := C₂) (M := C₂) ℂ 2 eta).hom
        (integralToComplexHomology B 2
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map f).hom b)) :=
    singularKronecker_integralToComplexHomology_naturality f eta b
  obtain ⟨j, hj, -⟩ := E.fibreZero_pullback_tangentDeterminant action
  refine ⟨j, hj, χ, ?_, ?_⟩
  · rintro ε sec hsec
    obtain ⟨φ, hφ, c, hc, -, hm, rfl⟩ := (E.isSectionClass_iff ε sec).mp hsec
    have h := nat X (E.toBorel φ hφ) (IntegralKronecker.homologyComparison X 2 c)
    rw [heta φ hφ] at h
    rw [hχ']
    have hpair : (degreeOnNumericalQuotient E.variety.structureMap L ε.1 : ℂ) =
        (X.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξ).hom
          (integralToComplexHomology X 2 (IntegralKronecker.homologyComparison X 2 c)) := by
      obtain ⟨n, F, hF⟩ := hc
      have hp : degreeOnNumericalQuotient E.variety.structureMap L ε.1 =
          (X.integralKronecker 2
            ((X.integralCohomologyEquiv 2).symm
              ((cochainModelComparison ℤ X 2).hom
                (algebraicLineBundleFirstChernClass E.variety.over e L))))
            (IntegralKronecker.homologyComparison X 2 c) :=
        (congrArg (degreeOnNumericalQuotient E.variety.structureMap L) hF).symm.trans
          (stableMapPointImageCycle_pairing E.variety.over e L F)
      rw [IntegralKronecker.pairing_eq_singularKronecker] at hp
      rw [hp, singularKronecker_complexIntegralClass_integralToComplexHomology]
      rfl
    exact hpair.trans h
  · intro q b hb
    let f := borelFibreInclusion (ComplexPoint Y.over) 2
    have hj' : ∀ y, (TopCat.ofHom (Point.continuousMap j)) y =
        E.points (seidelFibreZero k (ComplexPoint Y.over) y) := fun y => hj y
    have he : (pb f 2).hom eta =
        complexIntegralClass Z 2
          (algebraicLineBundleFirstChernClass Y.over d ((InvertibleSheaf.pullback j.left).obj L)) := by
      rw [hf (TopCat.ofHom (Point.continuousMap j)) hj']
      dsimp only [ξ]
      rw [complexIntegralClass_singularCohomologyMap,
        algebraicLineBundleFirstChernClass_pullback Y.over E.variety.over d e j L]
    have h := nat Z f (IntegralKronecker.homologyComparison Z 2 b.val)
    rw [he] at h
    have hpairY : (degreeOnNumericalQuotient Y.structureMap
          ((InvertibleSheaf.pullback j.left).obj L) q.1 : ℂ) =
        (Z.singularKronecker (R := C₂) (M := C₂) ℂ 2
          (complexIntegralClass Z 2
            (algebraicLineBundleFirstChernClass Y.over d
              ((InvertibleSheaf.pullback j.left).obj L)))).hom
          (integralToComplexHomology Z 2 (IntegralKronecker.homologyComparison Z 2 b.val)) := by
      show (degreeOnNumericalQuotient Y.over.hom ((InvertibleSheaf.pullback j.left).obj L)
          q.val : ℂ) = _
      have hp : degreeOnNumericalQuotient Y.over.hom ((InvertibleSheaf.pullback j.left).obj L)
            q.val =
          (Z.integralKronecker 2
            ((Z.integralCohomologyEquiv 2).symm
              ((cochainModelComparison ℤ Z 2).hom
                (algebraicLineBundleFirstChernClass Y.over d
                  ((InvertibleSheaf.pullback j.left).obj L)))))
            (IntegralKronecker.homologyComparison Z 2 b.val) := by
        rw [← hb, ← homologicalCurveDegree_eq_degreeOnNumericalQuotient,
          homologicalCurveDegree_apply, NumericalDivisorClass.complexHomologyPairing_mk]
        rfl
      rw [IntegralKronecker.pairing_eq_singularKronecker] at hp
      rw [hp, singularKronecker_complexIntegralClass_integralToComplexHomology]
      rfl
    obtain ⟨hcB, hmk⟩ := ordinaryEquivariantCurveClass_mem_borelGenerated Y.over b
    rw [← hmk, hχ']
    exact hpairY.trans h

end HodgeAtoms
