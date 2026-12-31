module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.def.integral_line_first_chern_class
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.«kernel_torsion_evaluation_chern_comparison.integralLineFirstChernClass_spanModel_eq_eulerClass_choose»
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.«kernel_torsion_evaluation_chern_comparison.borelAssociatedLineBundle_fibreInclusion_fiberwise»
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup

public section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- Chern comparison for one given equivariant line bundle: the stage-two Borel associated
line bundle of an equivariant complex line bundle `L` has an integral first Chern class whose
restriction along the Borel fibre inclusion is the ordinary integral first Chern class of `L`,
and whose complexification, in the coefficient model of the span lemma, is exactly the
equivariant first Chern class of `L`. -/
@[blueprint "master_numerical_pairing_kernel.kernel_torsion_evaluation_chern_comparison"]
theorem masterNumericalPairingKernel_kernelTorsionEvaluation_chernComparison
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    ∃ b : (borelApproximation Y 2).integralCohomology 2,
      (TopCat.of Y).integralCohomologyEquiv 2
          (TopCat.singularCohomologyMap (borelFibreInclusion Y 2) 2 b) =
        integralLineFirstChernClass Y ℂ L (Module.finrank_self ℂ) ∧
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℤ (borelApproximation Y 2)).1).inv ≫
            (singularCoefficientChange (Int.castRingHom ℂ) (borelApproximation Y 2)).1.2 2 ≫
            (ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)).map
              (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℂ (borelApproximation Y 2)).1)).hom).hom
          ((borelApproximation Y 2).integralCohomologyEquiv 2 b)) =
        -equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont := by
  let Z := borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2
  let c : (borelApproximation Y 2).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
    integralLineFirstChernClass (borelApproximation Y 2) ℂ Z.Fiber (Module.finrank_self ℂ)
  let b : (borelApproximation Y 2).integralCohomology 2 :=
    ((borelApproximation Y 2).integralCohomologyEquiv 2).symm c
  refine ⟨b, ?_, ?_⟩
  · -- Restriction clause
    have hnat :=
      TopCat.integralCohomologyEquiv_naturality (X := TopCat.of Y)
        (borelFibreInclusion Y 2) 2 b
    have hc : (borelApproximation Y 2).integralCohomologyEquiv 2 b = c :=
      LinearEquiv.apply_symm_apply _ _
    rw [hnat, hc]
    exact borelAssociatedLineBundle_fibreInclusion_fiberwise Y L ρ hρ_one hρ_mul hρ_cont 2
  · -- Complexification clause
    have hc : (borelApproximation Y 2).integralCohomologyEquiv 2 b = c :=
      LinearEquiv.apply_symm_apply _ _
    rw [hc]
    exact integralLineFirstChernClass_spanModel_eq_eulerClass_choose
      Y L ρ hρ_one hρ_mul hρ_cont

end HodgeAtoms
