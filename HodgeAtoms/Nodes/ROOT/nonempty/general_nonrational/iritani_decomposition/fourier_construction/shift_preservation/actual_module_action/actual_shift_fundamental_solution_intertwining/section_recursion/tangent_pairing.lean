module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.point_fiber_degree_eq_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_stable_degree
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
attribute [local instance high] SubMulAction.mulAction

open AlgebraicGeometry.ComplexProjectiveSpace
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- For a pointed genus-zero stable map over the complex point the tangent first Chern number of its homology class equals the degree of the anticanonical bundle on its image cycle. -/
theorem tangentChernPairingMarkedMap (Y : SmoothProjectiveComplexVariety)
    (n : ℕ) (s : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    let Ldet : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme :=
      ⟨(ihom (canonicalSheaf Y.over
          (TopologicalSpace.dim Y.over.left))).obj
          (SheafOfModules.unit Y.over.left.ringCatSheaf),
        (determinant_tangent_iso_dual_canonical Y.over
          (TopologicalSpace.dim Y.over.left)).2⟩
    ∀ f : Stack.GenusZeroStableMap Y.over n s pt₀,
      (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).2.2 s =
        oneCyclePairing Y.structureMap Ldet
          (markedMapPointImageCycle Y.structureMap f.toStableMap.obj) := by
  intro _ f
  classical
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))))
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  have hnum : integralToNumericalCurveClass Y.over
        ⟨s, stableMap_mem_projectiveEffectiveCurveHomology Y f⟩ =
      QuotientAddGroup.mk
        (markedMapPointImageCycle Y.over.hom f.toStableMap.obj) :=
    integralToNumericalCurveClass_of_stableMap Y f
  calc (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).2.2 s
      = ((TopCat.of (ComplexPoint Y.over)).singularKronecker ℤ 2
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
            (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme)
              ⟨(ihom (canonicalSheaf Y.over (TopologicalSpace.dim Y.over.left))).obj
                  (SheafOfModules.unit Y.over.left.ringCatSheaf),
                (determinant_tangent_iso_dual_canonical Y.over
                  (TopologicalSpace.dim Y.over.left)).2⟩))).hom
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 s) :=
        tangentFirstChernClass_snd_snd_apply Y.over (TopologicalSpace.dim Y.over.left) s
    _ = NumericalDivisorClass.complexHomologyPairing Y
          (NumericalDivisorClass.mk Y.structureMap
            ⟨(ihom (canonicalSheaf Y.over (TopologicalSpace.dim Y.over.left))).obj
                (SheafOfModules.unit Y.over.left.ringCatSheaf),
              (determinant_tangent_iso_dual_canonical Y.over
                (TopologicalSpace.dim Y.over.left)).2⟩) s :=
        (NumericalDivisorClass.complexHomologyPairing_mk_eq_singularKronecker Y _ s).symm
    _ = homologicalCurveDegree Y
          ⟨(ihom (canonicalSheaf Y.over (TopologicalSpace.dim Y.over.left))).obj
              (SheafOfModules.unit Y.over.left.ringCatSheaf),
            (determinant_tangent_iso_dual_canonical Y.over
              (TopologicalSpace.dim Y.over.left)).2⟩
          ⟨s, stableMap_mem_projectiveEffectiveCurveHomology Y f⟩ :=
        (homologicalCurveDegree_apply Y
          ⟨(ihom (canonicalSheaf Y.over (TopologicalSpace.dim Y.over.left))).obj
              (SheafOfModules.unit Y.over.left.ringCatSheaf),
            (determinant_tangent_iso_dual_canonical Y.over
              (TopologicalSpace.dim Y.over.left)).2⟩
          ⟨s, stableMap_mem_projectiveEffectiveCurveHomology Y f⟩).symm
    _ = degreeOnNumericalQuotient Y.over.hom
          ⟨(ihom (canonicalSheaf Y.over (TopologicalSpace.dim Y.over.left))).obj
              (SheafOfModules.unit Y.over.left.ringCatSheaf),
            (determinant_tangent_iso_dual_canonical Y.over
              (TopologicalSpace.dim Y.over.left)).2⟩
          (integralToNumericalCurveClass Y.over
            ⟨s, stableMap_mem_projectiveEffectiveCurveHomology Y f⟩) :=
        homologicalCurveDegree_eq_degreeOnNumericalQuotient Y _ _
    _ = degreeOnNumericalQuotient Y.over.hom
          ⟨(ihom (canonicalSheaf Y.over (TopologicalSpace.dim Y.over.left))).obj
              (SheafOfModules.unit Y.over.left.ringCatSheaf),
            (determinant_tangent_iso_dual_canonical Y.over
              (TopologicalSpace.dim Y.over.left)).2⟩
          (QuotientAddGroup.mk
            (markedMapPointImageCycle Y.over.hom f.toStableMap.obj)) := by
        rw [hnum]
    _ = oneCyclePairing Y.structureMap
          ⟨(ihom (canonicalSheaf Y.over (TopologicalSpace.dim Y.over.left))).obj
              (SheafOfModules.unit Y.over.left.ringCatSheaf),
            (determinant_tangent_iso_dual_canonical Y.over
              (TopologicalSpace.dim Y.over.left)).2⟩
          (markedMapPointImageCycle Y.structureMap f.toStableMap.obj) :=
        degreeOnNumericalQuotient_mk Y.over.hom _ _

end HodgeAtoms
