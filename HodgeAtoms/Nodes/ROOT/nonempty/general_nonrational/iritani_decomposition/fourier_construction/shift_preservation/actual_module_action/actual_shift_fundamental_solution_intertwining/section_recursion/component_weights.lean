module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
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
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalX
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalZ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalXt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open AlgebraicGeometry.ComplexProjectiveSpace
open Opposite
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
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
attribute [local instance high] SubMulAction.mulAction

include r hr hcodim in
/-- Each fixed component of the master space has a normal bundle with weights `-1` and `1` only. -/
@[blueprint "HodgeAtoms.seidelMasterComponent_normalWeights"]
theorem seidelMasterComponent_normalWeights (j : Fin 3) :
    ∃ (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1)
      (Wt : Finset ℤ) (_ : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
      letI : ModObj (T).X (W[X, I]).over := g.action
      IsNormalWeightDecomposition W[X, I] F (e.hom ≫ Fc[g, j].2) Wt V := by
  generalize hFc : seidelMasterComponent g
      ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j) = Fc0
  fin_cases j
  · have hFc0 : Fc0 = ⟨X.over, g.infinityComponent⟩ := by
      rw [← hFc]
      simp [seidelMasterComponent_eq]
    subst hFc0
    refine ⟨X, Iso.refl _, {-1}, by decide,
      fun _ => FiniteLocallyFreeSheaf.free X.scheme PUnit, ?_⟩
    have h := (masterFixedNormalX X I r hr hcodim g).2
    rw [← Category.id_comp g.infinityComponent] at h
    exact h
  · have hFc0 : Fc0 = ⟨Zc[X.over, I], g.centerComponent⟩ := by
      rw [← hFc]
      simp [seidelMasterComponent_eq]
    subst hFc0
    exact ⟨_, _, {-1, 1}, Finset.Subset.refl _, _, (masterFixedNormalZ X I r hr hcodim g).2⟩
  · have hFc0 : Fc0 = ⟨Blc[X.over, I], g.special⟩ := by
      rw [← hFc]
      simp [seidelMasterComponent_eq]
    subst hFc0
    refine ⟨smoothCenterBlowupVariety X I r hr hcodim, Iso.refl _, {1}, by decide,
      fun _ => (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
        g.ordinaryCartier.toInvertibleSheaf, ?_⟩
    have h := (masterFixedNormalXt X I r hr hcodim g).2
    rw [← Category.id_comp g.special] at h
    exact h

end HodgeAtoms
