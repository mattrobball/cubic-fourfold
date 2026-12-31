module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_line_twist_class
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_class_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import TauCeti.Algebra.Polynomial.Laurent.TensorProduct
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Tactic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open AlgebraicTopology QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

/-- Normal line at infinity has zero Chern class and character minus one. -/
theorem sourceLineNormal_data (X : SmoothProjectiveComplexVariety)
    [SecondCountableTopology (ComplexPoint X.over)]
    [SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom] :
    let V : ({-1} : Finset ℤ) → FiniteLocallyFreeSheaf X.scheme :=
      fun _ => FiniteLocallyFreeSheaf.free X.scheme PUnit
    let L := FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.free X.scheme PUnit)
    (∃ line : InvertibleSheaf X.scheme, ∀ i, Nonempty
      ((V i).obj ≅ ((InvertibleSheaf.toFiniteLocallyFree X.scheme).obj line).obj)) ∧
    gradedBundleEquivariantEulerClass X {-1} V = -1 * LaurentPolynomial.T 1 ∧
    DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint X.over)))
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2
        ((integralCoefficientMap (TopCat.of (ComplexPoint X.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X.over)) 2).hom
            (algebraicLineBundleFirstChernClass X.over (TopologicalSpace.dim X.over.left) L)))) =
        (0 : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) ∧
    ∀ d : effectiveNumericalCurveClasses X.structureMap,
      degreeOnNumericalQuotient X.over.hom L d.val = 0 := by
  classical
  intro V L
  let U := FiniteLocallyFreeSheaf.free X.scheme PUnit
  let B : FiniteLocallyFreeSheaf.FixedRank X.scheme 1 :=
    ⟨U, (FiniteLocallyFreeSheaf.isConstantRank_iff U 1).mpr fun x => by
      rw [show U.rank x = Nat.card PUnit from FiniteLocallyFreeSheaf.rank_free_apply PUnit x,
        Nat.card_unique]⟩
  let e := InvertibleSheaf.trivialIsoFree X.scheme
  let e₁ := (FiniteLocallyFreeSheaf.determinantOneIso X.scheme).app B
  let e₂ := FiniteLocallyFreeSheaf.detIsoDeterminant B
  let i := (Scheme.Modules.isFiniteLocallyFree X.scheme).ι
  have iso : Nonempty (L.obj ≅ (InvertibleSheaf.trivial X.scheme).obj) :=
    ⟨i.mapIso ((InvertibleSheaf.toFiniteLocallyFree X.scheme).mapIso e₂ ≪≫ e₁ ≪≫ e.symm)⟩
  have hc : algebraicLineBundleFirstChernClass X.over (TopologicalSpace.dim X.over.left) L = 0 :=
    (algebraicLineBundleFirstChernClass_of_iso X.over _ iso).trans
      (algebraicLineBundleFirstChernClass_trivial X.over _)
  refine ⟨⟨InvertibleSheaf.trivial X.scheme, fun _ => ⟨i.mapIso e.symm⟩⟩, ?_, ?_, ?_⟩
  · have hW : (0 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
    have hfac : equivariantEulerFactor (-1 : ℤ) 1 = -LaurentPolynomial.T 1 := by
      rw [equivariantEulerFactor_def]
      simp
    ext p : 1
    rw [← laurentTensorCoeff_equivariantEulerClass X hW V p]
    unfold V
    rw [equivariantEulerClass_free_singleton X (-1) hW, hfac,
      TauCeti.laurentTensorCoeff_tmul_apply]
    rw [show (-1 : LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) =
      LaurentPolynomial.C (-1) by rw [map_neg, map_one], LaurentPolynomial.coeff_C_mul_T]
    by_cases h : p = 1
    · subst p; simp
    · simp [h, Ne.symm h]
  · erw [hc, map_zero, map_zero, map_zero, map_zero]
  · intro d
    have : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    have : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    obtain ⟨α, hα⟩ := QuotientAddGroup.mk'_surjective
      (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.over.hom L).ker) d.val
    have hnd := numericalPairingDegreeRational X.over (TopologicalSpace.dim X.over.left) L α
    dsimp only at hnd
    have hρQ_det : ((integralCoefficientMap (TopCat.of (ComplexPoint X.over)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X.over)) 2).hom
          (algebraicLineBundleFirstChernClass X.over (TopologicalSpace.dim X.over.left) L))) = 0 := by
      rw [hc]; simp
    rw [hρQ_det] at hnd
    have hkron := mixedKroneckerPairing_rat_apply (TopCat.of (ComplexPoint X.over)) 2 0
      (((projectiveCycleClass X.over 1).toAddMonoidHom.comp
        (((TensorProduct.mk ℤ ℚ (Chow.ChowGroup X.over.left 1)) 1).toAddMonoidHom.comp
          (cycleClass.comp (AddSubgroup.inclusion
            (show oneCycleGroup X.scheme ≤ cyclesOfDimension X.scheme 1 from
              fun _ hZ => mem_cyclesOfDimension_iff.mpr
                (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))))) α)
    have h0eq : (0 : ℚ) = ((oneCyclePairing X.over.hom L α : ℤ) : ℚ) := by
      rw [← hnd]
      have h0k : (0 : ℚ) = (((TopCat.of (ComplexPoint X.over)).singularKronecker
          (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 0).hom
        (((projectiveCycleClass X.over 1).toAddMonoidHom.comp
          (((TensorProduct.mk ℤ ℚ (Chow.ChowGroup X.over.left 1)) 1).toAddMonoidHom.comp
            (cycleClass.comp (AddSubgroup.inclusion
              (show oneCycleGroup X.scheme ≤ cyclesOfDimension X.scheme 1 from
                fun _ hZ => mem_cyclesOfDimension_iff.mpr
                  (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))))) α)) := by
        rw [map_zero]
        rfl
      exact h0k.trans hkron.symm
    have hpair0 : oneCyclePairing X.over.hom L α = 0 := by exact_mod_cast h0eq.symm
    have hmk := degreeOnNumericalQuotient_mk X.over.hom L α
    rw [hα, hpair0] at hmk
    exact hmk

end HodgeAtoms
