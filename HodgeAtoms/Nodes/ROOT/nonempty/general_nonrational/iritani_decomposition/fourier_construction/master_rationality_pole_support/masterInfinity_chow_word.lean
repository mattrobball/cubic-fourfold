module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients.finite_homological_support
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3»
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_lines
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_divisor_stages
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinity_gysin_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinity_exact_contact
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open CartesianMonoidalCategory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped BigOperators MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

set_option pp.maxSteps 1200 in
set_option backward.isDefEq.respectTransparency false in
theorem masterInfinity_chow_word
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj gKir
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction gKir
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul gKir
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    let E : BorelCohomologyRing (ComplexPoint W.over) ℂ := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim gKir).2.1 1
    ∀ (δ : effectiveNumericalCurveClasses W.structureMap) (n : ℕ),
    let P := fun k : ℕ => ∃ e : lat.2.1.1,
      lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val) =
        (0, ![(k : ℤ), -(k : ℤ), 0]) + e.val
    ∀ β : representedStableMapNumericalFiber W δ,
      ∃ (K : Finset ℕ) (_ : 0 ∉ K) (_ : ∀ r ∈ K, P r) (l e : ℕ) (N : ℕ → ℕ),
        ∀ (st : ℕ), 2 ≤ st → ∀ (F : FiniteBorelDescendantStage PUnit.{1} (n + 2) st (2 * st)
      (borelApproximation (ComplexPoint W.over) st) (borelApproximation PUnit.{1} st)),
          IsGeometricStableMapBorelStage W (n + 2) β.val.2 st F →
          ∃ O : ContactStageOperators F
      (borelStageRestriction (ComplexPoint W.over) st E)
      (borelStageRestriction (ComplexPoint W.over) st (borelLambda (ComplexPoint W.over) ℂ)), O.divisor.op * O.weight.op ^ l * O.psi ^ e *
      ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ N r).prod = 0 := by
  intro W lat E δ n P β
  let _ : IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : IsProjective X.over.hom := X.projective
  obtain ⟨hI, lin, A, _, hlin, _, _, hE, _⟩ := masterInfinity_contact_gysin X I r hr hcodim gKir
  obtain ⟨hcl, heq, _⟩ := (seidelMasterFixedNormalData X.over I r hr hcodim gKir).1
  obtain ⟨hβ, he⟩ := (mem_representedStableMapNumericalFiber W δ β.val).mp β.property
  rw [he] at hβ
  have stages := @contact_divisor_stages (masterEquivariantTarget X I) gKir.action (n+1) β.val.2 gKir.infinityComponent.left.ker
    hI ⟨X.over, gKir.infinityComponent, hcl, rfl, heq⟩
    lin hlin A P (masterTarget_continuousSMul gKir) E hE
    (fun j hj ξ => master_infinity_effective_of_exact_contact X I r hr hcodim gKir δ (n := n+2) (β := β.val.2) ξ hβ
      (Fin.last (n+1)) j hj hI)
  exact stages.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ hw => ⟨fun _ => 1, hw⟩

end HodgeAtoms
