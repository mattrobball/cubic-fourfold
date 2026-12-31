module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.smooth_center_codimension
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.preserves_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_shift_intertwining

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- For a smooth integral closed center in a smooth integral projective variety,
the generic codimension is the constant displacement of point codimensions. -/
@[blueprint "master_center_codimension_of_generic"]
theorem masterCenterCodimension_of_generic
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ)
    (hgeneric : ∀ z : I.subscheme, Order.coheight z = 0 →
      Order.coheight (I.subschemeι z) = (r : ℕ∞)) :
    ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z) :=
  coheight_subscheme_add_codimension_of_smooth X.over I r hgeneric

/-- The conjugated rational shifts agree with the actual section-class operators
after homogeneous parameter localization, and the positive shift and normalized
negative shift preserve the polynomial-loop lattice. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action"]
theorem iritaniActualModuleAction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hgeneric : ∀ z : I.subscheme, Order.coheight z = 0 →
      Order.coheight (I.subschemeι z) = (r : ℕ∞))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (degree : {a : ℕ // 0 < a} → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let hcodim := masterCenterCodimension_of_generic X I r hgeneric
    let W := masterEquivariantTarget X I
    let D := effectiveNumericalCurveClasses W.structureMap
    let weight := (ampleCurveEnergy W.structureMap ω).comp (effectiveNumericalCurveClasses W.structureMap).subtype
    let incl := rationalBulkLatticeInclusion (ComplexPoint W.over) D (novikovCurveDegree W) weight degree
    let P := masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk
    let S := masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk
    P 1 = S false ∧ P (-1) = S true ∧
    (∀ f, S false (incl f) ∈ Set.range incl ∧ S true (incl f) ∈ Set.range incl) ∧
    (∀ f, P 1 (incl f) ∈ Set.range incl ∧ P (-1) (incl f) ∈ Set.range incl) := by
  intro hcodim W D weight incl P S
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let M := @equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
    (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
    (masterTarget_action_coordinates g) ω degree bulk hbulk
  let E := @equivariantFundamentalSolutionEquiv (masterEquivariantTarget X I)
    (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
    (masterTarget_action_coordinates g) ω degree bulk hbulk
  have hE : ∀ f, E f = M f :=
    @equivariantFundamentalSolutionEquiv_apply (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree bulk hbulk
  have conj : ∀ (k : ℤ) (b : Bool),
      (∀ f, masterRationalBulkShift X I r hr hcodim g ω degree k (M f) = M (S b f)) →
        P k = S b := by
    intro k b h
    refine LinearMap.ext fun f => ?_
    refine (masterConjugatedRationalBulkShift_apply X I r hr hcodim g ω degree bulk hbulk k f).trans ?_
    change E.symm (masterRationalBulkShift X I r hr hcodim g ω degree k (E f)) = S b f
    rw [LinearEquiv.symm_apply_eq, hE, hE]
    exact h f
  have hpos : P 1 = S false := conj 1 false fun f => LinearMap.congr_fun
    (iritaniActualShiftFundamentalSolutionIntertwining X I r hr hcodim g ω degree bulk hbulk) f
  have hneg : P (-1) = S true := conj (-1) true fun f => (LinearMap.congr_fun
    (iritaniInverseShiftIntertwining X I r hr hcodim g ω degree bulk hbulk) f).symm
  have hmem : ∀ (b : Bool) f, S b (incl f) ∈ Set.range incl := fun b f =>
    masterLocalizedSeidelShift_mem_range X I r hr hcodim g ω degree bulk hbulk b f
  refine ⟨hpos, hneg, fun f => ⟨hmem false f, hmem true f⟩, fun f => ?_⟩
  rw [hpos, hneg]
  exact ⟨hmem false f, hmem true f⟩

end HodgeAtoms
