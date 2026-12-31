module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth
public import Hironaka.Manifold.Submanifold.Defs
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.relative_dimension_d_pure_affine_charts.nonempty_affine_opens_pure_dimension_d_public.irreducible_pure_dimensional_of_topologicalKrullDim
public section
namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Topology
open scoped Topology

/-- The exceptional divisor of the blow-up is a closed complex submanifold of codimension one.
The analytic assertion is given by the existing closed-immersion theorem applied to the blow-up
and its exceptional divisor. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold"]
theorem exceptionalDivisorSubmanifold
    (X : SmoothProjectiveComplexVariety)
    (n r : ℕ)
    [ConnectedSpace X.scheme]
    [AlgebraicGeometry.IsSeparated X.structureMap]
    [AlgebraicGeometry.FiniteType X.structureMap]
    [AlgebraicGeometry.SmoothOfRelativeDimension n X.structureMap]
    (hXdim : topologicalKrullDim X.scheme = (n : WithBot ℕ∞))
    (Z : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral Z.subscheme]
    [ConnectedSpace Z.subscheme]
    [Nonempty Z.subscheme]
    [AlgebraicGeometry.SmoothOfRelativeDimension (n - r)
      (Z.subschemeι ≫ X.structureMap)]
    (hZdim : topologicalKrullDim Z.subscheme =
      ((n - r : ℕ) : WithBot ℕ∞))
    (hr : 2 ≤ r) (hrn : r ≤ n) (hZX : Z ≠ ⊥) :
    let Y : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ) :=
      CategoryTheory.Over.mk (Z.blowUpπ ≫ X.structureMap)
    let W : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ) :=
      CategoryTheory.Over.mk
        (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap)
    let j : W ⟶ Y := CategoryTheory.Over.homMk Z.exceptionalDivisor.subschemeι rfl
    AlgebraicGeometry.Smooth (Z.blowUpπ ≫ X.structureMap) ∧
    AlgebraicGeometry.Smooth
      (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) ∧
    IsProjective (Z.blowUpπ ≫ X.structureMap) ∧
    IsProjective
      (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) ∧
    AlgebraicGeometry.IsIntegral Z.blowUp ∧
    AlgebraicGeometry.IsIntegral Z.exceptionalDivisor.subscheme ∧
    topologicalKrullDim Z.blowUp = (n : WithBot ℕ∞) ∧
    topologicalKrullDim Z.exceptionalDivisor.subscheme =
      ((n - 1 : ℕ) : WithBot ℕ∞) ∧
    ∃ (hYchart : ChartedSpace (Fin n → ℂ) (AlgebraicGeometry.ComplexPoint Y))
      (hWchart : ChartedSpace (Fin (n - 1) → ℂ) (AlgebraicGeometry.ComplexPoint W)),
      letI := hYchart
      letI := hWchart
      IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) (AlgebraicGeometry.ComplexPoint Y) ∧
      @T2Space (AlgebraicGeometry.ComplexPoint Y) Point.analyticTopology ∧
      CompactSpace (AlgebraicGeometry.ComplexPoint Y) ∧
      IsManifold (modelWithCornersSelf ℂ (Fin (n - 1) → ℂ)) (⊤ : WithTop ℕ∞)
        (AlgebraicGeometry.ComplexPoint W) ∧
      @T2Space (AlgebraicGeometry.ComplexPoint W) Point.analyticTopology ∧
      CompactSpace (AlgebraicGeometry.ComplexPoint W) ∧
      IsClosedEmbedding (AlgebraicGeometry.Point.map j) ∧
      ∃ hS : Manifold.IsClosedSubmanifold
        (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ))
        (Set.range (AlgebraicGeometry.Point.map j)) 1,
        (Module.finrank ℝ (Fin n → ℂ) = 2 * n) ∧
        (Module.finrank ℝ (Fin (n - 1) → ℂ) = 2 * (n - 1)) ∧
        (Module.finrank ℝ (Fin n → ℂ) -
          Module.finrank ℝ (Fin (n - 1) → ℂ) = 2) := by
  let Y : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ) :=
    CategoryTheory.Over.mk (Z.blowUpπ ≫ X.structureMap)
  let W : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ) :=
    CategoryTheory.Over.mk
      (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap)
  let j : W ⟶ Y := CategoryTheory.Over.homMk Z.exceptionalDivisor.subschemeι rfl
  have hGeom :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.{0}
      X n r hXdim Z hZdim hr hrn hZX
  rcases hGeom with
    ⟨_, _, _, hBlowupSmooth, _, hBlowupIntegral, hBlowupDim, _, hDivSmooth,
      hDivProjective, hDivDim, _, _, hDivIntegral, hDivIrred, _, _⟩
  have hBlowupProjectivity :=
    HodgeAtoms.blowup_projectivity (X := CategoryTheory.Over.mk X.structureMap) Z
  have hBlowupIrred : IrreducibleSpace Y.left := by
    have hInt : AlgebraicGeometry.IsIntegral Y.left := by
      change AlgebraicGeometry.IsIntegral Z.blowUp
      exact hBlowupIntegral
    letI : AlgebraicGeometry.IsIntegral Y.left := hInt
    exact AlgebraicGeometry.irreducibleSpace_of_isIntegral Y.left
  have hPureY : TauCeti.IsPureDimensional n Y.left := by
    exact irreducible_pure_dimensional_of_topologicalKrullDim Y.left n
      hBlowupIrred hBlowupDim
  have hPureW : TauCeti.IsPureDimensional (n - 1) W.left :=
    irreducible_pure_dimensional_of_topologicalKrullDim W.left (n - 1) hDivIrred hDivDim
  letI : IsProjective Y.hom := hBlowupProjectivity.2
  letI : IsProjective W.hom := hDivProjective
  letI : AlgebraicGeometry.Smooth Y.hom := hBlowupSmooth
  letI : AlgebraicGeometry.Smooth W.hom := hDivSmooth
  letI : AlgebraicGeometry.IsClosedImmersion j.left := by
    change AlgebraicGeometry.IsClosedImmersion Z.exceptionalDivisor.subschemeι
    infer_instance
  have hAnalytic :=
    HodgeAtoms.closed_immersion_submanifold Y W j n 1 (by omega) hPureY hPureW
  have hRest :
      AlgebraicGeometry.Smooth
          (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) ∧
        IsProjective (Z.blowUpπ ≫ X.structureMap) ∧
        IsProjective
          (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) ∧
        AlgebraicGeometry.IsIntegral Z.blowUp ∧
        AlgebraicGeometry.IsIntegral Z.exceptionalDivisor.subscheme ∧
        topologicalKrullDim Z.blowUp = (n : WithBot ℕ∞) ∧
        topologicalKrullDim Z.exceptionalDivisor.subscheme =
          ((n - 1 : ℕ) : WithBot ℕ∞) ∧
        ∃ (hYchart : ChartedSpace (Fin n → ℂ) (AlgebraicGeometry.ComplexPoint Y))
          (hWchart : ChartedSpace (Fin (n - 1) → ℂ) (AlgebraicGeometry.ComplexPoint W)),
          letI := hYchart
          letI := hWchart
          IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞)
            (AlgebraicGeometry.ComplexPoint Y) ∧
          @T2Space (AlgebraicGeometry.ComplexPoint Y) Point.analyticTopology ∧
          CompactSpace (AlgebraicGeometry.ComplexPoint Y) ∧
          IsManifold (modelWithCornersSelf ℂ (Fin (n - 1) → ℂ)) (⊤ : WithTop ℕ∞)
            (AlgebraicGeometry.ComplexPoint W) ∧
          @T2Space (AlgebraicGeometry.ComplexPoint W) Point.analyticTopology ∧
          CompactSpace (AlgebraicGeometry.ComplexPoint W) ∧
          IsClosedEmbedding (AlgebraicGeometry.Point.map j) ∧
          ∃ hS : Manifold.IsClosedSubmanifold
            (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ))
            (Set.range (AlgebraicGeometry.Point.map j)) 1,
            (Module.finrank ℝ (Fin n → ℂ) = 2 * n) ∧
            (Module.finrank ℝ (Fin (n - 1) → ℂ) = 2 * (n - 1)) ∧
            (Module.finrank ℝ (Fin n → ℂ) -
              Module.finrank ℝ (Fin (n - 1) → ℂ) = 2) := by
    refine ⟨hDivSmooth, hBlowupProjectivity.2, hDivProjective, hBlowupIntegral,
      hDivIntegral, hBlowupDim, hDivDim, ?_⟩
    rcases hAnalytic with
      ⟨hT2Y, hSCY, hT2W, hSCW, hWchart,
        ⟨hWmanifoldNE, _, hYchart, ⟨hYmanifold, _, hClosedEmbedding, hSdata⟩⟩⟩
    rcases hWmanifoldNE with ⟨hWmanifold⟩
    rcases hSdata with ⟨hS, hSdata⟩
    rcases hSdata with ⟨e, hE⟩
    rcases hE with ⟨_, _, _, _, hRankY, hRankW, hRankDiff, hCompact⟩
    letI : AlgebraicGeometry.IsProper Y.hom := by infer_instance
    rcases hCompact with ⟨hCompactY, hCompactW⟩
    refine ⟨hYchart, hWchart, ?_⟩
    letI := hYchart
    letI := hWchart
    exact ⟨hYmanifold, hT2Y, hCompactY, hWmanifold, hT2W, hCompactW,
      hClosedEmbedding, hS, hRankY, hRankW, hRankDiff⟩
  exact ⟨hBlowupSmooth, hRest⟩

end HodgeAtoms
