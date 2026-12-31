module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.source_map_injective

/-- The tangent determinant degree of a pushed-forward curve class splits into the tangent degree
of the center and the determinant degree of its normal bundle. -/
@[blueprint "center_tangent_degree_relation"]
theorem centerTangentDegreeRelation
    (X Z : SmoothProjectiveComplexVariety)
    (i : Z.scheme ⟶ X.scheme) [IsClosedImmersion i]
    (hbase : i ≫ X.structureMap = Z.structureMap)
    (r : ℕ)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual i.conormal.obj))
    (c : effectiveNumericalCurveClasses Z.over.hom) :
    Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
      Z.over (TopologicalSpace.dim Z.over.left) c +
      2 *
      degreeOnNumericalQuotient Z.over.hom
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) c.1 =
    Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
      X.over (TopologicalSpace.dim X.over.left)
      (numericalInclusionPushforward i hbase c) := by
  letI : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
  letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨Z.structureMap⟩
  letI : IsProper (X.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.structureMap)
  letI : IsProper (Z.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap)
  let detX := tangentDeterminant (R := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left)
  let detZ := tangentDeterminant (R := ℂ) (X := Z.scheme) (TopologicalSpace.dim Z.over.left)
  have hgradeZ :
      Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
        Z.over (TopologicalSpace.dim Z.over.left) c =
      2 * degreeOnNumericalQuotient Z.over.hom detZ c.1 := by
    change Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
      (k := ℂ) (X := Z.scheme) (TopologicalSpace.dim Z.over.left) 0 (c.1, 0) = _
    simp [Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials,
      detZ, tangentDeterminant]; rfl
  have hgradeX :
      Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
        X.over (TopologicalSpace.dim X.over.left) (numericalInclusionPushforward i hbase c) =
      2 * degreeOnNumericalQuotient X.over.hom detX
        (numericalInclusionPushforward i hbase c).1 := by
    change Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
      (k := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left) 0
      ((numericalInclusionPushforward i hbase c).1, 0) = _
    simp [Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials,
      detX, tangentDeterminant]; rfl
  have hdet : Nonempty (
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj detX ≅
        TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct detZ
          ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)) := by
    exact centerTangentDeterminantIso X Z i r N hN
  have hdegree :
      degreeOnNumericalQuotient Z.over.hom
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj detX) c.1 =
        degreeOnNumericalQuotient Z.over.hom detZ c.1 +
          degreeOnNumericalQuotient Z.over.hom
            ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) c.1 := by
    obtain ⟨hdet⟩ := hdet
    obtain ⟨htensor, hiso, hdual, hpow, htriv⟩ :=
      numericalDegreeTensorAdditive (f := Z.over.hom)
    calc
      _ = degreeOnNumericalQuotient Z.over.hom
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct detZ
            ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)) c.1 :=
        hiso _ _ ⟨hdet⟩ c.1
      _ = _ := htensor _ _ c.1
  have hproj : degreeOnNumericalQuotient Z.over.hom
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj detX) c.1 =
      degreeOnNumericalQuotient X.over.hom detX (numericalInclusionPushforward i hbase c).1 := by
    simpa [numericalInclusionPushforward] using
      HodgeAtoms.quotientProjectionFormula (v := Z.over.hom) (w := X.over.hom) i hbase detX c.1
  rw [hgradeZ, hgradeX]
  calc
    2 * degreeOnNumericalQuotient Z.over.hom detZ c.1 +
        2 * degreeOnNumericalQuotient Z.over.hom
          ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) c.1 =
      2 * degreeOnNumericalQuotient Z.over.hom
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj detX) c.1 := by
          rw [hdegree]
          ring
    _ = 2 * degreeOnNumericalQuotient X.over.hom detX
        (numericalInclusionPushforward i hbase c).1 := by rw [hproj]

end HodgeAtoms
