module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.constant_map_euler_degree
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusFactorization
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Weighting.FibreSumTerm
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates
import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- On a rational curve the projection is constant or has finite fibres. -/
theorem seidelProjectionFiniteOrVertical {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (f : P₁ ⟶ E.variety.over) :
    let a := fun x : ComplexPoint P₁ => E.points.symm (Point.continuousMap f x)
    let π := seidelProjection k (ComplexPoint Y.over)
    (∀ x y, π (a x) = π (a y)) ∨
      (∀ v : SeidelVector, {x | π (a x) = Projectivization.mk' ℂ v}.Finite) := by
  intro a π
  obtain ⟨u,hu⟩ := seidelAlgebraicProjection E
  obtain ⟨e,he⟩ := projectiveLineCoordinateHomeomorph 1
  let g := f ≫ u
  have hg (x : ComplexPoint P₁) : Point.map g x = e (π (a x)) := by
    rw [he]
    exact (Category.assoc x f u).symm.trans (hu (Point.map f x))
  letI : (P₁).left.Over S := ⟨(P₁).hom⟩
  have hP : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
  have pp : IsProper (P₁).hom := ProjectiveSpace.toBaseProper _ _
  have pg : IsProper g.left := by
    have : IsProper (g.left ≫ (P₁).hom) := by rw [g.w]; exact pp
    exact IsProper.of_comp g.left (P₁).hom
  by_cases hc : ∃ y, ∀ x, g.left x = y
  · left
    obtain ⟨z,hz⟩ := hc
    intro x y
    apply e.injective
    rw [← hg, ← hg]
    apply ComplexPoint.underlying_injective_of_locallyOfFiniteType
    rw [Point.underlying_map, Point.underlying_map, hz, hz]
  right
  have cp : Stacks.AlgebraicGeometry.IsCurve ℂ (P₁).hom :=
    { toIsVariety := { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
                       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
      topologicalKrullDim_eq_one := AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ }
  have hdom := Stacks.AlgebraicGeometry.isDominant_of_not_constant ℂ (P₁).hom (P₁).hom g.left hc
  have ho : g.left.IsOver S := ⟨g.w⟩
  have hf := AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver (k := ℂ) g.left
  intro v
  have hfin := g.left.finite_preimage_singleton (Point.underlying (e (Projectivization.mk' ℂ v)))
  have hi : Function.Injective (fun x : ComplexPoint P₁ => Point.underlying x) :=
    ComplexPoint.underlying_injective_of_locallyOfFiniteType
  apply (hfin.preimage hi.injOn).subset
  intro x hx
  change g.left (Point.underlying x) = _
  rw [← Point.underlying_map, hg, show π (a x) = _ from hx]

end HodgeAtoms
