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

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The projected degree detects precisely the vertical components.
In degree one the entire integral component maps isomorphically. -/
theorem projectiveLineDegreeDichotomy (C : Over S) (g : C ⟶ P₁) :
    letI : C.left.Over S := ⟨C.hom⟩
    C.left.IsCurveOver ℂ →
    let d := InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback g.left).obj projectiveLineO1)
    (d = 0 ∧ ∃ y, ∀ x, g.left x = y) ∨ (0 < d ∧ (d = 1 → IsIso g)) := by
  letI : C.left.Over S := ⟨C.hom⟩
  intro hC d
  letI : (P₁).left.Over S := ⟨(P₁).hom⟩
  have hP : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
  have sm : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  have pp : IsProper (P₁).hom := ProjectiveSpace.toBaseProper _ _
  have smoothP : Smooth (P₁).hom := SmoothOfRelativeDimension.smooth 1 _
  have pc : IsProper C.hom := inferInstanceAs (IsProper (C.left ↘ S))
  have pg : IsProper g.left := by
    have : IsProper (g.left ≫ (P₁).hom) := by rw [g.w]; exact pc
    exact IsProper.of_comp g.left (P₁).hom
  by_cases hc : ∃ y, ∀ x, g.left x = y
  · refine Or.inl ⟨?_, hc⟩
    obtain ⟨y, hy⟩ := hc
    have hy' : IsClosed ({y} : Set (P₁).left) := by
      have h : Set.range g.left = {y} := by
        change Set.range (fun x => g.left x) = _
        simp only [hy, Set.range_const]
      exact h ▸ g.left.isClosedMap.isClosed_range
    exact eulerDegree_pullback_eq_zero_of_constant C.hom (P₁).hom g.left g.w y hy' hy projectiveLineO1
  have cc : Stacks.AlgebraicGeometry.IsCurve ℂ C.hom :=
    { toIsVariety := { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
                       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
      topologicalKrullDim_eq_one := AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ }
  have cp : Stacks.AlgebraicGeometry.IsCurve ℂ (P₁).hom :=
    { toIsVariety := { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
                       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
      topologicalKrullDim_eq_one := AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ }
  have hdom := Stacks.AlgebraicGeometry.isDominant_of_not_constant ℂ C.hom (P₁).hom g.left hc
  have ho : g.left.IsOver S := ⟨g.w⟩
  have hf := AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver (k := ℂ) g.left
  have hnorm := Stacks.AlgebraicGeometry.isNormal_of_smooth_over_field (P₁).hom
  have hrel : RelativeDimensionLE 1 ((P₁).left ↘ S) :=
    inferInstanceAs (RelativeDimensionLE 1 (P₁).hom)
  have fC (i : ℕ) : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial C.left).obj i) :=
    finiteDimensional_cohomology_of_isProper ℂ C.left _ i
  have fP (i : ℕ) : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (P₁).left).obj i) :=
    finiteDimensional_cohomology_of_isProper ℂ (P₁).left _ i
  letI := fC 0
  letI := fC 1
  letI := fP 0
  letI := fP 1
  have hd : d = (g.left.residueDegree (genericPoint C.left) : ℤ) := by
    have h := LineBundleClass.eulerDegree_pullback_of_isDominant ℂ g.left
      (LineBundleClass.mk projectiveLineO1)
    rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
      LineBundleClass.eulerDegree_mk, projectiveLineO1_eulerDegree, mul_one,
      AlgebraicGeometry.Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree] at h
    exact h
  refine Or.inr ⟨?_, ?_⟩
  · rw [hd]
    exact Int.natCast_pos.mpr ((g.left.residueDegree_pos_iff _).2
      (Stacks.AlgebraicGeometry.module_finite_residueFieldMap g.left _))
  · intro h
    apply Stacks.AlgebraicGeometry.isIso_of_residueDegree_eq_one C P₁ g
    exact_mod_cast hd.symm.trans h

end HodgeAtoms
