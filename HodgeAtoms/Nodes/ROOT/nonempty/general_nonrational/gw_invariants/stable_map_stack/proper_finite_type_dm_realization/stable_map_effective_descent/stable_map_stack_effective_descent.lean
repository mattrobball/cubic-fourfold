module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_descent_via_relative_proj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.ample_power_embedding
import Hironaka.Scheme.ProjectiveBundle.Proper
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

/-- Every fppf descent datum of stable maps is induced by a stable map over the base. -/
@[blueprint "stable_map_stack_effective_descent"]
theorem stableMapSliceEffectiveDescent (Y : SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.over.hom n
    let J := Scheme.fppfTopology.over (Spec (.of ℂ))
    ∀ (S : Over (Spec (.of ℂ))) (R : Sieve S), R ∈ J S →
      let arrows := fun (i : R.arrows.category) => i.obj.hom
      (F.toDescentData arrows).EssSurj := by
  letI : Y.over.left.Over (Spec (.of ℂ)) := ⟨Y.over.hom⟩
  letI : IsProjective (Y.over.left ↘ Spec (.of ℂ)) := by
    change IsProjective Y.structureMap
    exact Y.projective
  letI : IsGrothendieckProjective (Y.over.left ↘ Spec (.of ℂ)) :=
    HodgeAtoms.projectiveToGrothendieckProjective (Y.over.left ↘ Spec (.of ℂ))
  letI : IsProjective Y.over.hom := by
    change IsProjective Y.structureMap
    exact Y.projective
  letI : IsGrothendieckProjective Y.over.hom :=
    HodgeAtoms.projectiveToGrothendieckProjective Y.over.hom
  obtain ⟨A, hA⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ Y.over.left
  obtain ⟨m, N, hm, j₀, hj₀, hj₀base, hrest⟩ :=
    HodgeAtoms.binaryFormAmplePowerEmbedding Y.over.hom A hA
  let j : Y.over ⟶ (standardProjectiveO1 N).1 := Over.homMk j₀ hj₀base
  letI : IsClosedImmersion j.left := hj₀
  change ∀ (S : Over (Spec (.of ℂ))) (R : Sieve S),
    R ∈ Scheme.fppfTopology.over (Spec (.of ℂ)) S →
      let arrows := fun (i : R.arrows.category) => i.obj.hom
      (HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.over.hom n |>.toDescentData arrows).EssSurj
  intro S R hR
  let arrows := fun (i : R.arrows.category) => i.obj.hom
  have hDescent := stableMapDescentViaRelativeProj Y N j n 0 S R hR
  constructor
  intro D
  obtain ⟨ξ, hIso, _hProj⟩ := hDescent D
  exact ⟨ξ, hIso⟩

end HodgeAtoms.HilbertGraph
