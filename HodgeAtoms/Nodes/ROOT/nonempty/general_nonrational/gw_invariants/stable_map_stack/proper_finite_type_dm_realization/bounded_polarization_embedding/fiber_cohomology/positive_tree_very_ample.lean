module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_component_normalizations_very_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_component_gluing_very_ample

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On a genus-zero prestable curve over an algebraically closed field, an invertible sheaf of
degree at least one on the normalization of every irreducible component is very ample. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_very_ample"]
theorem genusZeroCurve_isVeryAmple_of_componentDegree_pos
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hpos : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L)) :
    IsVeryAmple K X L := by
  have hlocal : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      IsVeryAmple K g.normalization ((InvertibleSheaf.pullback ν).obj L) :=
    genusZeroCurve_componentNormalizations_veryAmple hgenus L hpos
  exact genusZeroCurve_componentwiseVeryAmple_gluing hgenus L hlocal

end HodgeAtoms
