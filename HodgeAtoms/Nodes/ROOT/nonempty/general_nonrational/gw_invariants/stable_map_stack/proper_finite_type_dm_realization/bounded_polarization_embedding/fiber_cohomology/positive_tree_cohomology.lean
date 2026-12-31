module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On a genus-zero prestable curve over an algebraically closed field, an invertible sheaf of
degree at least one on the normalization of every irreducible component has vanishing `H¹` and
`h⁰ = deg + 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_cohomology"]
theorem genusZeroCurve_cohomology_of_componentDegree_pos
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hpos : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L)) :
    Subsingleton (Scheme.Modules.Cohomology L.obj 1) ∧
      (Module.finrank K (Scheme.Modules.Cohomology L.obj 0) : ℤ) =
        InvertibleSheaf.eulerDegree K L + 1 := by
  exact genusZeroCurve_cohomology_of_componentDegree_nonneg hgenus L fun v hv =>
    le_trans zero_le_one (hpos v hv)

end HodgeAtoms
