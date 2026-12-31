module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- Base change preserves isomorphisms of genus-zero marked maps. -/
@[blueprint "finite_type_degree_locus_iso_fibre"]
theorem finiteTypeDegreeLocusIso_fibre
    {B : Scheme.{u}} (Y : Scheme.{u}) (sY : Y ⟶ B) (n : ℕ)
    (T : Over B) {T' : Over B}
    {ξ ξ' : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T))}
    (e : ξ ≅ ξ') (a : T' ⟶ T) :
    Nonempty (((Stack.markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj ξ ≅
      ((Stack.markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj ξ') := by
  exact ⟨((Stack.markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.mapIso e⟩

end HodgeAtoms
