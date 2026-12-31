module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- Pulling back along `g` and then to a complex point `s` gives a fibre of the same degree as
pulling back to the complex point `g ∘ s` directly. -/
@[blueprint "marked_map_fibre_degree_map_comp"]
theorem markedMapFibreDegree_map_comp
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    {S S' : Over (Spec (.of ℂ))} (g : S' ⟶ S) (s : ComplexPoint S')
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S))) :
    markedMapFibreDegree Y sY n
        (((Stack.markedMapSlicePseudofunctor sY n).map (s ≫ g).op.toLoc).toFunctor.obj ξ) =
      markedMapFibreDegree Y sY n
        (((Stack.markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj
          (((Stack.markedMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.obj ξ)) :=
  markedMapFibreDegree_eq_of_iso Y sY n
    ((Cat.Hom.toNatIso ((Stack.markedMapSlicePseudofunctor sY n).mapComp
      g.op.toLoc s.op.toLoc)).app ξ)

end HodgeAtoms
