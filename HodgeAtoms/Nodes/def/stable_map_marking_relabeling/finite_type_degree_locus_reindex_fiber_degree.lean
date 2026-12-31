module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- Reindexing the markings of a family along any injection `Fin m ↪ Fin n` does not change the degree of any geometric fiber. -/
@[blueprint "finite_type_degree_locus_reindex_fiber_degree"]
theorem markedMapFibreDegree_reindex_fiber
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) {m : ℕ} (n : ℕ)
    (T : Over (Spec (.of ℂ)))
    (η : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)))
    (e : Fin m ↪ Fin n) (s : ComplexPoint T) :
    markedMapFibreDegree Y sY m
      (((markedMapSlicePseudofunctor sY m).map s.op.toLoc).toFunctor.obj
        ⟨⟨η.of.obj.reindex e, η.of.property⟩⟩) =
    markedMapFibreDegree Y sY n
      (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj η) := by
  refine (congrArg (markedMapFibreDegree Y sY m)
    (markedMapSlicePseudofunctor_map_obj sY m s _)).trans (Eq.trans ?_
      (congrArg (markedMapFibreDegree Y sY n) (markedMapSlicePseudofunctor_map_obj sY n s η)).symm)
  refine (congrArg (markedMapFibreDegree Y sY m) (markedMapPull_reindex sY s η e)).trans ?_
  exact markedMapFibreDegree_eq_of_source_curve_iso Y sY m n
    (η := ⟨⟨((markedMapPull sY n s).obj η).of.obj.reindex e,
      ((markedMapPull sY n s).obj η).of.property⟩⟩)
    (η' := (markedMapPull sY n s).obj η) (Iso.refl _) (Category.id_comp _)

end HodgeAtoms
