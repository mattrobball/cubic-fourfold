module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- Two marked maps over `T` whose fibres have the same degree at every complex point cut out
the same degree-`γ` locus. -/
@[blueprint "marked_map_degree_locus_congr"]
theorem markedMapDegreeLocus_congr
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (T : Over (Spec (.of ℂ))) (hT : LocallyOfFiniteType T.hom)
    {eta eta' : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T))}
    (h : ∀ s : ComplexPoint T,
      markedMapFibreDegree Y sY n
          (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj eta) =
        markedMapFibreDegree Y sY n
          (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj eta'))
    (gamma : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY))) :
    markedMapDegreeLocus Y sY n T hT eta gamma = markedMapDegreeLocus Y sY n T hT eta' gamma := by
  ext t
  rw [mem_markedMapDegreeLocus_iff, mem_markedMapDegreeLocus_iff]
  exact exists_congr fun Z => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun s => imp_congr_right fun _ => by rw [h s]

end HodgeAtoms.Stack
