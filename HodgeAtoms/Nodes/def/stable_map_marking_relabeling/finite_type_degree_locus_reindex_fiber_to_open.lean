module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- For an `n`-marked and an `m`-marked family, pointwise equality of fiber degrees gives equality of the corresponding degree opens. -/
@[blueprint "finite_type_degree_locus_reindex_fiber_to_open"]
theorem finiteTypeHomologicalDegreeOpen_eq_of_fiberDegree_eq
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ) {m : ℕ}
    (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom]
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)))
    (ξ' : (markedMapSlicePseudofunctor sY m).obj (LocallyDiscrete.mk (op T)))
    (h : ∀ s : ComplexPoint T,
      markedMapFibreDegree Y sY n
        (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj ξ) =
      markedMapFibreDegree Y sY m
        (((markedMapSlicePseudofunctor sY m).map s.op.toLoc).toFunctor.obj ξ'))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY))) :
    finiteTypeHomologicalDegreeOpen Y sY n T ξ γ =
      finiteTypeHomologicalDegreeOpen Y sY m T ξ' γ := by
  apply SetLike.coe_injective
  rw [coe_finiteTypeHomologicalDegreeOpen, coe_finiteTypeHomologicalDegreeOpen]
  ext t
  rw [Stack.mem_markedMapDegreeLocus_iff, Stack.mem_markedMapDegreeLocus_iff]
  exact exists_congr fun Z => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun s => imp_congr_right fun _ => by rw [h s]

end HodgeAtoms
