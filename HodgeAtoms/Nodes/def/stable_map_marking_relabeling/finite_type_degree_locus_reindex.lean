module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.finite_type_degree_locus_reindex_fiber_degree
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.finite_type_degree_locus_reindex_fiber_to_open

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

open HodgeAtoms.Stack

namespace HodgeAtoms

/-- Permuting the markings of a genus-zero marked map over a locally finite-type
complex scheme preserves its degree open. -/
@[blueprint "finite_type_degree_locus_reindex"]
theorem finiteTypeHomologicalDegreeOpen_reindex_perm
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom]
    (η : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)))
    (σ : Equiv.Perm (Fin n))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    finiteTypeHomologicalDegreeOpen Y sY n T
        ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩ γ =
      finiteTypeHomologicalDegreeOpen Y sY n T η γ := by
  exact finiteTypeHomologicalDegreeOpen_eq_of_fiberDegree_eq sY n T
    ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩ η
    (fun s => markedMapFibreDegree_reindex_fiber sY n T η σ.toEmbedding s) γ

end HodgeAtoms
