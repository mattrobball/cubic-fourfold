module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_iso_fibre
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.congr

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- Isomorphic marked maps cut out the same degree-γ open of the base. -/
@[blueprint "finite_type_degree_locus_iso"]
theorem finiteTypeHomologicalDegreeOpen_eq_of_iso
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
    {ξ ξ' : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S))}
    (e : ξ ≅ ξ')
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    finiteTypeHomologicalDegreeOpen Y sY n S ξ γ =
      finiteTypeHomologicalDegreeOpen Y sY n S ξ' γ := by
  apply SetLike.coe_injective
  rw [coe_finiteTypeHomologicalDegreeOpen, coe_finiteTypeHomologicalDegreeOpen]
  exact Stack.markedMapDegreeLocus_congr Y sY n S inferInstance (fun s =>
    markedMapFibreDegree_eq_of_iso Y sY n (finiteTypeDegreeLocusIso_fibre Y sY n S e s).some) γ

end HodgeAtoms
