module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.def.concept.gw.finite_type_complex_point_in_component
import HodgeAtoms.Nodes.def.concept.gw.finite_type_degree_locus_complex_point_cover
@[expose] public section
namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Opposite

/-- Every point of a finite-type complex base lies in the degree-`γ` open of a genus-zero marked
map for some `γ`: the fibre class is constant on the complex points of each connected component
of the base. The target `Y` is an arbitrary complex scheme. -/
@[blueprint "finite_type_degree_locus_cover"]
theorem finiteTypeHomologicalDegreeOpen_cover
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (t : S.left) :
    ∃ γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY)),
      t ∈ finiteTypeHomologicalDegreeOpen Y sY n S ξ γ := by
  have hpoint : ∃ s : ComplexPoint S, s.underlying ∈ connectedComponent t := by
    exact finiteTypeComplexPointInComponent S t
  obtain ⟨s, hs⟩ := hpoint
  obtain ⟨γ, hγ⟩ := finiteTypeDegreeLocusComplexPointCover Y sY n S ξ s
  refine ⟨γ, ?_⟩
  change t ∈ Stack.markedMapDegreeLocus Y sY n S inferInstance ξ γ
  change s.underlying ∈ Stack.markedMapDegreeLocus Y sY n S inferInstance ξ γ at hγ
  rcases hγ with ⟨Z, ⟨z, rfl⟩, hsZ, hall⟩
  refine ⟨connectedComponent z, ⟨z, rfl⟩, ?_, hall⟩
  have hst : connectedComponent s.underlying = connectedComponent t :=
    (connectedComponent_eq hs).symm
  have hsz : connectedComponent s.underlying = connectedComponent z :=
    (connectedComponent_eq hsZ).symm
  have htz : connectedComponent t = connectedComponent z := hst.symm.trans hsz
  rw [← htz]
  exact mem_connectedComponent

end HodgeAtoms
