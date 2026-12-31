module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- The degree-γ component locus as an open of a locally finite-type complex scheme. -/
@[blueprint "finite_type_homological_degree_open"]
def finiteTypeHomologicalDegreeOpen
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    S.left.Opens := by
  letI : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  exact ⟨Stack.markedMapDegreeLocus Y sY n S inferInstance ξ γ, by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨Z, ⟨z, rfl⟩, ht, hZ⟩
    exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds ht)
      (fun x hx => ⟨connectedComponent z, ⟨z, rfl⟩, hx, hZ⟩)⟩

end HodgeAtoms
