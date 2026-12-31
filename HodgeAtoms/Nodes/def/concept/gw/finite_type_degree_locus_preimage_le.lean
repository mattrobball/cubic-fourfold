module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_map_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- The inverse image of the degree-γ open of `ξ` lies in the degree-γ open of the pullback
`g^*ξ`. -/
@[blueprint "finite_type_degree_locus_preimage_le"]
theorem finiteTypeHomologicalDegreeOpen_preimage_le
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S S' : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType S'.hom]
    (g : S' ⟶ S)
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    g.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n S ξ γ ≤
      finiteTypeHomologicalDegreeOpen Y sY n S'
        (((Stack.markedMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.obj ξ) γ := by
  intro x hx
  change g.left x ∈ Stack.markedMapDegreeLocus Y sY n S inferInstance ξ γ at hx
  obtain ⟨Z, ⟨z, rfl⟩, hxZ, hZ⟩ :=
    (Stack.mem_markedMapDegreeLocus_iff Y sY n S inferInstance ξ γ (g.left x)).1 hx
  change x ∈ Stack.markedMapDegreeLocus Y sY n S' inferInstance
    (((Stack.markedMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.obj ξ) γ
  refine (Stack.mem_markedMapDegreeLocus_iff Y sY n S' inferInstance _ γ x).2
    ⟨connectedComponent x, ⟨x, rfl⟩, mem_connectedComponent, fun s hs => ?_⟩
  have hscomp : Point.underlying (s ≫ g) ∈ connectedComponent z := by
    have hunder : Point.underlying (s ≫ g) = g.left (Point.underlying s) :=
      Point.underlying_map g s
    have hmap : g.left s.underlying ∈ connectedComponent (g.left x) :=
      g.left.continuous.image_connectedComponent_subset x ⟨s.underlying, hs, rfl⟩
    rw [← connectedComponent_eq hxZ] at hmap
    simpa [hunder] using hmap
  rw [← markedMapFibreDegree_map_comp Y sY n g s ξ]
  exact hZ (s ≫ g) hscomp

end HodgeAtoms
