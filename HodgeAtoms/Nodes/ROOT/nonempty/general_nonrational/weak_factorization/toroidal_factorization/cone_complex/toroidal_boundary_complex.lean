module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pre_cone_complex
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Sets.Closeds

/-!
# The boundary incidence data of a subset of a topological space

For a subset `U` of a topological space `T` (in practice the underlying space of a
nonsingular toroidal embedding `U ⊆ W`), the rays are the boundary components (maximal
irreducible closed subsets of the complement of `U`), the cells are the strata (connected
components of the loci of points lying on exactly the same boundary components), the rays of a
stratum are the boundary components containing it, and a stratum `Z'` is a face of `Z` when
`Z` lies in the closure of `Z'`.

The result is `PreConeComplex` incidence data for arbitrary `T` and `U`. For a
nonsingular toroidal embedding without self-intersection, the associated KKMS complex
has one regular cone for each stratum, with its faces given by this incidence relation.
Distinct strata can have the same boundary components, so the face correspondence with
subsets of the ray set is local to each cone. Singular toroidal embeddings can have
non-simplicial cones and require more than ray incidence to recover their cones.
-/

public section

namespace HodgeAtoms

universe u

/-- The boundary incidence data of a subset of a topological space: strata, boundary
components, their containment and the reverse of the closure specialization relation
on strata. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex"]
def toroidalBoundaryComplex (T : Type u) [TopologicalSpace T] (U : Set T) :
    PreConeComplex.{u} where
  Cell := {Z : Set T // ∃ x : T, Z = connectedComponentIn
    {y | ∀ D : {D : TopologicalSpace.IrreducibleCloseds T //
        Maximal (fun E : TopologicalSpace.IrreducibleCloseds T => (E : Set T) ⊆ Uᶜ) D},
      y ∈ D.1 ↔ x ∈ D.1} x}
  Ray := {D : TopologicalSpace.IrreducibleCloseds T //
    Maximal (fun E : TopologicalSpace.IrreducibleCloseds T => (E : Set T) ⊆ Uᶜ) D}
  rays Z := {D | Z.1 ⊆ (D.1 : Set T)}
  faceLE Z' Z := Z.1 ⊆ closure Z'.1

end HodgeAtoms
