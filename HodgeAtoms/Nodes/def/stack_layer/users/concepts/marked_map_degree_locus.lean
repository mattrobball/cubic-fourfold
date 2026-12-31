module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The degree-γ locus of a genus-zero marked map over a complex scheme -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

noncomputable section

/-- The open-and-closed degree-γ locus `T_γ(η)` of a complex scheme `T` locally of finite type
over `ℂ` and a genus-zero marked
map `η` over `T` to a complex scheme `Y`: the union of the connected components `Z` of `T` such
that at every complex point `s ∈ Z(ℂ)`, the fibre of `η` has integral singular homology class `γ`
in `H₂(Y(ℂ), ℤ)` (the pushforward along the fibre map to `Y` of the fundamental class of the
possibly nodal curve fibre, the sum of the fundamental classes of the components of its
normalization). -/
@[blueprint "def.stack_layer.users.concepts.marked_map_degree_locus"]
def markedMapDegreeLocus
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (T : Over (Spec (.of ℂ)))
    (_hT : LocallyOfFiniteType T.hom)
    (eta : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)))
    (gamma : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY))) :
    Set T.left :=
  { t : T.left | ∃ Z : Set T.left, (∃ t₀ : T.left, Z = connectedComponent t₀) ∧ t ∈ Z ∧
    ∀ (s : ComplexPoint T), s.underlying ∈ Z →
      markedMapFibreDegree Y sY n
        (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj eta) = gamma }

end

end HodgeAtoms.Stack
