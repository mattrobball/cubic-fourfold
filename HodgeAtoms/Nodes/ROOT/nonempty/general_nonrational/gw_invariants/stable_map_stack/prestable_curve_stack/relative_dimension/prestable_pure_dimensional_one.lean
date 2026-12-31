module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.Topology.PureDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
import StacksFrontier.AlgebraicGeometry.Quot.CurvesStableOpenOfDualizing
import StacksFrontier.AlgebraicGeometry.Quot.StableLocusOpenSchemes
import StacksFrontier.Topology.Dimension.Equidimensional
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A prestable family over a field is pure-dimensional of dimension one: it is at worst
nodal, hence geometrically reduced and geometrically connected, so its global functions are
the base field; the Stacks theory of nodal curves over a field then shows the total space has
dimension one and is equidimensional, and both invariants are topological, so every
irreducible component has topological Krull dimension one. -/
@[blueprint "HodgeAtoms.Stack.prestableFamily_isPureDimensional_one"]
theorem prestableFamily_isPureDimensional_one {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [hpst : PrestableFamily p] :
    TauCeti.IsPureDimensional 1 X := by
  letI : X.Over (Spec (.of K)) := ⟨p⟩
  have hred : AlgebraicGeometry.GeometricallyReduced (X ↘ Spec (.of K)) :=
    (inferInstance : PrestableFamily p).atWorstNodalOfRelativeDimensionOne.geometricallyReduced
  letI := hred
  haveI : AlgebraicGeometry.GeometricallyConnected (X ↘ Spec (.of K)) :=
    inferInstanceAs (AlgebraicGeometry.GeometricallyConnected p)
  haveI : UniversallyClosed (X ↘ Spec (.of K)) :=
    inferInstanceAs (UniversallyClosed p)
  have hglob : Function.Bijective p.appTop :=
    AlgebraicGeometry.Scheme.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected X K
  have hnodTau : AtWorstNodalOfRelativeDimensionOne p :=
    (inferInstance : PrestableFamily p).atWorstNodalOfRelativeDimensionOne
  have hnod : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne p :=
    (HodgeAtoms.Stack.atWorstNodal_spec_iff p).mp hnodTau
  obtain ⟨hdimP, hnodal⟩ :=
    Stacks.AlgebraicGeometry.topologicalKrullDim_eq_one_and_hasAtWorstNodalSingularities_of_isAtWorstNodal
      K p hnod hglob
  obtain ⟨-, heq, -⟩ :=
    Stacks.AlgebraicGeometry.CurveFibres.isGorenstein_and_equidimensional_of_hasAtWorstNodalSingularities
      p hdimP hglob hnodal
  have hComp : ∀ Z ∈ irreducibleComponents X,
      topologicalKrullDim Z = topologicalKrullDim X := by
    intro Z hZ
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents X]
    exact le_antisymm
      (le_iSup (fun W : irreducibleComponents X => topologicalKrullDim W.val) ⟨Z, hZ⟩)
      (iSup_le fun W => (heq Z hZ W.val W.2).symm.le)
  exact TauCeti.isPureDimensional_iff.mpr fun Z hZ => (hComp Z hZ).trans hdimP

end HodgeAtoms.Stack
