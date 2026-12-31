module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
public import StacksFrontier.AlgebraicGeometry.Curves.NodalOverFieldCriterion
public import StacksFrontier.AlgebraicGeometry.Curves.NodalLciUnramifiedCriterion
public import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveIdeal
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A prestable curve over a field is a local complete intersection over that field, has
Krull dimension one, and has only finitely many non-smooth points. -/
theorem prestable_fibre_lci_and_finite {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [PrestableFamily f] :
    Stacks.AlgebraicGeometry.IsLocalCompleteIntersectionOverField f ∧
      topologicalKrullDim X = 1 ∧
      ({x : X | ¬ (f.stalkMap x).hom.FormallySmooth} : Set X).Finite := by
  letI : X.Over (Spec (CommRingCat.of k)) := ⟨f⟩
  haveI hlftOver : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k)) := by
    change LocallyOfFiniteType f
    infer_instance
  haveI hproperOver : IsProper (X ↘ Spec (CommRingCat.of k)) := by
    change IsProper f
    infer_instance
  haveI hgeo : GeometricallyConnected f :=
    (inferInstance : PrestableFamily f).toGeometricallyConnected
  haveI hproper : IsProper f := inferInstance
  haveI hlfp : LocallyOfFinitePresentation f := inferInstance
  haveI hlft : LocallyOfFiniteType f := inferInstance
  have htau : AtWorstNodalOfRelativeDimensionOne f :=
    (inferInstance : PrestableFamily f).atWorstNodalOfRelativeDimensionOne
  have hStacks : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne f :=
    (HodgeAtoms.Stack.atWorstNodal_spec_iff f).mp htau
  have hcrit :=
    (Stacks.Curves.isAtWorstNodalOfRelativeDimensionOne_iff_hasAtWorstNodalSingularities
      k X).mp hStacks
  haveI : Nonempty X := by
    haveI : Surjective f := inferInstance
    obtain ⟨x, -⟩ := (inferInstance : Surjective f).surj (IsLocalRing.closedPoint k)
    exact ⟨x⟩
  have hdim : topologicalKrullDim X = 1 :=
    Stacks.topologicalKrullDim_eq_one_of_forall_mem_irreducibleComponents hcrit.2.2
  have hlci : Stacks.AlgebraicGeometry.IsLocalCompleteIntersectionOverField f :=
    Stacks.Curves.isLocalCompleteIntersectionOverField_of_hasAtWorstNodalSingularities
      k X hcrit.2.1 hdim hcrit.1
  have hfin : (((X ↘ Spec (CommRingCat.of k)).smoothLocus : Set X)ᶜ).Finite :=
    AlgebraicGeometry.Scheme.finite_compl_smoothLocus X htau
  have hOver : (X ↘ Spec (CommRingCat.of k)) = f := rfl
  have hset : (((X ↘ Spec (CommRingCat.of k)).smoothLocus : Set X)ᶜ) =
      {x : X | ¬ (f.stalkMap x).hom.FormallySmooth} := by
    ext x
    change (¬ ((X ↘ Spec (CommRingCat.of k)).stalkMap x).hom.FormallySmooth) ↔
      (¬ (f.stalkMap x).hom.FormallySmooth)
    rw [hOver]
  refine ⟨hlci, hdim, ?_⟩
  rwa [hset] at hfin

end HodgeAtoms.Stack
