module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.syntomic_relative_dimension_bridge
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.relativeSingularIdeal_eq_singularLocus

/-! # Tau Ceti and Stacks at-worst-nodal of relative dimension one over a spectrum -/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Over `Spec B`, Tau Ceti's at-worst-nodal of relative dimension one agrees with the
Stacks notion: syntomicity of relative dimension one is transported by
`syntomic_relative_dimension_bridge`, the singular subschemes are identified by
`relativeSingularIdeal_eq_singularLocus`, and unramifiedness is locally of finite type
plus formally unramified on both sides. -/
@[blueprint "def.stack_layer.users.degree_substack.at_worst_nodal_spec_iff"]
theorem atWorstNodal_spec_iff {B : Type u} [CommRing B] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of B)) :
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f ↔
      Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne f := by
  have hunr : ∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z),
      TauCeti.AlgebraicGeometry.Unramified g ↔ Stacks.AlgebraicGeometry.Unramified g := fun g =>
    (TauCeti.AlgebraicGeometry.unramified_iff g).trans
      (Stacks.AlgebraicGeometry.unramified_iff_locallyOfFiniteType_and_formallyUnramified g).symm
  have haff := TauCeti.AlgebraicGeometry.atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec
    f (Iso.refl _)
  simp only [Iso.refl_hom, Category.comp_id] at haff
  constructor
  · intro h
    have ha := haff.mp h
    have hsyn := ha.syntomic
    have hunrTau := ha.unramified_singularLocus
    letI : X.Over (Spec (.of B)) := ⟨f⟩
    haveI : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (X ↘ Spec (.of B)) :=
      hsyn
    have heq : Stacks.AlgebraicGeometry.relativeSingularIdeal f =
        X.singularLocus B := relativeSingularIdeal_eq_singularLocus B X
    refine ⟨(syntomic_relative_dimension_bridge f 1).mp hsyn, ?_⟩
    rw [heq]
    exact (hunr _).mp hunrTau
  · intro h
    obtain ⟨hsynStacks, hunrStacks⟩ := h
    have hsyn : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f :=
      (syntomic_relative_dimension_bridge f 1).mpr hsynStacks
    letI : X.Over (Spec (.of B)) := ⟨f⟩
    haveI : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (X ↘ Spec (.of B)) :=
      hsyn
    have heq : Stacks.AlgebraicGeometry.relativeSingularIdeal f =
        X.singularLocus B := relativeSingularIdeal_eq_singularLocus B X
    rw [heq] at hunrStacks
    apply haff.mpr
    exact TauCeti.AlgebraicGeometry.AffineAtWorstNodalOfRelativeDimensionOne.mk hsyn
      ((hunr _).mpr hunrStacks)

end HodgeAtoms.Stack
