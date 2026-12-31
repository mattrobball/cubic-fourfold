module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.common_field_points_iso_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_maps_points

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Once both fibres have finite scheme representations, their degrees agree after comparison
over a common field. -/
@[blueprint "finite_point_fiber_degree_common_field_rank"]
theorem finitePointFiberDegree_common_field_rank
    {F₁ F₂ : Type u} [Field F₁] [Field F₂]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (hS : IsAlgebraicStack S) (hX : IsAlgebraicStack X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s₁ : L ⟶ Spec (CommRingCat.of F₁)) (s₂ : L ⟶ Spec (CommRingCat.of F₂))
    (r₁ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₁))) X)
    (r₂ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₂))) X)
    (hiso : Nonempty (((r₁.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₁))) ≅
      ((r₂.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₂)))))
    (hne₁ : finitePointFiberDegree p r₁ ≠ 0)
    (hne₂ : finitePointFiberDegree p r₂ ≠ 0) :
    finitePointFiberDegree p r₁ = finitePointFiberDegree p r₂ := by
  classical
  rcases hL with ⟨K₀, hK₀, ⟨e⟩⟩
  let K : Type u := K₀
  letI : Field K := hK₀.toField
  have he : L ≅ Spec (CommRingCat.of K) := by
    simpa [K, CommRingCat.of_carrier] using e
  let r₁K : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X :=
    (HodgeAtoms.schemeStackMap (he.inv ≫ s₁)).vcomp r₁
  let r₂K : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X :=
    (HodgeAtoms.schemeStackMap (he.inv ≫ s₂)).vcomp r₂
  have hbase₁ := finitePointFiberDegree_baseChange p he s₁ r₁ hne₁
  have hbase₂ := finitePointFiberDegree_baseChange p he s₂ r₂ hne₂
  have hmaps := commonFieldPoints_iso_lifts he.inv s₁ s₂ r₁ r₂ hiso
  have hmid : finitePointFiberDegree p r₁K = finitePointFiberDegree p r₂K := by
    apply finitePointFiberDegree_isomorphic_maps_points (p := p) (p' := p)
      (r := r₁K) (r' := r₂K)
    · exact ⟨Iso.refl _⟩
    · exact hmaps
  calc
    finitePointFiberDegree p r₁ = finitePointFiberDegree p r₁K := by simpa [r₁K] using hbase₁
    _ = finitePointFiberDegree p r₂K := hmid
    _ = finitePointFiberDegree p r₂ := by simpa [r₂K] using hbase₂.symm

end HodgeAtoms.Stack
