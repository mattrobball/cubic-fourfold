module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.pointed_etale_chart_refinement_common_field_point
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_common_field
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford


@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- The normalization fibre coefficient does not depend on the field representative
of a stack point. -/
@[blueprint "stack_nfd_independent_rep"]
theorem stack_nfd_independent_rep {K F₁ F₂ : Type u} [Field K] [Field F₁] [Field F₂]
    (X : StackOver (Spec (CommRingCat.of K)))
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) (f : (substackFunctionField X W)ˣ)
    (r₁ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₁))) X.X)
    (r₂ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₂))) X.X)
    (h : StackPoints.ofScheme r₁ (IsLocalRing.closedPoint F₁) =
      StackPoints.ofScheme r₂ (IsLocalRing.closedPoint F₂)) :
    normalizationFiberCoefficient X k W hW ν f r₁ =
      normalizationFiberCoefficient X k W hW ν f r₂ := by
  obtain ⟨L, hL, iU, iV, _hU, _hV, hiso⟩ :=
    HodgeAtoms.Stack.pointedEtaleChartRefinementCommonFieldPoint r₁ r₂
      (IsLocalRing.closedPoint F₁) (IsLocalRing.closedPoint F₂) h
  unfold normalizationFiberCoefficient
  set p : ν.source.toOver ⟶ X.toOver := ν.nu ≫ ClosedSubstack.inclusionOver X W.W with hp
  set z := principalDivisor K X k W hW ν f with hz
  have hdeg : ∀ D ∈ z.support,
      finitePointFiberDegree
        ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp p.left) r₁
      = finitePointFiberDegree
        ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp p.left) r₂ := by
    intro D _hD
    exact finitePointFiberDegree_common_field _
      (closedSubstack_is_delignemumford ν.source D.1).isAlgebraicStack
      W.isDeligneMumford.isAlgebraicStack hL iU iV r₁ r₂ hiso
  exact Finset.sum_congr rfl (fun D hD => by rw [hdeg D hD])

end HodgeAtoms.Stack
