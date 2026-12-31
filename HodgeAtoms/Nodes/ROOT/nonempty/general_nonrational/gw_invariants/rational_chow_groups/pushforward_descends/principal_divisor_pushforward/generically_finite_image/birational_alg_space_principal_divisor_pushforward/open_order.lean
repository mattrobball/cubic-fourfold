module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.chart_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.scheme_order

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A common dense scheme open identifies the original function fields of two normalizations.
Under that identification the divisorial orders agree whenever a point of the common open is
generic in a divisor on both normalizations. -/
@[blueprint "birational_alg_space.open_order"]
theorem divisorialOrder_eq_of_common_open {K : Type u} [Field K]
    (X Y : StackOver (Spec (CommRingCat.of K))) (k : ℤ)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (hV : V.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W) (P : normalizationDatum Y V)
    (U : Scheme.{u}) (hU : Nonempty U)
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (j : StackInGroupoids.Hom (schemeStack U) P.source.X)
    (hi : representableOpenImmersion _ _ i) (hj : representableOpenImmersion _ _ j)
    (hi_dense : DenseRange (StackPoints.ofScheme i)) (hj_dense : DenseRange (StackPoints.ofScheme j)) :
    ∃ e : substackFunctionField Y V ≃+* substackFunctionField X W,
      ∀ (D : IntegralClosedSubstack N.source) (E : IntegralClosedSubstack P.source)
        (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
        (hE : E.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
        (z : U)
        (_ : IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.W.pointsMap))
        (_ : IsGenericPoint (StackPoints.ofScheme j z) (Set.range E.W.pointsMap))
        (r : (substackFunctionField Y V)ˣ),
        divisorialOrder K X W k hW N D hD (Additive.ofMul (Units.map e.toMonoidHom r)) =
          divisorialOrder K Y V k hV P E hE (Additive.ofMul r) := by
  obtain ⟨hInt, hNoeth⟩ :=
    isIntegral_isLocallyNoetherian_of_normalization_open X W N U hU i hi hi_dense
  obtain ⟨φ, hφ⟩ := divisorialOrder_eq_schemeOrd_of_open X k W hW N U i hi hi_dense
  obtain ⟨ψ, hψ⟩ := divisorialOrder_eq_schemeOrd_of_open Y k V hV P U j hj hj_dense
  refine ⟨ψ.trans φ.symm, ?_⟩
  intro D E hD hE z hzD hzE r
  rw [hφ D hD z hzD, hψ E hE z hzE r]
  congr 1
  simp

end HodgeAtoms.Stack
