module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.generic_divisor_coheight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_compatibility

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A dense scheme open `U` of the source of a normalization identifies the function field of the
substack with the function field of `U`, and under that identification the divisorial order along
a divisor is Mathlib's order of vanishing on `U` at any point of `U` generic in that divisor. -/
@[blueprint "birational_alg_space.open_order.scheme_order"]
theorem divisorialOrder_eq_schemeOrd_of_open {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (k : ℤ)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hi : representableOpenImmersion _ _ i)
    (hi_dense : DenseRange (StackPoints.ofScheme i)) :
    ∃ φ : substackFunctionField X W ≃+* U.functionField,
      ∀ (D : IntegralClosedSubstack N.source)
        (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
        (z : U)
        (_ : IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.W.pointsMap))
        (r : (substackFunctionField X W)ˣ),
        divisorialOrder K X W k hW N D hD (Additive.ofMul r) = Scheme.ord (φ (r : _)) z := by
  classical
  -- κ(W) ≃ κ(S) from the normalization. The dense scheme open supplies κ(S) ≃ κ(U)
  -- together with coheight one and the chart valuation at each generic point of a divisor.
  let ψ : substackFunctionField X W ≃+* substackFunctionField N.source N.sourceWhole :=
    N.fieldIso
  have hIso :
      ∃ e : substackFunctionField N.source N.sourceWhole ≃+* U.functionField,
        ∀ (D : IntegralClosedSubstack N.source)
          (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
          (z : U)
          (hz : IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.W.pointsMap))
          (r : (substackFunctionField X W)ˣ),
          ∃ hcoh : Order.coheight z = 1,
            Units.map
                ((intrinsicValuation_existsUnique K X W k hW N D hD).choose.toMonoidHom) r =
              Units.map (U.ordHom z hcoh).toMonoidHom
                (Units.map ((ψ.trans e).toRingHom.toMonoidHom) r) := by
    -- κ(S) is the function field of the selected coarse dense affine. The missing step is
    -- the ring isomorphism from that field to κ(U), plus coheight one and the chart
    -- formula `intrinsicValuation = Scheme.ordHom` at points of U generic in a divisor.
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    let Vschem : Scheme.{u} := AS.2.2.1
    have hInt : IsIntegral Vschem :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    let _ : IsIntegral Vschem := hInt
    have hfield :
        substackFunctionField N.source N.sourceWhole = Vschem.functionField := rfl
    let e := (Classical.choice
      (denseOpenFieldEquiv N.source N.sourceWhole N.source_is_whole U i hi hi_dense)).1
    refine ⟨e, ?_⟩
    intro D hD z hz r
    have hcoh := genericDivisorCoheightOne (K := K) X k W hW N D hD U i hi hi_dense z hz
    exact ⟨hcoh,
      intrinsicValuation_eq_openOrdHom (K := K) X k W hW N D hD U i hi hi_dense z hz r hcoh⟩
  obtain ⟨e, he⟩ := hIso
  refine ⟨ψ.trans e, ?_⟩
  intro D hD z hz r
  obtain ⟨hcoh, hUnits⟩ := he D hD z hz r
  let v := (intrinsicValuation_existsUnique K X W k hW N D hD).choose
  have hf : (ψ.trans e) (r : substackFunctionField X W) ≠ 0 := by
    simpa [Units.coe_map] using
      Units.ne_zero (Units.map ((ψ.trans e).toRingHom.toMonoidHom) r)
  have hDiv :
      divisorialOrder K X W k hW N D hD (Additive.ofMul r) =
        (WithZero.unitsWithZeroEquiv (Units.map v.toMonoidHom r)).toAdd :=
    rfl
  rw [hDiv, Scheme.ord_eq_unzero_ordHom hcoh hf]
  exact congrArg
    (fun a : (WithZero (Multiplicative ℤ))ˣ => (WithZero.unitsWithZeroEquiv a).toAdd) hUnits

end HodgeAtoms.Stack
