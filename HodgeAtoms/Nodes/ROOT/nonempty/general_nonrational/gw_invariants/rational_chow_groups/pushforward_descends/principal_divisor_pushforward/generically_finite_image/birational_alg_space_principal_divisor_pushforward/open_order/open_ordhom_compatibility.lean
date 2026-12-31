module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_field_iso
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.ContinuousMap.Ordered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_pullback_order

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u

/-- On a dense representable open scheme chart, the intrinsic divisor valuation agrees with the
scheme order homomorphism at a generic point of the divisor, using the field isomorphism induced
by pullback along the chart. -/
@[blueprint "birational_alg_space.open_order.scheme_order.open_ordhom_compatibility"]
theorem intrinsicValuation_eq_openOrdHom {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (k : ℤ)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (D : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hi : representableOpenImmersion _ _ i)
    (hi_dense : DenseRange (StackPoints.ofScheme i))
    (z : U)
    (hz : IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.W.pointsMap))
    (r : (substackFunctionField X W)ˣ)
    (hcoh : Order.coheight z = 1) :
    let e := (Classical.choice
      (denseOpenFieldEquiv N.source N.sourceWhole N.source_is_whole U i hi hi_dense)).1
    Units.map ((intrinsicValuation_existsUnique K X W k hW N D hD).choose.toMonoidHom) r =
      Units.map (U.ordHom z hcoh).toMonoidHom
        (Units.map ((N.fieldIso.trans e).toRingHom.toMonoidHom) r) := by
  classical
  obtain ⟨T, p, hpEt, hpSurj, y, hy, hLocT, hcohy, hDom, hDVR, hNoeth, hDim, hformula⟩ :=
    intrinsicValuation_chartFormula_at_openPoint X k W hW N D hD U i hi hi_dense z hz
  letI : IsDomain (T.presheaf.stalk y) := hDom
  letI : IsDiscreteValuationRing (T.presheaf.stalk y) := hDVR
  letI : IsNoetherianRing (T.presheaf.stalk y) := hNoeth
  letI : Ring.KrullDimLE 1 (T.presheaf.stalk y) := hDim
  letI : IsLocallyNoetherian T := hLocT
  have h2 := chartPullback_ordFrac_eq_openOrdHom X W N U i hi hi_dense z hcoh T p hpEt hpSurj
    y hy hcohy (N.fieldIso (r : substackFunctionField X W))
  have hL :
      (intrinsicValuation_existsUnique K X W k hW N D hD).choose
          (r : substackFunctionField X W) =
        Ring.ordFrac (T.presheaf.stalk y)
          (chartRationalPullback X W N T p hpEt hpSurj y
            (N.fieldIso (r : substackFunctionField X W))) := by
    have h := DFunLike.congr_fun hformula (r : substackFunctionField X W)
    exact h
  apply Units.ext
  show (intrinsicValuation_existsUnique K X W k hW N D hD).choose
        (r : substackFunctionField X W) =
      U.ordHom z hcoh ((N.fieldIso.trans
        (Classical.choice
          (denseOpenFieldEquiv N.source N.sourceWhole N.source_is_whole U i hi
            hi_dense)).1) (r : substackFunctionField X W))
  rw [hL, h2, RingEquiv.trans_apply]

end HodgeAtoms.Stack
