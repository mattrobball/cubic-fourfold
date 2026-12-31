module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_nonzero_order_dvr_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_nonzero_order_chart_uniformizer_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The divisorial order along a divisor of a normalization is not the zero
homomorphism: some unit of the function field has nonzero order along it. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_nonzero_order"]
theorem divisorialOrder_exists_ne_zero (K : Type u) [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack X)
    (k : ℤ) (hk : 0 ≤ k)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W) (D : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥) :
    ∃ u : (substackFunctionField X W)ˣ,
      divisorialOrder K X W k hW N D hD (Additive.ofMul u) ≠ 0 := by
  obtain ⟨U, p, hEt, hSurj, Z, j, hClosed, e, hCompat, z, hz, -, -, ϖ, hϖ,
    qpoly, hqne, heval⟩ :=
    divisorialOrder_chart_uniformizer_algebraic K W k hk hW N D hD
  let hIndex := integerDimensionIndex X N.source W D k hW hD
  let hDvr := chart_local_dvr K X k.toNat W hIndex.2.1 N D hIndex.2.2
    U p hEt hSurj Z j hClosed e hCompat z hz
  let : IsDomain (U.presheaf.stalk (j z)) := hDvr.choose
  let : IsDiscreteValuationRing (U.presheaf.stalk (j z)) := hDvr.choose_spec
  have hChart := (intrinsicValuation_existsUnique K X W k hW N D hD).choose_spec.1
    U p hEt hSurj Z j hClosed e hCompat z hz
  have hF : ∀ a : substackFunctionField X W, a ≠ 0 → IsUnit a := by
    intro a ha
    let : IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties X W).2.2
    change IsUnit (show (selectedCoarseDenseAffineOpen X W).2.2.1.functionField from a)
    exact isUnit_iff_ne_zero.mpr ha
  let σ : substackFunctionField X W →+* FractionRing (U.presheaf.stalk (j z)) :=
    (chartRationalPullback X W N U p hEt hSurj (j z)).comp N.fieldIso.toRingHom
  have : Nontrivial (substackFunctionField X W) := by
    let : IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties X W).2.2
    change Nontrivial (selectedCoarseDenseAffineOpen X W).2.2.1.functionField
    infer_instance
  obtain ⟨u, hu⟩ := exists_unit_ordFrac_ne_one_of_eval₂_eq_zero_irreducible
    (F := substackFunctionField X W) (A := U.presheaf.stalk (j z))
    (L := FractionRing (U.presheaf.stalk (j z)))
    σ ϖ hϖ hF ⟨qpoly, hqne, heval⟩
  refine ⟨u, fun hzero => ?_⟩
  have h1 : (WithZero.unitsWithZeroEquiv (Units.map
      ((intrinsicValuation_existsUnique K X W k hW N D hD).choose.toMonoidHom) u)).toAdd
      = 0 := hzero
  have h2 := congrArg Multiplicative.ofAdd h1
  simp only [ofAdd_toAdd, ofAdd_zero] at h2
  have h3 : Units.map
      ((intrinsicValuation_existsUnique K X W k hW N D hD).choose.toMonoidHom) u = 1 :=
    WithZero.unitsWithZeroEquiv.injective (h2.trans (map_one _).symm)
  have h4 : (intrinsicValuation_existsUnique K X W k hW N D hD).choose
      (u : substackFunctionField X W) = 1 :=
    congrArg Units.val h3
  rw [hChart] at h4
  simp only [MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom] at h4
  exact hu h4

end HodgeAtoms.Stack.IntegralSubstack
