module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.divisor_chart_generic_point_support
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.normalization_chart_dvr_centers_eq
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Proportional divisorial orders come from the same divisor: if nonzero natural multiples
of the orders along `D` and `D'` agree on every unit of the function field, then `D = D'`. -/
@[blueprint "divisorial_order_proportional_eq"]
theorem divisorialOrder_eq_of_proportional (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (D D' : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hD' : D'.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ u : (substackFunctionField X W)ˣ,
      (a : ℤ) * divisorialOrder K X W k hW N D hD (Additive.ofMul u) =
        (b : ℤ) * divisorialOrder K X W k hW N D' hD' (Additive.ofMul u)) :
    D = D' := by
  let v := (intrinsicValuation_existsUnique K X W k hW N D hD).choose
  let v' := (intrinsicValuation_existsUnique K X W k hW N D' hD').choose
  have hpowW : ∀ f : substackFunctionField X W, (v f) ^ a = (v' f) ^ b := by
    intro f
    by_cases hf : f = 0
    · simp [hf, ha, hb]
    let A := selectedCoarseDenseAffineOpen X W
    let : IsIntegral A.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
    have hu : IsUnit f := by
      change IsUnit (show A.2.2.1.functionField from f)
      exact isUnit_iff_ne_zero.mpr hf
    obtain ⟨u, rfl⟩ := hu
    have hord : (a : ℤ) * (WithZero.unitsWithZeroEquiv (Units.map v.toMonoidHom u)).toAdd =
        (b : ℤ) * (WithZero.unitsWithZeroEquiv (Units.map v'.toMonoidHom u)).toAdd :=
      h u
    have hunits : (Units.map v.toMonoidHom u) ^ a = (Units.map v'.toMonoidHom u) ^ b := by
      apply WithZero.unitsWithZeroEquiv.injective
      apply Multiplicative.toAdd.injective
      simp only [map_pow, toAdd_pow, nsmul_eq_mul]
      exact hord
    calc (v (u : substackFunctionField X W)) ^ a
        = ((Units.map v.toMonoidHom u : (WithZero (Multiplicative ℤ))ˣ) :
            WithZero (Multiplicative ℤ)) ^ a := by simp
      _ = ((Units.map v'.toMonoidHom u : (WithZero (Multiplicative ℤ))ˣ) :
            WithZero (Multiplicative ℤ)) ^ b := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hunits]
      _ = (v' (u : substackFunctionField X W)) ^ b := by simp
  obtain ⟨_, U, p, hEt, hSurj, Z, j, hImm, e, hCompat, z, hz, _⟩ :=
    intrinsicValuation_chart_exists K X W k hW N D hD
  obtain ⟨_, U', p', hEt', hSurj', Z', j', hImm', e', hCompat', z', hz', _⟩ :=
    intrinsicValuation_chart_exists K X W k hW N D' hD'
  have hChart := (intrinsicValuation_existsUnique K X W k hW N D hD).choose_spec.1
    U p hEt hSurj Z j hImm e hCompat z hz
  have hChart' := (intrinsicValuation_existsUnique K X W k hW N D' hD').choose_spec.1
    U' p' hEt' hSurj' Z' j' hImm' e' hCompat' z' hz'
  let hIndex := integerDimensionIndex X N.source W D k hW hD
  let hIndex' := integerDimensionIndex X N.source W D' k hW hD'
  let hDvr := chart_local_dvr K X k.toNat W hIndex.2.1 N D hIndex.2.2
    U p hEt hSurj Z j hImm e hCompat z hz
  let hDvr' := chart_local_dvr K X k.toNat W hIndex'.2.1 N D' hIndex'.2.2
    U' p' hEt' hSurj' Z' j' hImm' e' hCompat' z' hz'
  let : IsDomain (U.presheaf.stalk (j z)) := hDvr.choose
  let : IsDomain (U'.presheaf.stalk (j' z')) := hDvr'.choose
  let : IsDiscreteValuationRing (U.presheaf.stalk (j z)) := hDvr.choose_spec
  let : IsDiscreteValuationRing (U'.presheaf.stalk (j' z')) := hDvr'.choose_spec
  have hpowS : ∀ y : substackFunctionField N.source N.sourceWhole,
      ((Ring.ordFrac (U.presheaf.stalk (j z)))
        (chartRationalPullback X W N U p hEt hSurj (j z) y)) ^ a =
      ((Ring.ordFrac (U'.presheaf.stalk (j' z')))
        (chartRationalPullback X W N U' p' hEt' hSurj' (j' z') y)) ^ b := by
    intro y
    obtain ⟨b₀, rfl⟩ := N.fieldIso.surjective y
    have e1 : Ring.ordFrac (U.presheaf.stalk (j z))
        (chartRationalPullback X W N U p hEt hSurj (j z) (N.fieldIso b₀)) = v b₀ :=
      (DFunLike.congr_fun hChart b₀).symm
    have e2 : Ring.ordFrac (U'.presheaf.stalk (j' z'))
        (chartRationalPullback X W N U' p' hEt' hSurj' (j' z') (N.fieldIso b₀)) = v' b₀ :=
      (DFunLike.congr_fun hChart' b₀).symm
    rw [e1, e2]
    exact hpowW b₀
  have hPoint : StackPoints.ofScheme p (j z) = StackPoints.ofScheme p' (j' z') :=
    normalizationChartDvrCenters_eq_of_pow_eq X W N U U' p p' hEt hEt' hSurj hSurj'
      (j z) (j' z') ha hb hpowS
  have hGeneric := divisorChartGenericPoint_isGenericPoint N.source D
    U p hEt hSurj Z j hImm e hCompat z hz
  have hGeneric' := divisorChartGenericPoint_isGenericPoint N.source D'
    U' p' hEt' hSurj' Z' j' hImm' e' hCompat' z' hz'
  have hClosed : D.W = D'.W := by
    apply integralClosedCarrier_eq_of_pointRange D D'
    let : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    rw [← hGeneric.def, ← hGeneric'.def, hPoint]
  have hdim : D.dimension = D'.dimension := hD.trans hD'.symm
  cases D
  cases D'
  cases hClosed
  cases hdim
  rfl

end HodgeAtoms.Stack.IntegralSubstack
