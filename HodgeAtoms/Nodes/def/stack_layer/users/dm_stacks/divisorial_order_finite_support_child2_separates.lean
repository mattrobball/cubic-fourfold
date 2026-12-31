module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.divisor_chart_generic_point_support
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.normalization_chart_dvr_centers_eq
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists

/-!
# Divisorial orders separate divisors

Step of `divisorialOrderFiniteSupport_child2`: two divisors of the normalization source with the
same order homomorphism on the function field of `W` are equal.
-/

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- With the data of `divisorialOrder`, two integral closed substacks `D` and `D'` of
`S = N.source` of dimension `k` whose orders `ord_D` and `ord_D'` agree on all of `κ(W)ˣ` are
equal. -/
@[blueprint "def.stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates"]
theorem divisorialOrderFiniteSupport_child2_separates (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (D D' : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hD' : D'.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (h : divisorialOrder K X W k hW N D hD = divisorialOrder K X W k hW N D' hD') :
    D = D' := by
  let v := (intrinsicValuation_existsUnique K X W k hW N D hD).choose
  let v' := (intrinsicValuation_existsUnique K X W k hW N D' hD').choose
  have hv : v = v' := by
    apply MonoidWithZeroHom.ext
    intro f
    by_cases hf : f = 0
    · simp [hf]
    let A := selectedCoarseDenseAffineOpen X W
    let : IsIntegral A.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
    have hu : IsUnit f := by
      change IsUnit (show A.2.2.1.functionField from f)
      exact isUnit_iff_ne_zero.mpr hf
    obtain ⟨a, rfl⟩ := hu
    have ha : WithZero.unitsWithZeroEquiv (Units.map v.toMonoidHom a) =
        WithZero.unitsWithZeroEquiv (Units.map v'.toMonoidHom a) :=
      DFunLike.congr_fun h (Additive.ofMul a)
    exact congrArg Units.val (WithZero.unitsWithZeroEquiv.injective ha)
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
  have hPoint := normalizationChartDvrCenters_eq X W N U U' p p' hEt hEt' hSurj hSurj'
    (j z) (j' z') (by
      intro y
      obtain ⟨b, rfl⟩ := N.fieldIso.surjective y
      have e : Ring.ordFrac (U.presheaf.stalk (j z))
            (chartRationalPullback X W N U p hEt hSurj (j z) (N.fieldIso b)) =
          Ring.ordFrac (U'.presheaf.stalk (j' z'))
            (chartRationalPullback X W N U' p' hEt' hSurj' (j' z') (N.fieldIso b)) :=
        DFunLike.congr_fun (hChart.symm.trans (hv.trans hChart')) b
      rw [e])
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
