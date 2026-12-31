module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure

import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.change.direct_sum_inverse_series_component_commute
import HodgeAtoms.Nodes.change.direct_sum_series_is_unit

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- Chern operations commute with the first Chern operation. -/
@[blueprint "qchern3_part3_b_commutes_with_first_chern"]
theorem chernOperationsPart3BCommutesWithFirstChern
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    let HasRank {X : StackOver B} (E : StackFiniteLocallyFreeModule X.X) (n : ℕ) :=
      ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = n
    ∀ (Y : StackOver B) (hY : Good Y)
      (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hF : HasRank F r)
      (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L],
      let c := chernOperationsDMStacks Y hY F r hF
      (∀ (m : ℤ) (j : ℕ) (γ : rationalChowGroup Y.X m),
        cast (congrArg (rationalChowGroup Y.X)
          (by omega : m - (j : ℤ) - 1 = m - 1 - (j : ℤ)))
          (firstChernChowOperation Y hY L (m - (j : ℤ)) (c j m γ)) =
        c j (m - 1) (firstChernChowOperation Y hY L m γ)) := by
  classical
  intro B Good HasRank Y hY F r hF L _ c m j γ
  let A := fun d => rationalChowGroup Y.X d
  let M := DirectSum ℤ A
  let s := (segreOperationsDMStacks Y hY F r hF).2
  let S : ℕ → Module.End ℚ M := fun i =>
    DirectSum.toModule ℚ ℤ M (fun d =>
      (DirectSum.lof ℚ ℤ A (d - (i : ℤ))).comp (s i d))
  let series : PowerSeries (Module.End ℚ M) := PowerSeries.mk S
  have hunit : IsUnit series := directSum_series_isUnit_of_zero_eq_id A s
    (segreOperationsDMStacks_zero_eq_id Y hY F r hF)
  let u := hunit.unit
  have hu : (u : PowerSeries (Module.End ℚ M)) = series := hunit.unit_spec
  have hc (a : ℤ) : c j a =
      (DirectSum.component ℚ ℤ A (a - (j : ℤ))).comp
        ((PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End ℚ M))).comp
          (DirectSum.lof ℚ ℤ A a)) :=
    chernOperationsDMStacks_coeff_of_unit Y hY F r hF u hu j a
  rw [hc m, hc (m - 1)]
  exact directSum_inverseSeries_component_commute A s 1 (firstChernChowOperation Y hY L) u hu
    (fun i d x => segreOperationsDMStacks_coeff_c1_commutes Y hY F r hF L d i x) m j γ

end HodgeAtoms.Stack
