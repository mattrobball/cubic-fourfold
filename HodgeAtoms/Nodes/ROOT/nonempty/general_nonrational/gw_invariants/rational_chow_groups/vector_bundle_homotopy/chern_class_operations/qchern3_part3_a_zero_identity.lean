module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.change.direct_sum_series_is_unit

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- The zeroth Chern operation is the identity on every rational Chow group. -/
@[blueprint "qchern3_part3_a_zero_identity"]
theorem chernOperationsPart3AZeroIdentity
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    let HasRank {X : StackOver B} (E : StackFiniteLocallyFreeModule X.X) (n : ℕ) :=
      ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = n
    ∀ (Y : StackOver B) (hY : Good Y)
      (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hF : HasRank F r),
      let c := chernOperationsDMStacks Y hY F r hF
      (∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
        cast (congrArg (rationalChowGroup Y.X) (by omega : m - ((0 : ℕ) : ℤ) = m))
          (c 0 m γ) = γ) := by
  intro B Good HasRank Y hY F r hF c m γ
  let A : ℤ → Type _ := fun d => rationalChowGroup Y.X d
  let s := (segreOperationsDMStacks Y hY F r hF).2
  have h₀ : ∀ d, s 0 d =
      (by simp : d = d - ((0 : ℕ) : ℤ)) ▸ (LinearMap.id : A d →ₗ[ℚ] A d) :=
    segreOperationsDMStacks_zero_eq_id Y hY F r hF
  obtain ⟨u, hu⟩ := directSum_series_isUnit_of_zero_eq_id A s h₀
  have hconst_u :
      PowerSeries.constantCoeff (u : PowerSeries (Module.End ℚ (DirectSum ℤ A))) = 1 := by
    rw [hu, PowerSeries.constantCoeff_mk]
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro x
    change DirectSum.toModule ℚ ℤ (DirectSum ℤ A) (fun a =>
        (DirectSum.lof ℚ ℤ A (a - ((0 : ℕ) : ℤ))).comp (s 0 a))
        (DirectSum.lof ℚ ℤ A d x) = DirectSum.lof ℚ ℤ A d x
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, h₀]
    have hcast {a b : ℤ} (h : a = b) (y : A a) :
        DirectSum.lof ℚ ℤ A b
          ((h ▸ (LinearMap.id : A a →ₗ[ℚ] A a) : A a →ₗ[ℚ] A b) y) =
        DirectSum.lof ℚ ℤ A a y := by
      cases h
      rfl
    exact hcast (by simp) x
  have hconst_inv :
      PowerSeries.constantCoeff (↑u⁻¹ : PowerSeries (Module.End ℚ (DirectSum ℤ A))) = 1 := by
    have hmul := congrArg PowerSeries.constantCoeff (Units.inv_mul u)
    rw [map_mul, map_one, hconst_u, mul_one] at hmul
    exact hmul
  have hc := chernOperationsDMStacks_coeff_of_unit Y hY F r hF u hu 0 m
  change cast (congrArg A (by omega : m - ((0 : ℕ) : ℤ) = m))
    (chernOperationsDMStacks Y hY F r hF 0 m γ) = γ
  rw [hc, LinearMap.comp_apply, LinearMap.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff,
    hconst_inv]
  have hproj : ∀ {d : ℤ} (h : d = m),
      cast (congrArg A h)
        (DirectSum.component ℚ ℤ A d (DirectSum.lof ℚ ℤ A m γ)) = γ := by
    intro d h
    cases h
    exact LinearMap.congr_fun (DirectSum.component_comp_lof_same (R := ℚ) (M := A) m) γ
  exact hproj (by omega)

end HodgeAtoms.Stack
