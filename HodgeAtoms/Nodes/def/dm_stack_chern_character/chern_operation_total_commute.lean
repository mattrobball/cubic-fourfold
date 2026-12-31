module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.change.direct_sum_inverse_series_component_commute
import HodgeAtoms.Nodes.change.direct_sum_series_is_unit

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Chern operations of two finite locally free modules of constant rank commute as endomorphisms
of the total rational Chow group. -/
@[blueprint "chern_operation_total_commute"]
theorem chernOperationTotal_commute
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F G : StackFiniteLocallyFreeModule Y.X)
    (r s : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (G.pullback x).rank t = s)
    (i j : ℕ) :
    Commute (chernOperationTotal Y hY F r hF i) (chernOperationTotal Y hY G s hG j) := by
  classical
  let sF := (segreOperationsDMStacks Y hY F r hF).2
  let sG := (segreOperationsDMStacks Y hY G s hG).2
  obtain ⟨uF, huF⟩ := directSum_series_isUnit_of_zero_eq_id
    (fun d => rationalChowGroup Y.X d) sF
    (segreOperationsDMStacks_zero_eq_id Y hY F r hF)
  obtain ⟨uG, huG⟩ := directSum_series_isUnit_of_zero_eq_id
    (fun d => rationalChowGroup Y.X d) sG
    (segreOperationsDMStacks_zero_eq_id Y hY G s hG)
  have hcF (d : ℤ) : chernOperationsDMStacks Y hY F r hF i d =
      (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (d - (i : ℤ))).comp
        ((PowerSeries.coeff i (↑uF⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))).comp
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) d)) :=
    chernOperationsDMStacks_coeff_of_unit Y hY F r hF uF huF i d
  have hcG (d : ℤ) : chernOperationsDMStacks Y hY G s hG j d =
      (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (d - (j : ℤ))).comp
        ((PowerSeries.coeff j (↑uG⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))).comp
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) d)) :=
    chernOperationsDMStacks_coeff_of_unit Y hY G s hG uG huG j d
  -- First inversion: each Segre operation of `F` commutes with each Chern operation of `G`.
  have h1 : ∀ (a : ℕ) (d : ℤ) (γ : rationalChowGroup Y.X d),
      cast (congrArg (rationalChowGroup Y.X)
        (by omega : d - (j : ℤ) - (a : ℤ) = d - (a : ℤ) - (j : ℤ)))
        (sF a (d - (j : ℤ)) (chernOperationsDMStacks Y hY G s hG j d γ)) =
      chernOperationsDMStacks Y hY G s hG j (d - (a : ℤ)) (sF a d γ) := by
    intro a d γ
    have h := directSum_inverseSeries_component_commute
      (fun d => rationalChowGroup Y.X d) sG (a : ℤ) (fun d => sF a d) uG huG
      (fun i d γ => segreOperationsDMStacks_commute Y hY F r hF G s hG a i d γ) d j γ
    dsimp only at h
    rw [← hcG d, ← hcG (d - (a : ℤ))] at h
    exact h
  -- The same commutation, symmetrised, as input to the second inversion.
  have hcast_symm : ∀ {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p)
      (y : rationalChowGroup Y.X q),
      cast (congrArg (rationalChowGroup Y.X) h) x = y →
      cast (congrArg (rationalChowGroup Y.X) h.symm) y = x := by
    intro p q h x y hh
    cases h
    exact hh.symm
  have h1' : ∀ (a : ℕ) (d : ℤ) (γ : rationalChowGroup Y.X d),
      cast (congrArg (rationalChowGroup Y.X)
        (by omega : d - (a : ℤ) - (j : ℤ) = d - (j : ℤ) - (a : ℤ)))
        (chernOperationsDMStacks Y hY G s hG j (d - (a : ℤ)) (sF a d γ)) =
      sF a (d - (j : ℤ)) (chernOperationsDMStacks Y hY G s hG j d γ) :=
    fun a d γ => hcast_symm (by omega : d - (j : ℤ) - (a : ℤ) = d - (a : ℤ) - (j : ℤ))
      _ _ (h1 a d γ)
  -- Second inversion: the Chern operations commute coefficientwise.
  have hcomm : ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
      cast (congrArg (rationalChowGroup Y.X)
        (by omega : m - (i : ℤ) - (j : ℤ) = m - (j : ℤ) - (i : ℤ)))
        (chernOperationsDMStacks Y hY G s hG j (m - (i : ℤ))
          (chernOperationsDMStacks Y hY F r hF i m γ)) =
      chernOperationsDMStacks Y hY F r hF i (m - (j : ℤ))
        (chernOperationsDMStacks Y hY G s hG j m γ) := by
    intro m γ
    have h := directSum_inverseSeries_component_commute
      (fun d => rationalChowGroup Y.X d) sF (j : ℤ)
      (fun d => chernOperationsDMStacks Y hY G s hG j d) uF huF
      (fun a d γ => h1' a d γ) m i γ
    dsimp only at h
    rw [← hcF m, ← hcF (m - (j : ℤ))] at h
    exact h
  -- Assemble the coefficientwise commutation into the total commutation.
  show chernOperationTotal Y hY F r hF i * chernOperationTotal Y hY G s hG j =
    chernOperationTotal Y hY G s hG j * chernOperationTotal Y hY F r hF i
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro γ
  simp only [LinearMap.comp_apply, mul_apply_eq_comp, chernOperationTotal_lof]
  have hlof {a b : ℤ} (h : a = b) (z : rationalChowGroup Y.X a) :
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) a z =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) b
          (cast (congrArg (rationalChowGroup Y.X) h) z) := by
    cases h
    rfl
  rw [hlof (show m - (i : ℤ) - (j : ℤ) = m - (j : ℤ) - (i : ℤ) by omega)]
  rw [hcomm m γ]

end HodgeAtoms.Stack
