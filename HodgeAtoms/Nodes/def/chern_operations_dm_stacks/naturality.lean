module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.coeff_naturality.api
import HodgeAtoms.Nodes.change.direct_sum_series_is_unit
import HodgeAtoms.Nodes.change.graded_inverse_coeff_naturality

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A graded map intertwining the raw Segre powers also intertwines Chern classes.
The degree shift can be presented as the identity for pushforward. -/
@[blueprint "chern_operations_dm_stacks_naturality"]
theorem chernOperationsDMStacks_naturality
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (W : StackOver (Spec (CommRingCat.of K)))
    (hW : IsSeparatedDMFiniteType W)
    (E : StackFiniteLocallyFreeModule W.X)
    (hE : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (σ : ℤ → ℤ) (hσ : ∀ d, σ d = d + σ 0)
    (P : ∀ d, rationalChowGroup Y.X d →ₗ[ℚ] rationalChowGroup W.X (σ d))
    (hraw : ∀ (d : ℤ) (e : ℕ) (x : rationalChowGroup Y.X d),
      cast (congrArg (rationalChowGroup W.X)
        (by rw [hσ (d + (r : ℤ) - 1 - (e : ℤ)), hσ d]; omega :
            σ (d + (r : ℤ) - 1 - (e : ℤ)) = σ d + (r : ℤ) - 1 - (e : ℤ)))
        (P (d + (r : ℤ) - 1 - (e : ℤ)) ((segreOperationsDMStacks Y hY F r hF).1 e d x)) =
      (segreOperationsDMStacks W hW E r hE).1 e (σ d) (P d x))
    (m : ℤ) (i : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup W.X)
      (by rw [hσ (m - (i : ℤ)), hσ m]; omega : σ (m - (i : ℤ)) = σ m - (i : ℤ)))
      (P (m - (i : ℤ)) (chernOperationsDMStacks Y hY F r hF i m γ)) =
      chernOperationsDMStacks W hW E r hE i (σ m) (P m γ) := by
  obtain ⟨u, hu⟩ := directSum_series_isUnit_of_zero_eq_id
    (fun d => rationalChowGroup Y.X d) (segreOperationsDMStacks Y hY F r hF).2
    (segreOperationsDMStacks_zero_eq_id Y hY F r hF)
  obtain ⟨v, hv⟩ := directSum_series_isUnit_of_zero_eq_id
    (fun d => rationalChowGroup W.X d) (segreOperationsDMStacks W hW E r hE).2
    (segreOperationsDMStacks_zero_eq_id W hW E r hE)
  rw [chernOperationsDMStacks_coeff_of_unit Y hY F r hF u hu i m,
    chernOperationsDMStacks_coeff_of_unit W hW E r hE v hv i (σ m)]
  exact gradedInverseCoeff_naturality
    (fun d => rationalChowGroup Y.X d) (fun d => rationalChowGroup W.X d)
    (segreOperationsDMStacks Y hY F r hF).2 (segreOperationsDMStacks W hW E r hE).2
    u v hu hv σ hσ P
    (segreOperationsDMStacks_coeff_naturality Y hY F r hF W hW E hE σ hσ P hraw) m i γ

end HodgeAtoms.Stack
