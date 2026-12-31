module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Chern operations of two constant-rank finite locally free modules on a separated finite-type
Deligne–Mumford stack commute, with the degree transport made explicit. -/
theorem chernOperationsDMStacks_commute_apply
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F G : StackFiniteLocallyFreeModule Y.X) (r s : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (G.pullback x).rank t = s)
    (i j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    rationalChowReindex (X := Y.X)
      (by omega : m - (j : ℤ) - (i : ℤ) = m - (i : ℤ) - (j : ℤ))
      (chernOperationsDMStacks Y hY F r hF i (m - (j : ℤ))
        (chernOperationsDMStacks Y hY G s hG j m γ)) =
      chernOperationsDMStacks Y hY G s hG j (m - (i : ℤ))
        (chernOperationsDMStacks Y hY F r hF i m γ) := by
  have hcomm := (chernOperationTotal_commute Y hY F G r s hF hG i j).eq
  have hpoint := congrArg (fun f : Module.End ℚ
      (DirectSum ℤ (fun d => rationalChowGroup Y.X d)) =>
      f (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) hcomm
  simp only [Module.End.mul_apply, LinearMap.comp_apply, chernOperationTotal_lof] at hpoint
  have h := hpoint
  -- Put both sides in the same summand index `m - j - i`.
  let e : m - (j : ℤ) - (i : ℤ) = m - (i : ℤ) - (j : ℤ) := by omega
  have hcast := lof_cast_rationalChowGroup (X := Y.X) e
    (chernOperationsDMStacks Y hY F r hF i (m - (j : ℤ))
      (chernOperationsDMStacks Y hY G s hG j m γ))
  have hsame : DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
        (m - (i : ℤ) - (j : ℤ))
        (chernOperationsDMStacks Y hY G s hG j (m - (i : ℤ))
          (chernOperationsDMStacks Y hY F r hF i m γ)) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
        (m - (i : ℤ) - (j : ℤ))
        (cast (congrArg (rationalChowGroup Y.X) e)
          (chernOperationsDMStacks Y hY F r hF i (m - (j : ℤ))
            (chernOperationsDMStacks Y hY G s hG j m γ))) := by
    rw [hcast]
    exact h.symm
  have hval := lof_rationalChowGroup_injective (X := Y.X) (m - (i : ℤ) - (j : ℤ)) hsame
  rw [cast_eq_rationalChowReindex (X := Y.X) e] at hval
  exact hval.symm

end HodgeAtoms.Stack
