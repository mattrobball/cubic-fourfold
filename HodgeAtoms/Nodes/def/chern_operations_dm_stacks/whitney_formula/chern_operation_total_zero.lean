module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_a_zero_identity

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The zeroth total Chern operation is the identity endomorphism of the total rational Chow
group. -/
@[blueprint "chern_operation_total_zero_dm_stacks"]
theorem chernOperationTotal_zero_dm_stacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (s : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = s) :
    chernOperationTotal Y hY F s hF 0 = 1 := by
  have hlof {a b : ℤ} (h : a = b) (z : rationalChowGroup Y.X a) :
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) a z =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) b
          (cast (congrArg (rationalChowGroup Y.X) h) z) := by
    cases h
    rfl
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro γ
  simp only [LinearMap.comp_apply, chernOperationTotal_lof]
  have h := chernOperationsPart3AZeroIdentity Y hY F s hF m γ
  rw [hlof (show m - ((0 : ℕ) : ℤ) = m by omega)
    (chernOperationsDMStacks Y hY F s hF 0 m γ)]
  rw [show (1 : Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d))
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ from rfl]
  exact congrArg _ h

end HodgeAtoms.Stack
