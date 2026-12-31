module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation
import all HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative

namespace HodgeAtoms.Stack

universe u

/-- The operation `P(c_1(F), …, c_r(F))` is the component from `CH_m(Y)_ℚ` to `CH_{m - j}(Y)_ℚ` of
the value of `P` at the total Chern operations, evaluated in the subalgebra they generate. -/
@[blueprint "chern_polynomial_operation_apply"]
theorem chernPolynomialOperation_apply
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    [IsMulCommutative (Algebra.adjoin ℚ
      (Set.range fun i : Fin r => chernOperationTotal Y hY F r hF (i + 1)))]
    (P : MvPolynomial (Fin r) ℚ) (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    chernPolynomialOperation Y hY F r hF P j m γ =
      DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
        ((MvPolynomial.aeval (fun i : Fin r =>
            (⟨chernOperationTotal Y hY F r hF (i + 1), Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
              Algebra.adjoin ℚ
                (Set.range fun i : Fin r => chernOperationTotal Y hY F r hF (i + 1)))) P).val
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) := by
  rfl

end HodgeAtoms.Stack
