module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import Mathlib.NumberTheory.Bernoulli
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series.api
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open scoped BigOperators IsMulCommutative

namespace HodgeAtoms.Stack

universe u

/-- The degree-`j` Todd operation of a finite locally free module of rank one is
`(bernoulli' j / j!)` times the `j`-th power of its first Chern operation. This is the
line-bundle case of the Todd expansion `Td(O(L)) = ψ / (e^ψ - 1)` used in the
universal-curve Todd computation. -/
theorem stackToddOperationSeries_coeff_rank_one
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    PowerSeries.coeff j (stackToddOperationSeries Y hY F 1 hF)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
        ((PowerSeries.coeff j (bernoulli'PowerSeries ℚ)) •
          DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
            ((chernOperationTotal Y hY F 1 hF 1 ^ j)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
  have : IsMulCommutative (Algebra.adjoin ℚ
      (Set.range fun i : Fin 1 => chernOperationTotal Y hY F 1 hF (i + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hY F F 1 1 hF hF (a + 1) (b + 1)
  have h := (dmStackChernCharacter_def Y hY).2.1 F 1 hF j m
  rw [stackToddOperationSeries_def, PowerSeries.coeff_mk, DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply]
  congr 1
  rw [h, PowerSeries.multiplicativeSequence_one_left,
    chernPolynomialOperation_apply Y hY F 1 hF _ j m γ]
  rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  simp

end HodgeAtoms.Stack
