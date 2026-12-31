module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative

namespace HodgeAtoms.Stack
universe u

variable {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)

/-- If all positive Chern operations through the rank vanish, so do the positive
Chern character operations, including those above the rank. -/
theorem dmStackChernCharacter_zero_of_chern_zero (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hc : ∀ i : Fin r, chernOperationTotal Y hY F r hF (i.val + 1) = 0)
    (j : ℕ) (hj : j ≠ 0) (m : ℤ) :
    (dmStackChernCharacter Y hY).1 F r hF j m = 0 := by
  let A := Algebra.adjoin ℚ (Set.range fun i : Fin r => chernOperationTotal Y hY F r hF (i.val + 1))
  have hA : IsMulCommutative A := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ _
    dsimp only
    rw [hc i, hc k]
    exact Commute.refl _
  let c : Fin r → A := fun i => ⟨chernOperationTotal Y hY F r hF (i.val + 1),
    Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hz : c = 0 := funext fun i => Subtype.ext (hc i)
  have hp : MvPolynomial.aeval c (TauCeti.chernCharacterPolynomial r j) = 0 := by
    rw [hz, MvPolynomial.aeval_zero, TauCeti.chernCharacterPolynomial_def, map_mul,
      MvPolynomial.constantCoeff_map, TauCeti.constantCoeff_newtonMvPolynomial hj,
      map_zero, mul_zero, map_zero]
  rw [(dmStackChernCharacter_def Y hY).1]
  apply LinearMap.ext
  intro x
  rw [chernPolynomialOperation_apply, hp]
  exact map_zero _

/-- The character of a line represented by the structure sheaf has no positive components. -/
theorem dmStackChernCharacter_unit_zero
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor))]
    (e : stackFiniteLocallyFree_toEtale F ≅
      SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor))
    (j : ℕ) (hj : j ≠ 0) (m : ℤ) :
    (dmStackChernCharacter Y hY).1 F 1 hF j m = 0 := by
  refine dmStackChernCharacter_zero_of_chern_zero Y hY F 1 hF ?_ j hj m
  intro i
  have hi : i.val = 0 := by omega
  rw [hi, zero_add]
  apply DirectSum.linearMap_ext
  intro d
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, chernOperationTotal_lof,
    (chernOperationsDMStacks_rank_one Y hY F hF _ e d x).1,
    firstChernChowOperation_unit_eq_zero, map_zero]
  rfl

end HodgeAtoms.Stack
