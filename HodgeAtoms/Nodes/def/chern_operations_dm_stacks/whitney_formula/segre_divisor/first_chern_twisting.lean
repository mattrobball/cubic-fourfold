module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.recurrence_algebra
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_iter_dual
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_etale_iso_dual_pullback.stack_finite_locally_free_to_etale_dual_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The first iterate of the first Chern operation is the operation itself. -/
theorem firstChernChowOperationIter_one_lof {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (a : rationalChowGroup Y.X m) :
    firstChernChowOperationIter Y hY L 1 m a = firstChernChowOperation Y hY L m a := by
  obtain ⟨x, hx⟩ := directSum_exists_shift (fun d => d - 1)
    (fun d => firstChernChowOperation Y hY L d)
  have h := firstChernChowOperationIter_lof Y hY L x hx 1 m a
  rw [pow_one, hx] at h
  exact DirectSum.of_injective (β := rationalChowGroup Y.X) (m - 1) h

/-- The first Chern operation of the dual of a rank-one module is the negative of the first Chern
operation of the module. -/
theorem firstChernChowOperation_toEtale_dual {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (N : StackFiniteLocallyFreeModule Y.X)
    (hN : ∀ (y : Y.X.toSchPseudofunctor.CoGrothendieck) (t : y.base), (N.pullback y).rank t = 1)
    [iN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale N)]
    [iD : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N))]
    (m : ℤ) (a : rationalChowGroup Y.X m) :
    firstChernChowOperation Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) m a =
      -firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale N) m a := by
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom).obj
        (stackFiniteLocallyFree_toEtale N)) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
      (SheafOfModules.dual.{u + 1}
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom).obj
          (stackFiniteLocallyFree_toEtale N))) := SheafOfModules.IsInvertible.dual.{u + 1} _
  haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv).obj
        (SheafOfModules.dual.{u + 1}
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale N)))) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_dual_iso hY.1 N hN
  have h := firstChernChowOperationIter_dual Y hY (stackFiniteLocallyFree_toEtale N) 1 m a
  rw [pow_one, neg_one_smul] at h
  exact (LinearMap.congr_fun (firstChernChowOperation_iso Y hY _ _ e m) a).trans
    ((firstChernChowOperationIter_one_lof Y hY _ m a).symm.trans
      (h.trans (congrArg Neg.neg (firstChernChowOperationIter_one_lof Y hY _ m a))))

/-- On a projective bundle, the first Chern operation of the twisting line is the negative of the
first Chern operation of the tautological line. -/
theorem firstChernChowOperation_twisting {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (taut : StackTautologicalLineSubbundle Y hY F hF) :
    let P := stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
    ∀ (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P)
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale taut.line))
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale taut.twisting)) (m : ℤ) (a : rationalChowGroup P.X m),
      firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale taut.twisting) m a =
        -firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale taut.line) m a := by
  intro P hP i1 i2 m a
  have he : taut.twisting = stackFiniteLocallyFree_dual taut.line :=
    taut.twisting_eq.trans (congrArg stackFiniteLocallyFree_dual taut.line_eq.symm)
  have key : ∀ (M : StackFiniteLocallyFreeModule P.X) (hM : M = stackFiniteLocallyFree_dual taut.line)
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale M)),
      firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale M) m a =
        -firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale taut.line) m a := by
    intro M hM _
    subst hM
    exact firstChernChowOperation_toEtale_dual P hP taut.line taut.line_rank_eq m a
  exact key taut.twisting he i2

end HodgeAtoms.Stack
