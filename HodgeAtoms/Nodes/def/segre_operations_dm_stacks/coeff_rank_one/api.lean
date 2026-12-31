module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import all HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_iter_iso_chow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.rank_one

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The indexed Segre coefficients of a line are the signed first Chern iterates. -/
@[blueprint "segre_coeff_rank_one"]
theorem segreOperationsDMStacks_coeff_rank_one
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : stackFiniteLocallyFree_toEtale F ≅ L)
    (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    (segreOperationsDMStacks Y hY F 1 hF).2 j m γ =
      ((-1 : ℚ) ^ j) • firstChernChowOperationIter Y hY L j m γ := by
  letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale F) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF)
  have hraw (a b : ℕ) (hab : a = b) :
      cast (congrArg (rationalChowGroup Y.X)
        (by omega : m + ((1 : ℕ) : ℤ) - 1 - (a : ℤ) = m - (b : ℤ)))
        ((segreOperationsDMStacks Y hY F 1 hF).1 a m γ) =
        ((-1 : ℚ) ^ b) • firstChernChowOperationIter Y hY L b m γ := by
    subst b
    rw [← firstChernIter_iso_chow Y hY _ L e a m]
    exact segreOperations_rankOne Y hY F 1 hF m a rfl γ
  refine Eq.trans ?_ (hraw (0 + j) j (Nat.zero_add j))
  have hcast {a b : ℤ} (h : a = b) (y : rationalChowGroup Y.X a) :
      ((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a)) :
          rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b) y =
        cast (congrArg (rationalChowGroup Y.X) h) y := by cases h; rfl
  dsimp only [segreOperationsDMStacks]
  simp only [LinearMap.comp_apply, hcast]

end HodgeAtoms.Stack
