module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- First Chern operations commute with iterates of another first Chern operation. -/
@[blueprint "first_chern_chow_iter_commute"]
theorem firstChow_iterCommute
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    firstChernChowOperation Y hY L (m - (e : ℤ))
        (firstChernChowOperationIter Y hY M e m γ) =
      cast (congrArg (rationalChowGroup Y.X)
          (by omega : (m - 1) - (e : ℤ) = m - (e : ℤ) - 1))
        (firstChernChowOperationIter Y hY M e (m - 1)
          (firstChernChowOperation Y hY L m γ)) := by
  have hcastL : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      firstChernChowOperation Y hY L b (cast (congrArg (rationalChowGroup Y.X) h) x) =
        cast (congrArg (rationalChowGroup Y.X) (congrArg (fun z => z - 1) h))
          (firstChernChowOperation Y hY L a x) := by
    intro a b h x; cases h; rfl
  have hcastM : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      firstChernChowOperation Y hY M b (cast (congrArg (rationalChowGroup Y.X) h) x) =
        cast (congrArg (rationalChowGroup Y.X) (congrArg (fun z => z - 1) h))
          (firstChernChowOperation Y hY M a x) := by
    intro a b h x; cases h; rfl
  have hmerge : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (x : rationalChowGroup Y.X a),
      cast (congrArg (rationalChowGroup Y.X) h2)
          (cast (congrArg (rationalChowGroup Y.X) h1) x) =
        cast (congrArg (rationalChowGroup Y.X) (h1.trans h2)) x := by
    intro a b c h1 h2 x; cases h1; cases h2; rfl
  have hbase : ∀ (t : ℤ) (γ : rationalChowGroup Y.X t),
      firstChernChowOperation Y hY L (t - 1)
          (firstChernChowOperation Y hY M t γ) =
        firstChernChowOperation Y hY M (t - 1)
          (firstChernChowOperation Y hY L t γ) :=
    fun t γ => @firstChernChowOperation_commutativity K _ Y hY L M _ _ t γ
  have hid : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      (((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ]
          rationalChowGroup Y.X a)) :
        rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b) ) x =
        cast (congrArg (rationalChowGroup Y.X) h) x := by
    intro a b h x; cases h; rfl
  have hiter0 : ∀ (t : ℤ) (h : t = t - ((0 : ℕ) : ℤ))
      (γ : rationalChowGroup Y.X t),
      firstChernChowOperationIter Y hY M 0 t γ =
        cast (congrArg (rationalChowGroup Y.X) h) γ := by
    intro t h γ; simp only [firstChernChowOperationIter]; exact hid _ γ
  have hiterSucc : ∀ (e : ℕ) (t : ℤ)
      (h : t - (e : ℤ) - 1 = t - ((e + 1 : ℕ) : ℤ))
      (γ : rationalChowGroup Y.X t),
      firstChernChowOperationIter Y hY M (e + 1) t γ =
        cast (congrArg (rationalChowGroup Y.X) h)
          (firstChernChowOperation Y hY M (t - (e : ℤ))
            (firstChernChowOperationIter Y hY M e t γ)) := by
    intro e t h γ
    simp only [firstChernChowOperationIter, LinearMap.comp_apply]
    exact hid _ _
  induction e generalizing m γ with
  | zero =>
    have hi0a : m = m - ((0 : ℕ) : ℤ) := by push_cast; omega
    have hi0b : m - 1 = (m - 1) - ((0 : ℕ) : ℤ) := by push_cast; omega
    rw [hiter0 m hi0a γ,
      hiter0 (m - 1) hi0b (firstChernChowOperation Y hY L m γ), hcastL hi0a γ]
    have i1 : m - 1 = m - 1 - ((0 : ℕ) : ℤ) := by push_cast; omega
    have i2 : m - 1 - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) - 1 := by push_cast; omega
    exact (hmerge i1 i2 _).symm
  | succ e ih =>
    have hiS : m - (e : ℤ) - 1 = m - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    have hiS2 : (m - 1) - (e : ℤ) - 1 = (m - 1) - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    have hiM : (m - 1) - (e : ℤ) = m - (e : ℤ) - 1 := by omega
    rw [hiterSucc e m hiS γ, hcastL hiS _]
    rw [hbase (m - (e : ℤ)) (firstChernChowOperationIter Y hY M e m γ), ih]
    rw [hcastM hiM _, hiterSucc e (m - 1) hiS2 _]
    have j1 : (m - 1) - (e : ℤ) - 1 = m - (e : ℤ) - 1 - 1 := by omega
    have j2 : m - (e : ℤ) - 1 - 1 = m - ((e + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
    have j3 : (m - 1) - (e : ℤ) - 1 = (m - 1) - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    have j4 : (m - 1) - ((e + 1 : ℕ) : ℤ) = m - ((e + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
    exact (hmerge j1 j2 _).trans (hmerge j3 j4 _).symm

end HodgeAtoms.Stack
