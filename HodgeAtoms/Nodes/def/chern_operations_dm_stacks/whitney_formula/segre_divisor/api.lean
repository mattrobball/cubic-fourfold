module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import all HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import Mathlib.Algebra.DirectSum.Module

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transport of the identity along an equality of degrees does not change the element of the
direct sum. -/
theorem directSum_lof_cast_id {A : ℤ → Type*} [∀ d, AddCommGroup (A d)] [∀ d, Module ℚ (A d)]
    {a b : ℤ} (h : a = b) (x : A a) :
    DirectSum.lof ℚ ℤ A b ((h ▸ (LinearMap.id : A a →ₗ[ℚ] A a) : A a →ₗ[ℚ] A b) x) =
      DirectSum.lof ℚ ℤ A a x := by
  subst h
  rfl

/-- On the total Chow group, the iterated first Chern operation is a power of one operator. -/
theorem firstChernChowOperationIter_lof {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (x : Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X)))
    (hx : ∀ (d : ℤ) (a : rationalChowGroup Y.X d),
      x (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) d a) =
        DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (d - 1) (firstChernChowOperation Y hY L d a))
    (e : ℕ) (d : ℤ) (a : rationalChowGroup Y.X d) :
    DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (d - (e : ℤ))
        (firstChernChowOperationIter Y hY L e d a) =
      (x ^ e) (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) d a) := by
  induction e with
  | zero => exact directSum_lof_cast_id _ a
  | succ e ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih, hx]
    exact directSum_lof_cast_id _ _

/-- On total Chow groups, the Segre operations of a module of rank `r + 1` are: pull back to the
projective bundle, apply a power of the hyperplane operator, push forward. -/
theorem segreOperationsDMStacks_lof {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r + 1) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r + 1) hF
    let P := stackProjectiveBundleStack Y hY.1 F_et hF_et
    let p := stackProjectiveBundleProj Y hY.1 F_et hF_et
    ∀ (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P)
      (hpProper : IsProperMorphismDMStacks hP hY p) (hpFlat : IsFlatMorphismDMStacks p.left)
      (hpDim : IsPureRelativeDimensionDMStacks p.left r)
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 F hF).twisting))
      (push : DirectSum ℤ (rationalChowGroup P.X) →ₗ[ℚ] DirectSum ℤ (rationalChowGroup Y.X))
      (pull : DirectSum ℤ (rationalChowGroup Y.X) →ₗ[ℚ] DirectSum ℤ (rationalChowGroup P.X))
      (x : Module.End ℚ (DirectSum ℤ (rationalChowGroup P.X))),
      (∀ d a, push (DirectSum.lof ℚ ℤ (rationalChowGroup P.X) d a) =
        DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) d
          (chowProperPushforward K d hP hY p hpProper a)) →
      (∀ d a, pull (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) d a) =
        DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (d + (r : ℤ))
          (rationalChowFlatPullback hP hY p hpFlat r hpDim d a)) →
      (∀ d a, x (DirectSum.lof ℚ ℤ (rationalChowGroup P.X) d a) =
        DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (d - 1)
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale
            (stackTautologicalLineSubbundle Y hY.1 F hF).twisting) d a)) →
      (∀ (e : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
        DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (m + ((r + 1 : ℕ) : ℤ) - 1 - (e : ℤ))
            ((segreOperationsDMStacks Y hY F (r + 1) hF).1 e m γ) =
          push ((x ^ e) (pull (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) m γ)))) ∧
      (∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
        DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (m - (k : ℤ))
            ((segreOperationsDMStacks Y hY F (r + 1) hF).2 k m γ) =
          push ((x ^ (r + k)) (pull (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) m γ)))) := by
  intro F_et hF_et P p hP hpProper hpFlat hpDim hinv push pull x hpush hpull hx
  have h1 : ∀ (e : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (m + ((r + 1 : ℕ) : ℤ) - 1 - (e : ℤ))
          ((segreOperationsDMStacks Y hY F (r + 1) hF).1 e m γ) =
        push ((x ^ e) (pull (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) m γ))) := by
    intro e m γ
    rw [hpull, ← firstChernChowOperationIter_lof P hP _ x hx, hpush]
    exact directSum_lof_cast_id _ _
  exact ⟨h1, fun k m γ => (directSum_lof_cast_id _ _).trans (h1 (r + k) m γ)⟩

end HodgeAtoms.Stack
