module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport cancellation on rational cycle quotients through the rational Chow comparison
isomorphisms. -/
@[blueprint "relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel.rational_chow_transport"]
theorem equivPushforwardPullbackRationalChowTransport
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (heFlat : IsFlatMorphismDMStacks e.left)
    (hePure : IsPureRelativeDimensionDMStacks e.left 0)
    (k : ℤ)
    (hdesc : (rationalEquivalenceSubspace K X hX k) ≤
      (rationalEquivalenceSubspace K Y hY k).comap (cyclePushforward hX hY e heProper k))
    (hcycle : ∀ β : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k,
      LinearEquiv.cast (R := ℚ)
        (M := fun d : ℤ => rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
          rationalEquivalenceSubspace K X hX d)
        (Int.add_zero k)
        (FlatPullback K hX hY e heFlat 0 hePure k
          ((rationalEquivalenceSubspace K X hX k).mapQ
            (rationalEquivalenceSubspace K Y hY k)
            (cyclePushforward hX hY e heProper k) hdesc β)) = β)
    (α : rationalChowGroup X.X k) :
    rationalChowReindex (X := X.X) (Int.add_zero k)
      (rationalChowFlatPullback hX hY e heFlat 0 hePure k
        (chowProperPushforward K k hX hY e heProper α)) = α := by
  have hcast : ∀ {m n : ℤ} (h : m = n)
      (z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 m ⧸
        rationalEquivalenceSubspace K X hX m),
      rationalChowReindex (X := X.X) h
        ((rationalChowQuotientComparison X hX m).exists.choose z) =
      (rationalChowQuotientComparison X hX n).exists.choose
        (LinearEquiv.cast (R := ℚ)
          (M := fun d : ℤ => rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d) h z) := by
    intro m n h z
    cases h
    rfl
  have hpullFormula := rationalChowFlatPullback_def hX hY e heFlat 0 hePure k
  have hpushFormula := chowProperPushforward_def K k hX hY e heProper
  have hcycleClass := hcycle ((rationalChowQuotientComparison X hX k).exists.choose.symm α)
  have hstep1 : chowProperPushforward K k hX hY e heProper α =
      (rationalChowQuotientComparison Y hY k).exists.choose
        (((rationalEquivalenceSubspace K X hX k).mapQ
          (rationalEquivalenceSubspace K Y hY k)
          (cyclePushforward hX hY e heProper k) hdesc)
          ((rationalChowQuotientComparison X hX k).exists.choose.symm α)) := by
    rw [hpushFormula]
    rfl
  have hstep2 : rationalChowFlatPullback hX hY e heFlat 0 hePure k
        (chowProperPushforward K k hX hY e heProper α) =
      (rationalChowQuotientComparison X hX (k + ((0 : ℕ) : ℤ))).exists.choose
        (FlatPullback K hX hY e heFlat 0 hePure k
          (((rationalEquivalenceSubspace K X hX k).mapQ
            (rationalEquivalenceSubspace K Y hY k)
            (cyclePushforward hX hY e heProper k) hdesc)
            ((rationalChowQuotientComparison X hX k).exists.choose.symm α))) := by
    rw [hpullFormula, hstep1]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [hstep2]
  have hzero : k + ((0 : ℕ) : ℤ) = k := Int.add_zero k
  rw [hcast hzero, hcycleClass]
  exact LinearEquiv.apply_symm_apply _ _

end HodgeAtoms.Stack
