module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

public import StacksFrontier.AlgebraicGeometry.Chow.ChangeBaseScheme.ChernCharacterCap

import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleTensor
public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The cap by an individual positive Chern variable is unchanged by twisting on a cycle killed by the first Chern class of the line bundle. -/
theorem chernVariableTwistCap (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (G F L : T.Modules) {r : ℕ}
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} G r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} G]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} F]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property L]
    (e : F ≅ ((Stacks.SheafOfModules.Tensor.sheafTensor T.sheaf).obj G).obj L)
    (d : ℤ) (β : chowGroup C sT d)
    (h : ∀ (b : ℤ) (hb : d = b + 1), (invCap C sT L).capOnChow C sT b
      (chowGroupCast C sT hb β) = 0) (j : Fin r) (m : ℕ) :
    (chernPolynomialClass C sT F (MvPolynomial.X (some (Nat.succPNat j.val)))).capFamily d m β =
      (chernPolynomialClass C sT G (MvPolynomial.X (some (Nat.succPNat j.val)))).capFamily d m β := by
  let hGL : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (R := T.ringCatSheaf) (((Stacks.SheafOfModules.Tensor.sheafTensor T.sheaf).obj G).obj L) r :=
    GenuineChern.isFiniteLocallyFreeOfRank_sheafTensor G r L
  let hF : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (R := T.ringCatSheaf) F r :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso e.symm hGL
  rw [chernPolynomialClass_X_some, chernPolynomialClass_X_some,
    totalChernClassOfModule_eq_totalChern C sT F r, totalChernClassOfModule_eq_totalChern C sT G r,
    TotalChowClass.capFamily_apply, TotalChowClass.capFamily_apply,
    TotalChowClass.homComponent_apply, TotalChowClass.homComponent_apply]
  split
  next hm =>
    subst m
    let i : Fin (r + 1) := ⟨j.val + 1, by omega⟩
    refine (eq_of_heq (Stacks.WeilDeRham.chowCohomologyCap_totalChern_heq C sT F r i d β)).trans
      (Eq.trans ?_ (eq_of_heq
        (Stacks.WeilDeRham.chowCohomologyCap_totalChern_heq C sT G r i d β)).symm)
    rw [GenuineChern.chernCap_congr C sT r e, GenuineChern.chernCap_sheafTensor C sT G r L,
      Finset.sum_eq_single (0 : Fin (i.val + 1))]
    · simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero,
        Int.ofNat_zero]
      refine eq_of_heq ((chowGroupCast_heq C sT _ _).trans
        (TotalChowClass.chernCap_heq C sT G r i (sub_zero d) ?_))
      exact (capPow_zero_apply C sT (invCap C sT L) d (d - 0) (by simp) β).heq.trans
        (chowGroupCast_heq C sT _ β)
    · intro k _ hk
      have hzero (s : ℕ) (hs : s ≠ 0) (a : ℤ) (ha : d = a + ↑s) :
          capPow C sT (invCap C sT L) s d a ha β = 0 := by
        cases s with
        | zero => contradiction
        | succ s => rw [capPow_succ_apply, h, map_zero]
      rw [hzero _ (by exact fun he => hk (Fin.ext he)), map_zero, map_zero, smul_zero]
    · simp
  next => rfl

end HodgeAtoms.SchemeGRR
