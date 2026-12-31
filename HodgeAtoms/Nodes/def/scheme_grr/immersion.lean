module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.eval_projection
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.projection_push_cap
import HodgeAtoms.Nodes.«def».scheme_grr.push_identity
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.commute
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.center
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalPushforwardRational
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.RankOne
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Pullback
import StacksFrontier.AlgebraicGeometry.Chow.BabyLocalizedChern.ClosedCoverClass
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.Transport

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The Gysin map of `i` is the Gysin map along the identity, read on the source of `i`. -/
theorem regularGysin_push_identity (C : ChowSituation.{u}) {Z X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) [IsProper (pullback.fst i (𝟙 X))]
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (𝟙 X ≫ sX) j) :
    regularGysin C sX i hreg
        (rationalProperChowPushforward C (𝟙 X ≫ sX) sX (f := 𝟙 X) rfl β) =
      rationalProperChowPushforward C (pullback.fst i (𝟙 X) ≫ i ≫ sX) (i ≫ sX)
        (f := pullback.fst i (𝟙 X)) rfl (regularGysinAlong C sX i hreg (𝟙 X) β) := by
  refine LinearMap.congr_fun (f := regularGysin C sX i hreg ∘ₗ
    rationalProperChowPushforward C (𝟙 X ≫ sX) sX (f := 𝟙 X) rfl)
    (g := rationalProperChowPushforward C (pullback.fst i (𝟙 X) ≫ i ≫ sX) (i ≫ sX)
        (f := pullback.fst i (𝟙 X)) rfl ∘ₗ regularGysinAlong C sX i hreg (𝟙 X)) ?_ β
  refine DirectSum.linearMap_ext ℚ fun k => LinearMap.ext fun t => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    DirectSum.lof_eq_of]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  | tmul a α =>
    rw [rationalProperChowPushforward_of_tmul, regularGysin_of_tmul, regularGysinAlong_of_tmul,
      rationalProperChowPushforward_of_tmul]
    refine congrArg _ (congrArg (fun z => a ⊗ₜ[ℤ] z) ?_)
    have hα : chowGroupCongr C (Category.id_comp sX).symm k
        (properChowPushforward C (𝟙 X ≫ sX) sX (𝟙 X) rfl k
          (properPushforwardDescends C _ _ _ _ _) α) = α := by
      refine (chowGroupCongr_chowPush C (𝟙 X ≫ sX) (Category.id_comp sX).symm (𝟙 X) rfl
        (Category.id_comp _) k α).trans ?_
      exact DFunLike.congr_fun (properChowPushforward_id C (𝟙 X ≫ sX) k _) α
    refine (congrArg (fun z => chowPushforwardOfIso C (pullback.fst i (𝟙 X) ≫ i ≫ sX) (i ≫ sX)
      (pullbackIdIso i).inv (pullbackIdIso_inv_comp i (i ≫ sX)) (k - r)
      ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap (𝟙 X) k z)) hα).trans ?_
    have hinv : (pullbackIdIso i).inv = pullback.fst i (𝟙 X) := by
      rw [← Category.comp_id (pullbackIdIso i).inv, Iso.inv_comp_eq]
      exact (IsPullback.isoPullback_hom_fst _).symm
    have : IsIso (pullback.fst i (𝟙 X)) := by rw [← hinv]; infer_instance
    exact chowPushforwardOfIso_congr_apply C _ _ _ _ hinv _ rfl _ _

/-- Riemann--Roch for a regular closed immersion of codimension `r`, in each degree:
`ch(i_* G) ∩ β = i_* (ch(G) td(N)⁻¹ ∩ i^! β)`. -/
@[blueprint "scheme_grr.immersion"]
theorem immersion (C : ChowSituation.{u}) {Z X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] [CompactSpace X] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (N : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N]
    (eN : N ≅ dualSheaf (conormalModule i))
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    (hG : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj G))) (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) :
    rationalChowCap C (gysinSystemOfInvertible C) sX p
        (perfectChernCharacterComponent C sX hG p) β =
      if r ≤ p then
        rationalProperChowPushforward C (i ≫ sX) sX (f := i) rfl
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p - r),
            rationalChowCap C (gysinSystemOfInvertible C) (i ≫ sX) q.1
              (chernCharacterOfFiniteLocallyFree C (i ≫ sX) G q.1)
              (totalCap C (i ≫ sX) q.2 (chernEval C (i ≫ sX) N
                ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r q.2))
                (regularGysin C sX i hreg β)))
      else 0 := by
  have := hreg.isFiniteLocallyFreeOfRank_conormalModule
  have rN : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} N r :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso eN.symm
      (isFiniteLocallyFreeOfRank_dualSheaf' (conormalModule i) r)
  let f := pullback.fst i (𝟙 X)
  have rfN : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback f).obj N) r := @isFiniteLocallyFreeOfRank_pullback_obj _ _ f N r rN
  have fN := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme f N ‹_›
  have fG := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme f G ‹_›
  -- write `β` as a pushforward along the identity
  obtain ⟨b, rfl⟩ : ∃ b, rationalProperChowPushforward C (𝟙 X ≫ sX) sX (f := 𝟙 X) rfl b = β :=
    ⟨rationalProperChowPushforward C sX (𝟙 X ≫ sX) (f := 𝟙 X) (by simp) β, by
      refine (rationalProperChowPushforward_comp C sX (𝟙 X ≫ sX) sX (f := 𝟙 X) (g := 𝟙 X)
        (by simp) rfl β).trans ?_
      have h : ∀ (w : X ⟶ X) [IsProper w] (hw : w = 𝟙 X) (hs : w ≫ sX = sX),
          rationalProperChowPushforward C sX sX (f := w) hs β = β := by
        rintro w _ rfl hs
        rw [rationalProperChowPushforward_id, LinearMap.id_apply]
      exact h _ (Category.id_comp _) _⟩
  refine (projectionPushCap C sX (𝟙 X) _ hG p b).symm.trans ?_
  rw [immersionAlong C sX i hreg (𝟙 X) N eN G hG p b]
  split_ifs with hp
  swap
  · rw [map_zero]
  rw [regularGysin_push_identity]
  have hcomp : ∀ x, rationalProperChowPushforward C (𝟙 X ≫ sX) sX (f := 𝟙 X) rfl
      (rationalProperChowPushforward C (f ≫ i ≫ sX) (𝟙 X ≫ sX) (f := pullback.snd i (𝟙 X))
        (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) x) =
      rationalProperChowPushforward C (i ≫ sX) sX (f := i) rfl
        (rationalProperChowPushforward C (f ≫ i ≫ sX) (i ≫ sX) (f := f) rfl x) := by
    intro x
    rw [rationalProperChowPushforward_comp, rationalProperChowPushforward_comp]
    have h : ∀ (w w' : pullback i (𝟙 X) ⟶ X) [IsProper w] [IsProper w'] (hw : w = w')
        (hs : w ≫ sX = f ≫ i ≫ sX) (hs' : w' ≫ sX = f ≫ i ≫ sX),
        rationalProperChowPushforward C (f ≫ i ≫ sX) sX (f := w) hs x =
          rationalProperChowPushforward C (f ≫ i ≫ sX) sX (f := w') hs' x := by
      rintro w _ _ _ rfl _ _; rfl
    exact h _ _ pullback.condition.symm _ _
  refine (hcomp _).trans (congrArg _ ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine (LinearMap.congr_fun (push_chernCharacter C (f ≫ i ≫ sX) (i ≫ sX) f rfl G q.1) _).symm.trans
    (congrArg (rationalChowCap C (gysinSystemOfInvertible C) (i ≫ sX) q.1
      (chernCharacterOfFiniteLocallyFree C (i ≫ sX) G q.1)) ?_)
  exact chernEvalProjection C (f ≫ i ≫ sX) (i ≫ sX) f rfl N _ q.2 _

end HodgeAtoms.SchemeGRR
