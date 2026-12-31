module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.immersion
public import HodgeAtoms.Nodes.«def».scheme_grr.projection
import HodgeAtoms.Nodes.«def».scheme_grr.family_derived
import HodgeAtoms.Nodes.«def».scheme_grr.family_gysin_cap
import HodgeAtoms.Nodes.«def».scheme_grr.family_flat_gysin
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalPushforwardRational
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.CriteriaQuasiCompact
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularImmersion
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Composition
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekLocalCompleteIntersection.SmoothLocus
import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
import TauCeti.Algebra.BigOperators.Finset.Range

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry (projectiveSpaceOver relativeDimension_projectiveSpaceOver
  derivedPushforwardModules RelativeDimension)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Riemann--Roch for a flat proper family `q : X ⟶ T` of relative dimension `d`, regularly
embedded in `ℙ^{r+d}_T` with codimension `r`:
`ch(Rq_* G) ∩ β = q_* (ch(G) td(N)⁻¹ td(𝒪(1))^{r+d+1} ∩ q^* β)`. -/
@[blueprint "scheme_grr.family"]
theorem family (C : ChowSituation.{u}) {X T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] [CompactSpace T] (q : X ⟶ T) [Flat q] [IsProper q] (r d : ℕ)
    (hd : RelativeDimension q d)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (twistOver (r + d) T 1)]
    (i : X ⟶ projectiveSpaceOver (r + d) T) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver (r + d) T ↘ T) = q)
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (N L G : X.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    (eN : N ≅ dualSheaf (conormalModule i))
    (eL : L ≅ (Scheme.Modules.pullback i).obj (twistOver (r + d) T 1))
    (hG : HasDefinedChernClasses ((derivedPushforwardModules q).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj G))) (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) :
    rationalChowCap C (gysinSystemOfInvertible C) sT p
        (perfectChernCharacterComponent C sT hG p) β =
      rationalProperChowPushforward C (q ≫ sT) sT (f := q) rfl
        (∑ a ∈ Finset.HasAntidiagonal.antidiagonal (p + d),
          ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a.2,
            rationalChowCap C (gysinSystemOfInvertible C) (q ≫ sT) a.1
              (chernCharacterOfFiniteLocallyFree C (q ≫ sT) G a.1)
              (totalCap C (q ≫ sT) b.1 (chernEval C (q ≫ sT) N
                ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r b.1))
              (totalCap C (q ≫ sT) b.2 (chernEval C (q ≫ sT) L
                ((bernoulli'PowerSeries ℚ ^ (r + d + 1)).multiplicativeSequence 1 b.2))
                (flatPull C sT q d hd β)))) := by
  subst hi
  haveI : CompactSpace (projectiveSpaceOver (r + d) T) := inferInstance
  haveI : IsLocallyNoetherian (projectiveSpaceOver (r + d) T) :=
    LocallyOfFiniteType.isLocallyNoetherian ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT)
  haveI : IsNoetherian (projectiveSpaceOver (r + d) T) := ⟨⟩
  haveI hrankPull : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback i).obj (twistOver (r + d) T 1)) 1 :=
    isFiniteLocallyFreeOfRank_one_of_isInvertible _
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso eL.symm hrankPull
  have hlci_i : Stacks.AlgebraicGeometry.IsLocalCompleteIntersectionMorphism i :=
    Stacks.AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_isRegularImmersion i
      (IsRegularClosedImmersionOfCodim.isRegularImmersion i hreg)
  have hlci_π : Stacks.AlgebraicGeometry.IsLocalCompleteIntersectionMorphism (projectiveSpaceOver (r + d) T ↘ T) :=
    fun x => Stacks.Duality.SmoothLocus.koszulAt_of_smoothAt (Stacks.InfinitesimalLifting.smoothAt_of_smooth _ x)
  have hKperf : Stacks.Cohomology.PerfectComplexes.IsPerfect
      (X := (projectiveSpaceOver (r + d) T).toRingedSpace)
      ((derivedPushforwardModules i).obj ((DerivedCategory.singleFunctor X.Modules 0).obj G)) :=
    isPerfect_derivedPushforwardModules_single_of_isRegularClosedImmersionOfCodim i hreg G
  have hKperf' : Stacks.Cohomology.PerfectComplexes.IsPerfect
      (X := (projectiveSpaceOver (r + d) T).toRingedSpace)
      ((DerivedCategory.singleFunctor (projectiveSpaceOver (r + d) T).Modules 0).obj
        ((Scheme.Modules.pushforward i).obj G)) :=
    isPerfect_single_pushforward_of_isRegularClosedImmersionOfCodim i hreg G
  have hGimm : HasDefinedChernClasses
      ((DerivedCategory.singleFunctor (projectiveSpaceOver (r + d) T).Modules 0).obj
        ((Scheme.Modules.pushforward i).obj G)) :=
    hasDefinedChernClasses_of_compactSpace C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) _
      hKperf'
  have hc : HasDefinedChernClasses
      ((derivedPushforwardModules i).obj ((DerivedCategory.singleFunctor X.Modules 0).obj G)) :=
    hasDefinedChernClasses_of_iso hGimm (Stacks.AlgebraicGeometry.derivedPushforwardSingleIso i G).symm
  have hcompIso := (nonempty_derivedPushforwardModules_comp_single_iso i
    (projectiveSpaceOver (r + d) T ↘ T) (i ≫ (projectiveSpaceOver (r + d) T ↘ T)) rfl G).some
  have hd' : HasDefinedChernClasses
      ((derivedPushforwardModules (projectiveSpaceOver (r + d) T ↘ T)).obj
        ((derivedPushforwardModules i).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj G))) :=
    hasDefinedChernClasses_of_iso hG hcompIso.symm
  have hLHS : perfectChernCharacterComponent C sT hd' p =
      perfectChernCharacterComponent C sT hG p :=
    perfectChernCharacterComponent_congr_of_iso C sT hd' hG hcompIso p
  have hproj := projection C sT (r + d)
    ((derivedPushforwardModules i).obj ((DerivedCategory.singleFunctor X.Modules 0).obj G))
    hKperf hc hd' p β
  dsimp only at hproj
  have himm : ∀ (A : ℕ)
      (γ : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ]
        chowGroup C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) j),
      rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT)
          (A : ℤ)
          (perfectChernCharacterComponent C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) hc A) γ =
        if r ≤ A then
          rationalProperChowPushforward C (i ≫ ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT))
              ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) (f := i) rfl
            (∑ u ∈ Finset.HasAntidiagonal.antidiagonal (A - r),
              rationalChowCap C (gysinSystemOfInvertible C)
                  (i ≫ ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT)) (u.1 : ℤ)
                (chernCharacterOfFiniteLocallyFree C
                  (i ≫ ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT)) G u.1)
                (totalCap C (i ≫ ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT)) u.2
                  (chernEval C (i ≫ ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT)) N
                    ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r u.2))
                  (regularGysin C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) i hreg γ)))
        else 0 := by
    intro A γ
    have hcc : perfectChernCharacterComponent C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) hc A =
        perfectChernCharacterComponent C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) hGimm A :=
      perfectChernCharacterComponent_congr_of_iso C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT)
        hc hGimm (Stacks.AlgebraicGeometry.derivedPushforwardSingleIso i G) A
    rw [hcc]
    exact immersion C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) i hreg N eN G hGimm A γ
  have hregγ : ∀ v : ℕ, regularGysin C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) i hreg
        (totalCap C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) v
          (chernEval C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) (twistOver (r + d) T 1)
            ((bernoulli'PowerSeries ℚ ^ (r + d + 1)).multiplicativeSequence 1 v))
          (flatPull C sT (projectiveSpaceOver (r + d) T ↘ T) (r + d)
            (relativeDimension_projectiveSpaceOver (r + d) T) β)) =
      totalCap C (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) v
        (chernEval C (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) L
          ((bernoulli'PowerSeries ℚ ^ (r + d + 1)).multiplicativeSequence 1 v))
        (flatPull C sT (i ≫ (projectiveSpaceOver (r + d) T ↘ T)) d hd β) := by
    intro v
    rw [regularGysin_totalCap_chernEval (s := 1) C ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) i hreg
      (twistOver (r + d) T 1) L eL _ v _ hlci_i (GysinMapExists.of_isImmersion i),
      regularGysin_flatPullback_comp C sT i hreg (projectiveSpaceOver (r + d) T ↘ T) d hd
        (relativeDimension_projectiveSpaceOver (r + d) T) hlci_i (GysinMapExists.of_isImmersion i)
        hlci_π (GysinMapExists.of_smooth _) (Stacks.AlgebraicGeometry.isLocalCompleteIntersectionMorphism_comp i _ hlci_i
          hlci_π) (GysinMapExists.of_comp i _)]
  have hreindex : ∀ F : ℕ → ℕ → ℕ →
        (DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) j),
      (∑ w ∈ Finset.HasAntidiagonal.antidiagonal (p + r + d),
          if r ≤ w.1 then ∑ u ∈ Finset.HasAntidiagonal.antidiagonal (w.1 - r), F u.1 u.2 w.2 else 0) =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (p + d),
          ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a.2, F a.1 b.1 b.2 := by
    intro F
    calc (∑ w ∈ Finset.HasAntidiagonal.antidiagonal (p + r + d),
            if r ≤ w.1 then ∑ u ∈ Finset.HasAntidiagonal.antidiagonal (w.1 - r), F u.1 u.2 w.2 else 0)
        = ∑ A ∈ Finset.range (p + r + d + 1),
            if r ≤ A then ∑ a ∈ Finset.range (A - r + 1), F a (A - r - a) (p + r + d - A) else 0 := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine Finset.sum_congr rfl fun A _ => ?_
          split_ifs with h
          · exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun x y => F x y (p + r + d - A)) (A - r)
          · rfl
      _ = ∑ A' ∈ Finset.range (p + d + 1),
            ∑ a ∈ Finset.range (A' + 1), F a (A' - a) (p + d - A') := by
          rw [show p + r + d + 1 = r + (p + d + 1) by ring, Finset.sum_range_add]
          rw [Finset.sum_eq_zero (fun A hA => if_neg (by have := Finset.mem_range.mp hA; omega)),
            zero_add]
          refine Finset.sum_congr rfl fun A' hA' => ?_
          rw [if_pos (Nat.le_add_right r A'), Nat.add_sub_cancel_left]
          refine Finset.sum_congr rfl fun a _ => ?_
          have h2 : p + r + d - (r + A') = p + d - A' := by
            have := Finset.mem_range.mp hA'; omega
          rw [h2]
      _ = ∑ a ∈ Finset.range (p + d + 1),
            ∑ u ∈ Finset.range (p + d - a + 1), F a u (p + d - a - u) := by
          rw [Finset.sum_range_succ_sum_range_succ_comm (p + d) (fun s k => F k (s - k) (p + d - s))]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.add_sub_cancel_left, Nat.sub_sub]
      _ = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (p + d),
            ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a.2, F a.1 b.1 b.2 := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => F a x y) (p + d - a)).symm
  rw [← hLHS, hproj, map_sum]
  refine Eq.trans ?_ (congrArg (rationalProperChowPushforward C
      (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) sT
      (f := i ≫ (projectiveSpaceOver (r + d) T ↘ T)) rfl) (hreindex (fun a u v =>
    rationalChowCap C (gysinSystemOfInvertible C) (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT)
      (a : ℤ) (chernCharacterOfFiniteLocallyFree C
        (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) G a)
      (totalCap C (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) u
        (chernEval C (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) N
          ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r u))
        (totalCap C (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) v
          (chernEval C (i ≫ (projectiveSpaceOver (r + d) T ↘ T) ≫ sT) L
            ((bernoulli'PowerSeries ℚ ^ (r + d + 1)).multiplicativeSequence 1 v))
          (flatPull C sT (i ≫ (projectiveSpaceOver (r + d) T ↘ T)) d hd β))))))
  rw [map_sum]
  refine Finset.sum_congr (by rw [show p + (r + d) = p + r + d by ring]) fun w _ => ?_
  by_cases hw : r ≤ w.1
  · rw [if_pos hw, himm w.1 _, if_pos hw, hregγ w.2,
      rationalProperChowPushforward_comp C (i ≫ ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT))
        ((projectiveSpaceOver (r + d) T ↘ T) ≫ sT) sT rfl rfl, map_sum]
  · rw [if_neg hw, himm w.1 _, if_neg hw, map_zero, map_zero]

end HodgeAtoms.SchemeGRR
