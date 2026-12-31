module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinChernCommuting
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TotalClassCommuting
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.commute_power_sum
import StacksFrontier.AlgebraicGeometry.Chow.ChangeBaseScheme.GenuineChernClasses

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The Gysin map along `g` commutes with the Chern character of a bundle on `V`. -/
@[blueprint "scheme_grr.gysin_chern_character"]
theorem regularGysinAlong_chernCharacter (C : ChowSituation.{u}) {Z X V : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    (E : V.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.snd i g)).obj E)] (p : ℕ) :
    regularGysinAlong C sX i hreg g ∘ₗ
        rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
          (chernCharacterOfFiniteLocallyFree C (g ≫ sX) E p) =
      rationalChowCap C (gysinSystemOfInvertible C) (pullback.fst i g ≫ i ≫ sX) p
          (chernCharacterOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
            ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p) ∘ₗ
        regularGysinAlong C sX i hreg g := by
  have hch : chernCharacterOfFiniteLocallyFree C (g ≫ sX) E p =
      ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ] powerSumClassOfFiniteLocallyFree C (g ≫ sX) E p := rfl
  have hch' : chernCharacterOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
        ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p =
      ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ] powerSumClassOfFiniteLocallyFree C
        (pullback.fst i g ≫ i ≫ sX) ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p := rfl
  have hInt : ∀ (k : ℤ) (α : chowGroup C (g ≫ sX) k),
      gradedDegreeCast (fun j : ℤ => chowGroup C (pullback.fst i g ≫ i ≫ sX) j)
          (show (k - (p : ℤ) - (r : ℤ)) = k - (r : ℤ) - (p : ℤ) by ring)
          ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g (k - (p : ℤ))
            (chowCohomologyCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
              (powerSumClassOfFiniteLocallyFree C (g ≫ sX) E p) k α)) =
        chowCohomologyCap C (gysinSystemOfInvertible C) (pullback.fst i g ≫ i ≫ sX) (p : ℤ)
          (powerSumClassOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
            ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p) (k - (r : ℤ))
          ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α) := by
    intro k α
    have hCW := TotalChowClass.commutesWith_modulePowerSumArbitraryRank C sX i
      (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg) g (g ≫ sX) rfl E p
    rw [← powerSumOfFiniteLocallyFree_eq_modulePowerSumArbitraryRank C (g ≫ sX) E p] at hCW
    have hInter := hCW (𝟙 V) k p α
    have hα1 : ((powerSumOfFiniteLocallyFree C (g ≫ sX) E p) p).idRule C (g ≫ sX)
          (gysinSystemOfInvertible C) (𝟙 V) k α ≍
        ((powerSumOfFiniteLocallyFree C (g ≫ sX) E p) p).idRule C (g ≫ sX)
          (gysinSystemOfInvertible C) (𝟙 V) k
          (chowGroupCongr C (Category.id_comp (g ≫ sX)).symm k α) :=
      IdentityCapRule.heq_congr C (g ≫ sX)
        (((powerSumOfFiniteLocallyFree C (g ≫ sX) E p) p).idRule C (g ≫ sX)
          (gysinSystemOfInvertible C)) rfl rfl
        (chowGroupCongr_heq C (Category.id_comp (g ≫ sX)).symm k α).symm
    have hα : ((powerSumOfFiniteLocallyFree C (g ≫ sX) E p) p).idRule C (g ≫ sX)
          (gysinSystemOfInvertible C) (𝟙 V) k α ≍
        chowCohomologyCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
          (powerSumClassOfFiniteLocallyFree C (g ≫ sX) E p) k α :=
      hα1.trans (chowCohomologyCap_heq_idRule C (g ≫ sX) _ k α).symm
    have hA : (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g (k - (p : ℤ))
          (chowCohomologyCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (powerSumClassOfFiniteLocallyFree C (g ≫ sX) E p) k α) ≍
        TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
          g (g ≫ sX) rfl (𝟙 V) (k - (p : ℤ))
          ((powerSumOfFiniteLocallyFree C (g ≫ sX) E p).op (𝟙 V) k p α) :=
      (TotalChowClass.capAlong_heq C sX i _ g (g ≫ sX) rfl (𝟙 V) (k - (p : ℤ)) _ _ hα).symm
    have hΦ : TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
          g (g ≫ sX) rfl (𝟙 V) k α ≍
        (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α :=
      TotalChowClass.capAlong_heq C sX i _ g (g ≫ sX) rfl (𝟙 V) k α α HEq.rfl
    have hB : (powerSumOfFiniteLocallyFree C (g ≫ sX) E p).op
          ((𝟙 (pullback i g)) ≫ (pullback.snd i g)) (k - (r : ℤ)) p
          (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
            g (g ≫ sX) rfl (𝟙 V) k α) ≍
        chowCohomologyCap C (gysinSystemOfInvertible C) (pullback.fst i g ≫ i ≫ sX) (p : ℤ)
          (powerSumClassOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
            ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p) (k - (r : ℤ))
          ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α) := by
      have hres := TotalChowClass.op_res_apply (pullback.snd i g)
        (show (pullback.snd i g) ≫ (g ≫ sX) = pullback.fst i g ≫ i ≫ sX by
          rw [← Category.assoc, ← pullback.condition, Category.assoc])
        (powerSumOfFiniteLocallyFree C (g ≫ sX) E p) (𝟙 (pullback i g)) (k - (r : ℤ)) p
        ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α)
        (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
          g (g ≫ sX) rfl (𝟙 V) k α) hΦ.symm
      rw [res_powerSumOfFiniteLocallyFree C (g ≫ sX) E (pullback.snd i g)
        (show (pullback.snd i g) ≫ (g ≫ sX) = pullback.fst i g ≫ i ≫ sX by
          rw [← Category.assoc, ← pullback.condition, Category.assoc]) p] at hres
      have hB1 : ((powerSumOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
              ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p) p).idRule C
            (pullback.fst i g ≫ i ≫ sX) (gysinSystemOfInvertible C) (𝟙 (pullback i g))
            (k - (r : ℤ))
            ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α) ≍
          ((powerSumOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
              ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p) p).idRule C
            (pullback.fst i g ≫ i ≫ sX) (gysinSystemOfInvertible C) (𝟙 (pullback i g))
            (k - (r : ℤ))
            (chowGroupCongr C (Category.id_comp (pullback.fst i g ≫ i ≫ sX)).symm (k - (r : ℤ))
              ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α)) :=
        IdentityCapRule.heq_congr C (pullback.fst i g ≫ i ≫ sX)
          (((powerSumOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
              ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p) p).idRule C
            (pullback.fst i g ≫ i ≫ sX) (gysinSystemOfInvertible C)) rfl rfl
          (chowGroupCongr_heq C (Category.id_comp (pullback.fst i g ≫ i ≫ sX)).symm
            (k - (r : ℤ)) _).symm
      have hop : (powerSumOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
            ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p).op (𝟙 (pullback i g))
            (k - (r : ℤ)) p ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α) ≍
          ((powerSumOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
            ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p) p).idRule C
            (pullback.fst i g ≫ i ≫ sX) (gysinSystemOfInvertible C) (𝟙 (pullback i g))
            (k - (r : ℤ)) ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α) :=
        heq_of_eq (TotalChowClass.op_apply _ (𝟙 (pullback i g)) (k - (r : ℤ)) p _)
      refine hres.symm.trans (hop.trans ?_)
      exact hB1.trans (chowCohomologyCap_heq_idRule C (pullback.fst i g ≫ i ≫ sX) _ _ _).symm
    have hB0 : (powerSumOfFiniteLocallyFree C (g ≫ sX) E p).op
          (pullback.snd i ((𝟙 V) ≫ g) ≫ (𝟙 V)) (k - (r : ℤ)) p
          (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
            g (g ≫ sX) rfl (𝟙 V) k α) ≍
        (powerSumOfFiniteLocallyFree C (g ≫ sX) E p).op
          ((𝟙 (pullback i g)) ≫ (pullback.snd i g)) (k - (r : ℤ)) p
          (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
            g (g ≫ sX) rfl (𝟙 V) k α) := by
      have e1 : (powerSumOfFiniteLocallyFree C (g ≫ sX) E p).op
            (pullback.snd i ((𝟙 V) ≫ g) ≫ (𝟙 V)) (k - (r : ℤ)) p
            (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
              g (g ≫ sX) rfl (𝟙 V) k α) =
          ((powerSumOfFiniteLocallyFree C (g ≫ sX) E p) p).idRule C (g ≫ sX)
            (gysinSystemOfInvertible C) (pullback.snd i ((𝟙 V) ≫ g) ≫ (𝟙 V)) (k - (r : ℤ))
            (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
              g (g ≫ sX) rfl (𝟙 V) k α) :=
        TotalChowClass.op_apply _ _ _ _ _
      have e2 : (powerSumOfFiniteLocallyFree C (g ≫ sX) E p).op
            ((𝟙 (pullback i g)) ≫ (pullback.snd i g)) (k - (r : ℤ)) p
            (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
              g (g ≫ sX) rfl (𝟙 V) k α) =
          ((powerSumOfFiniteLocallyFree C (g ≫ sX) E p) p).idRule C (g ≫ sX)
            (gysinSystemOfInvertible C) ((𝟙 (pullback i g)) ≫ (pullback.snd i g)) (k - (r : ℤ))
            (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
              g (g ≫ sX) rfl (𝟙 V) k α) :=
        TotalChowClass.op_apply _ _ _ _ _
      rw [e1, e2]
      exact @IdentityCapRule.heq_congr C V (g ≫ sX) _ p
        (((powerSumOfFiniteLocallyFree C (g ≫ sX) E p) p).idRule C (g ≫ sX)
          (gysinSystemOfInvertible C)) (pullback i g)
        (pullback.snd i ((𝟙 V) ≫ g) ≫ (𝟙 V)) ((𝟙 (pullback i g)) ≫ (pullback.snd i g))
        (inferInstanceAs (LocallyOfFiniteType (pullback.snd i g)))
        (inferInstanceAs (LocallyOfFiniteType (pullback.snd i g)))
        (by
          simp only [Category.id_comp]
          refine (Category.comp_id _).trans ?_
          congr 1) (k - (r : ℤ)) (k - (r : ℤ)) rfl _ _
        HEq.rfl
    have hcast : gradedDegreeCast
          (fun j : ℤ => chowGroup C (((pullback.snd i ((𝟙 V) ≫ g)) ≫ (𝟙 V)) ≫ (g ≫ sX)) j)
          (show (k - (r : ℤ) - (p : ℤ)) = k - (p : ℤ) - (r : ℤ) by ring)
          ((powerSumOfFiniteLocallyFree C (g ≫ sX) E p).op
            (pullback.snd i ((𝟙 V) ≫ g) ≫ (𝟙 V)) (k - (r : ℤ)) p
            (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
              g (g ≫ sX) rfl (𝟙 V) k α)) ≍
        (powerSumOfFiniteLocallyFree C (g ≫ sX) E p).op
          (pullback.snd i ((𝟙 V) ≫ g) ≫ (𝟙 V)) (k - (r : ℤ)) p
          (TotalChowClass.capAlong C sX i (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg)
            g (g ≫ sX) rfl (𝟙 V) k α) :=
      cast_heq _ _
    have hcast1 : gradedDegreeCast (fun j : ℤ => chowGroup C (pullback.fst i g ≫ i ≫ sX) j)
          (show (k - (p : ℤ) - (r : ℤ)) = k - (r : ℤ) - (p : ℤ) by ring)
          ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g (k - (p : ℤ))
            (chowCohomologyCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
              (powerSumClassOfFiniteLocallyFree C (g ≫ sX) E p) k α)) ≍
        (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g (k - (p : ℤ))
          (chowCohomologyCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (powerSumClassOfFiniteLocallyFree C (g ≫ sX) E p) k α) :=
      cast_heq _ _
    refine eq_of_heq (hcast1.trans ?_)
    exact hA.trans ((heq_of_eq hInter).trans (hcast.trans (hB0.trans hB)))
  refine DirectSum.linearMap_ext ℚ fun k => LinearMap.ext fun t => ?_
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [LinearMap.comp_apply, map_add, hx, hy]
  | tmul a α =>
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, hch, hch',
        rationalChowCap_of_tmul, regularGysinAlong_of_tmul]
      have hdeg : (k - (p : ℤ) - (r : ℤ)) = k - (r : ℤ) - (p : ℤ) := by ring
      refine Stacks.DirectSum.of_eq_of_heq hdeg ?_
      have key : ∀ {m n : ℤ} (h : m = n)
          (x : chowGroup C (pullback.fst i g ≫ i ≫ sX) m) (s : ℚ),
          cast (congrArg (fun t : ℤ => ℚ ⊗[ℤ] chowGroup C (pullback.fst i g ≫ i ≫ sX) t) h)
              (s ⊗ₜ[ℤ] x) =
            s ⊗ₜ[ℤ] cast (congrArg (fun t : ℤ => chowGroup C (pullback.fst i g ≫ i ≫ sX) t) h) x := by
        intro m n h x s
        subst h
        rfl
      have e1 : (((Nat.factorial p : ℚ)⁻¹ * a) ⊗ₜ[ℤ]
            chowCohomologyCap C (gysinSystemOfInvertible C) (pullback.fst i g ≫ i ≫ sX) (p : ℤ)
              (powerSumClassOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
                ((Scheme.Modules.pullback (pullback.snd i g)).obj E) p) (k - (r : ℤ))
              ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k α)) =
          cast (congrArg (fun t : ℤ => ℚ ⊗[ℤ] chowGroup C (pullback.fst i g ≫ i ≫ sX) t) hdeg)
            ((((Nat.factorial p : ℚ)⁻¹ * a) ⊗ₜ[ℤ]
              ((regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g (k - (p : ℤ))
                (chowCohomologyCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
                  (powerSumClassOfFiniteLocallyFree C (g ≫ sX) E p) k α)))) := by
        rw [key hdeg]
        exact congrArg (fun z => (((Nat.factorial p : ℚ)⁻¹ * a) ⊗ₜ[ℤ] z)) (hInt k α).symm
      exact (cast_heq _ _).symm.trans (heq_of_eq e1.symm)

/-- Projection formula for the Chern character of a bundle and a proper morphism. -/
@[blueprint "scheme_grr.push_chern_character"]
theorem push_chernCharacter (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY] (f : X ⟶ Y) [IsProper f]
    (hf : f ≫ sY = sX) (E : Y.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback f).obj E)] (p : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) sY p
          (chernCharacterOfFiniteLocallyFree C sY E p) ∘ₗ
        rationalProperChowPushforward C sX sY (f := f) hf =
      rationalProperChowPushforward C sX sY (f := f) hf ∘ₗ
        rationalChowCap C (gysinSystemOfInvertible C) sX p
          (chernCharacterOfFiniteLocallyFree C sX ((Scheme.Modules.pullback f).obj E) p) := by
  have h1 := TotalChowClass.res_apply_eq_chowCohomologyRestrictionOfEq C sX sY hf
    (powerSumOfFiniteLocallyFree C sY E p) p
  have h2 := congrFun (res_powerSumOfFiniteLocallyFree C sY E f hf p) p
  have hcomp : chowCohomologyRestrictionOfEq C sX sY hf (gysinSystemOfInvertible C)
        (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (p : ℤ)
        (powerSumClassOfFiniteLocallyFree C sY E p) =
      powerSumClassOfFiniteLocallyFree C sX ((Scheme.Modules.pullback f).obj E) p :=
    h1.symm.trans h2
  have hres : ((chowCohomologyRestrictionOfEq C sX sY hf (gysinSystemOfInvertible C)
          (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (p : ℤ)).toIntLinearMap.baseChange ℚ)
        (chernCharacterOfFiniteLocallyFree C sY E p) =
      chernCharacterOfFiniteLocallyFree C sX ((Scheme.Modules.pullback f).obj E) p := by
    show ((chowCohomologyRestrictionOfEq C sX sY hf (gysinSystemOfInvertible C)
            (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (p : ℤ)).toIntLinearMap.baseChange ℚ)
          (((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ] powerSumClassOfFiniteLocallyFree C sY E p) =
        ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          powerSumClassOfFiniteLocallyFree C sX ((Scheme.Modules.pullback f).obj E) p
    rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, hcomp]
  have hproj := rationalProperChowPushforward_comp_rationalChowCap C sX sY hf (p : ℤ)
      (chernCharacterOfFiniteLocallyFree C sY E p)
  rw [hres] at hproj
  exact hproj.symm

end HodgeAtoms.SchemeGRR
