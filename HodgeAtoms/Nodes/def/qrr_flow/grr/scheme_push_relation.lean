module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.NonconstantRankRelations

import HodgeAtoms.Nodes.«def».scheme_grr.line_classes_cap
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.SecondAdamsChernScaling
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.BabyCaseTensor
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.SplittingTowerRecovery
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelConstantRankGeneral
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomMonoidalComparison
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.SheafifiedCokernel
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallZariskiSheafHom
import StacksFrontier.AlgebraicGeometry.Coherent.SheafHomQuasicoherent

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped TensorProduct MonoidalCategory
namespace HodgeAtoms
open CategoryTheory.Limits Stacks.Chow
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf isFiniteLocallyFreeOfRank_dualSheaf)
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
set_option quotPrecheck false in
local notation "CS[" s "]" => DirectSum ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ s j)

/-- The internal Hom to the unit agrees with the scheme dual sheaf used for Chow classes. -/
theorem qrrFlowGRRScheme_dualIso (U : Scheme.{0}) (M : U.Modules) :
    Nonempty ((ihom M).obj (𝟙_ U.Modules) ≅ dualSheaf M) := by
  have he := (Stacks.AlgebraicGeometry.InternalHomModules.dualSheaf_eq M).trans
    (Stacks.AlgebraicGeometry.SmallZariski.sheafHomModules_eq U M (SheafOfModules.unit U.ringCatSheaf))
  let I := SheafOfModules.unit U.ringCatSheaf
  let adj := Stacks.PresheafOfModules.InternalHom.tensorLeftInternalHomAdjunction
    U.sheaf.obj M.val
  let E := (Adjunction.rightAdjointUniq (ihom.adjunction M.val) adj).app I.val
  let S := PresheafOfModules.sheafification (R := U.ringCatSheaf) (𝟙 U.ringCatSheaf.obj)
  let A : SheafOfModules U.ringCatSheaf := (Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor
    (Opens.grothendieckTopology U) U.sheaf M).obj I
  have hi : (ihom M).obj (𝟙_ U.Modules) = S.obj ((ihom M.val).obj I.val) :=
    SheafOfModules.ihom_obj (R := U.sheaf) M I
  have hi' : (ihom M.val).obj I.val ≅ A.val := E
  let ec := @asIso _ _ _ _ (Stacks.PresheafOfModules.sheafificationCounit A)
    (Stacks.PresheafOfModules.instIsIsoSheafOfModulesSheafificationCounit A)
  exact ⟨eqToIso hi ≪≫ S.mapIso hi' ≪≫ ec
    ≪≫ eqToIso he.symm⟩

/-- A two-term recursion gives the finite relation by telescoping. -/
theorem qrrFlowGRRCapTelescope {R : Type*} [Ring R] (C K : ℕ → R) (T : R) (r a : ℕ)
    (h0 : C 0 = K 0) (hk : K r = 0)
    (hs : ∀ n, C (n+1) = (-1 : ℤ)^(n+1) • (K (n+1) + K n * T)) :
    (∑ i ∈ Finset.range (r+1), C i * T ^ (r-i+a)) = 0 := by
  let b := fun i : ℕ => (-1 : ℤ)^i • K i
  have he (n : ℕ) : C (n+1) = b (n+1) - b n * T := by
    rw [hs, smul_add]
    dsimp only [b]
    rw [smul_mul_assoc, pow_succ, mul_neg_one, neg_smul, neg_smul, sub_eq_add_neg]
  have partialSum (n : ℕ) (hn : n ≤ r) :
      (∑ i ∈ Finset.range (n+1), C i * T ^ (r-i+a)) = b n * T ^ (r-n+a) := by
    induction n with
    | zero => simp only [Nat.zero_add, Finset.sum_range_one, h0, b, pow_zero, one_smul]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega), he, sub_mul, mul_assoc (b n) T,
        ← pow_succ', show r-(n+1)+a+1 = r-n+a by omega, add_sub_cancel]
  rw [partialSum r le_rfl]
  simp only [b, hk, smul_zero, zero_mul]

/-- The Chern relation for a line quotient of a dual bundle, as an
identity of endomorphisms of the total rational Chow group. -/
theorem qrrFlowGRRScheme_quotientRelation (X : Over B₀) [IsLocallyNoetherian X.left]
    [LocallyOfFiniteType X.hom] (M L : X.left.Modules)
    [IsFiniteLocallyFree.{0,0,0} M] [IsFiniteLocallyFree.{0,0,0} L]
    (r : ℕ) (hM : IsFiniteLocallyFreeOfRank.{0,0,0} M r) (hr : 1 ≤ r)
    (hL : IsFiniteLocallyFreeOfRank.{0,0,0} L 1) (p : dualSheaf M ⟶ L) [Epi p] (a : ℕ) :
    (∑ i ∈ Finset.range (r+1),
      rationalChowCap C₀ (gysinSystemOfInvertible C₀) X.hom i
        ((1 : ℚ) ⊗ₜ[ℤ] (totalChernClassOfModule C₀ X.hom M) i) *
          SchemeGRR.lineCap C₀ X.hom L ^ (r-i+a)) = 0 := by
  have hD := isFiniteLocallyFreeOfRank_dualSheaf M r hM
  have hDF : IsFiniteLocallyFree.{0,0,0} (dualSheaf M) := hD.isFiniteLocallyFree
  let A : X.left.Modules := kernel p
  have hK : IsFiniteLocallyFreeOfRank.{0,0,0} A (r - 1) :=
    Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi p inferInstance r 1 hD hL
  have hKF : IsFiniteLocallyFree.{0,0,0} A := hK.isFiniteLocallyFree
  let C := totalChernClassOfModule C₀ X.hom M
  let D := totalChernClassOfModule C₀ X.hom (dualSheaf M)
  let K := totalChernClassOfModule C₀ X.hom A
  let B := totalChernClassOfModule C₀ X.hom L
  let T := SchemeGRR.lineCap C₀ X.hom L
  let cap := fun (c : TotalChowClass C₀ X.hom) (i : ℕ) =>
    rationalChowCap C₀ (gysinSystemOfInvertible C₀) X.hom i ((1 : ℚ) ⊗ₜ[ℤ] c i)
  have hWhit : D = K * B :=
    @totalChernClassOfModule_eq_mul_of_shortExact C₀ X.left X.hom _
      (ShortComplex.mk (kernel.ι p) p (kernel.condition p)) (shortExact_kernel_of_epi p)
      hKF hDF inferInstance
  have h0 (A : X.left.Modules) [IsFiniteLocallyFree.{0,0,0} A] :
      cap (totalChernClassOfModule C₀ X.hom A) 0 = 1 := by
    dsimp only [cap]
    rw [totalChernClassOfModule_apply_zero]
    exact Stacks.WeilDeRham.rationalChowCap_one_zero C₀ X.hom
  have h1 : cap B 1 = T := by
    dsimp only [T, B, cap]
    rw [SchemeGRR.lineCap_eq_cap, TotalChowClass.homComponent_apply, ite_eq_left rfl]
    rfl
  have hvan (A : X.left.Modules) [IsFiniteLocallyFree.{0,0,0} A] (d : ℕ)
      [IsFiniteLocallyFreeOfRank.{0,0,0} A d] (i : ℕ) (hi : d < i) :
      cap (totalChernClassOfModule C₀ X.hom A) i = 0 := by
    dsimp only [cap]
    rw [totalChernClassOfModule_eq_totalChern C₀ X.hom A d, totalChern_apply_of_lt _ _ _ _ hi,
      TensorProduct.tmul_zero, map_zero]
  -- Only the components of degrees zero and one of the quotient line survive.
  have hsucc (n : ℕ) : cap D (n+1) = cap K (n+1) + cap K n * T := by
    rw [hWhit]
    have hm : cap (K * B) (n+1) =
        ∑ j ∈ Finset.range (n+1+1), cap K (n+1-j) * cap B j := by
      have h := rationalChowCap_tmul_mul_apply C₀ X.hom K B 1 1 (n+1)
      rwa [mul_one] at h
    have hb : cap B 0 = 1 := h0 L
    rw [hm, Finset.sum_range_succ', Finset.sum_range_succ', hb, h1, mul_one,
      Nat.sub_zero, Nat.add_sub_cancel]
    have hz : (∑ j ∈ Finset.range n, cap K (n+1-(j+1+1)) * cap B (j+1+1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hv : cap B (j+1+1) = 0 := hvan L 1 _ (by omega)
      rw [hv, mul_zero]
    rw [hz, zero_add, add_comm]
  have hdual (i : ℕ) : cap C i = ((-1 : ℤ)^i) • cap D i := by
    have he := congrArg (fun c : TotalChowClass C₀ X.hom => c i)
      (homComponent_totalChernClassOfModule_dualSheaf C₀ X.hom M i)
    change TotalChowClass.homComponent i D i =
      (((-1 : ℤ)^i) • TotalChowClass.homComponent i C) i at he
    rw [TotalChowClass.zsmul_apply, TotalChowClass.homComponent_apply,
      TotalChowClass.homComponent_apply, ite_eq_left rfl, ite_eq_left rfl] at he
    dsimp only [cap]
    rw [he, TensorProduct.tmul_smul, map_zsmul, smul_smul, ← mul_pow,
      neg_mul_neg, one_mul, one_pow, one_smul]
  refine qrrFlowGRRCapTelescope (cap C) (cap K) T r a ((h0 M).trans (h0 A).symm)
    (hvan A (r-1) r (by omega)) ?_
  intro n
  rw [hdual, hsucc]

/-- The projective bundle relation after proper pushforward, for any
line quotient of the dual of the pulled-back bundle. -/
theorem qrrFlowGRRScheme_pushRelation (Z : Over B₀) [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType Z.hom] (N : Z.left.Modules) [IsFiniteLocallyFree.{0,0,0} N]
    (r : ℕ) [IsFiniteLocallyFreeOfRank.{0,0,0} N r] (hr : 1 ≤ r)
    (X : Over B₀) [IsLocallyNoetherian X.left] [LocallyOfFiniteType X.hom]
    (f : X ⟶ Z) [IsProper f.left] (L : X.left.Modules) [IsFiniteLocallyFree.{0,0,0} L]
    (hL : IsFiniteLocallyFreeOfRank.{0,0,0} L 1)
    (q : (ihom ((Scheme.Modules.pullback f.left).obj N)).obj (𝟙_ X.left.Modules) ⟶ L)
    [Epi q] (y : CS[X.hom]) (a : ℕ) :
    (∑ i ∈ Finset.range (r + 1),
      Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) Z.hom i
        ((1 : ℚ) ⊗ₜ[ℤ] (Stacks.Chow.totalChernClassOfModule C₀ Z.hom N) i)
        (Stacks.Chow.rationalProperChowPushforward C₀ X.hom Z.hom (f := f.left) (Over.w f)
          ((SchemeGRR.lineCap C₀ X.hom L ^ (r - i + a)) y))) = 0 := by
  let M := (Scheme.Modules.pullback f.left).obj N
  have hM : IsFiniteLocallyFreeOfRank.{0,0,0} M r :=
    Stacks.AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback f.left N r
  have : IsFiniteLocallyFree.{0,0,0} M := hM.isFiniteLocallyFree
  obtain ⟨e⟩ := qrrFlowGRRScheme_dualIso X.left M
  let p : dualSheaf M ⟶ L := e.inv ≫ q
  have hpE : Epi p := by unfold p; infer_instance
  have hsum := qrrFlowGRRScheme_quotientRelation X M L r hM hr hL p a
  let C := totalChernClassOfModule C₀ X.hom M
  let cap := fun (c : TotalChowClass C₀ X.hom) (i : ℕ) =>
    rationalChowCap C₀ (gysinSystemOfInvertible C₀) X.hom i ((1 : ℚ) ⊗ₜ[ℤ] c i)
  let push := rationalProperChowPushforward C₀ X.hom Z.hom (f := f.left) (Over.w f)
  have hpush (i : ℕ) (z : CS[X.hom]) :
      rationalChowCap C₀ (gysinSystemOfInvertible C₀) Z.hom i
        ((1 : ℚ) ⊗ₜ[ℤ] (totalChernClassOfModule C₀ Z.hom N) i) (push z) =
      push (cap C i z) := by
    have hp := rationalProperChowPushforward_comp_rationalChowCap C₀ X.hom Z.hom
      (f := f.left) (Over.w f) i ((1 : ℚ) ⊗ₜ[ℤ] (totalChernClassOfModule C₀ Z.hom N) i)
    rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
      ← TotalChowClass.res_apply_eq_chowCohomologyRestrictionOfEq,
      res_totalChernClassOfModule] at hp
    exact (LinearMap.congr_fun hp z).symm
  have hz := congrArg (fun A : Module.End ℚ (CS[X.hom]) => push (A y)) hsum
  rw [LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i _
  exact hpush i _

end HodgeAtoms
