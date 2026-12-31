module


public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible

import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistGeneration
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheaf
import StacksFrontier.AlgebraicGeometry.Duality.AnyModelRightAdjoint.QcqsRightAdjointAnyModel
import StacksFrontier.AlgebraicGeometry.Duality.ProperFlatDualizing.PushforwardTensorDual
import StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.QuasiCompactBounded
import StacksFrontier.Homology.DerivedCategory.Bridge.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionUnconditional
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.UnitComparison
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceSectionMultiplication

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver derivedPushforwardModules)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Twists detect zero on projective space over an affine base**: if a perfect complex
`K` on `ℙⁿ_T`, `T` affine, has vanishing derived pushforward of every twist
`K(i)` for `0 ≤ i ≤ n`, then `K = 0`. Tensoring by `𝒪(i)` moves the hypothesis to
morphisms out of shifts of `𝒪(-i)`, the adjunction `Lπ^* ⊣ Rπ_*` moves them to the
base, and the twist-detection theorem for projective space over an affine base
(`Stacks.Duality.ProjectiveSpace.isZero_of_subsingleton_twistOver_shift_hom`, at the
locally small model) finishes, after transporting along the comparison of derived
category models; perfectness gives bounded-below and quasi-coherent cohomology. -/
theorem twistDetectsZeroAffine (T : Scheme.{u}) [IsAffine T] (n : ℕ)
    (K : DerivedCategory (projectiveSpaceOver n T).Modules)
    (hK : IsPerfect (X := (projectiveSpaceOver n T).toRingedSpace) K)
    (h : ∀ i : ℕ, i ≤ n → IsZero ((derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).obj
      (derivedTwist K (twistOver n T (i : ℤ))))) : IsZero K := by
  classical
  -- Step 1 (standard model): morphisms from shifts of `𝒪(-i)`, `i ≤ n`, to `K` vanish.
  have hA : ∀ i : ℕ, i ≤ n → ∀ q : ℤ, Subsingleton
      ((shiftFunctor _ q).obj ((DerivedCategory.singleFunctor _ 0).obj
        (twistOver n T (-(i : ℤ)))) ⟶ K) := by
    intro i hi q
    let G := Stacks.SheafOfModules.Invertible.tensorModuleFunctor (twistOver n T (i : ℤ))
    let Tf := G.mapDerivedCategory
    have : G.asEquivalence.functor.Additive := inferInstanceAs G.Additive
    have hTf : Tf.IsEquivalence :=
      inferInstanceAs (G.asEquivalence.functor.mapDerivedCategory.IsEquivalence)
    -- Tensoring by `𝒪(i)` sends `𝒪(-i)[q]` to `𝒪[q]`.
    have eSrc : Tf.obj ((shiftFunctor _ q).obj ((DerivedCategory.singleFunctor _ 0).obj
        (twistOver n T (-(i : ℤ))))) ≅
        (shiftFunctor _ q).obj ((DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules 0).obj
          (SheafOfModules.unit (projectiveSpaceOver n T).ringCatSheaf)) :=
      (Tf.commShiftIso q).app _ ≪≫ (shiftFunctor _ q).mapIso
        ((G.mapDerivedCategorySingleFunctor 0).app _ ≪≫
          (DerivedCategory.singleFunctor _ 0).mapIso
            (Stacks.Duality.ProjectiveSpace.tensorTwistOverNegIso n T (i : ℤ)))
    -- Tensoring by `𝒪(i)` is the derived twist by `𝒪(i)`.
    have essQ : (DerivedCategory.Q (C := (projectiveSpaceOver n T).Modules)).EssSurj :=
      inferInstance
    obtain ⟨P, ⟨e⟩⟩ := essQ.mem_essImage K
    have eTgt : Tf.obj K ≅ derivedTwist K (twistOver n T (i : ℤ)) :=
      Tf.mapIso e.symm ≪≫ (G.mapDerivedCategoryFactors.app P) ≪≫
        (derivedTwistQIso P (twistOver n T (i : ℤ))).symm ≪≫ derivedTwistMapIso e (twistOver n T (i : ℤ))
    -- Adjunction: morphisms `𝒪[q] ⟶ K(i)` correspond to morphisms over `T` into
    -- `Rπ_* K(i)`, which is zero.
    haveI : HasSheafify (Opens.grothendieckTopology T.toRingedSpace.carrier)
        AddCommGrpCat.{u} :=
      Stacks.AssociatedSheaf.hasModuleSheafify _
    haveI : (Opens.grothendieckTopology T.toRingedSpace.carrier).WEqualsLocallyBijective
        AddCommGrpCat.{u} :=
      Stacks.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective _
    have hunit0 : (derivedPullback (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor T.Modules 0).obj
          (SheafOfModules.unit T.ringCatSheaf)) ≅
        (DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules 0).obj
          (SheafOfModules.unit (projectiveSpaceOver n T).ringCatSheaf) :=
      Stacks.Cohomology.DerivedPullbackUnit.derivedPullbackUnitIso
        (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom
    have hunit : (derivedPullback (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).obj
        ((shiftFunctor _ q).obj ((DerivedCategory.singleFunctor T.Modules 0).obj
          (SheafOfModules.unit T.ringCatSheaf))) ≅
        (shiftFunctor _ q).obj ((DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules 0).obj
          (SheafOfModules.unit (projectiveSpaceOver n T).ringCatSheaf)) :=
      ((derivedPullback (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).commShiftIso q).app _ ≪≫
        (shiftFunctor _ q).mapIso hunit0
    haveI : Preadditive (DerivedCategory (SheafOfModules
        (Stacks.structureSheafRing (projectiveSpaceOver n T).toSheafedSpace))) :=
      inferInstance
    have hf : ∀ f : (shiftFunctor _ q).obj
        ((DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules 0).obj
        (SheafOfModules.unit (projectiveSpaceOver n T).ringCatSheaf)) ⟶ derivedTwist K (twistOver n T (i : ℤ)),
        f = 0 := by
      intro f
      have key : (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
            (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).homEquiv _ _
          ((Iso.homCongr hunit.symm (Iso.refl _)) f) = 0 :=
        (h i hi).eq_of_tgt _ _
      exact (Iso.homCongr hunit.symm (Iso.refl _)).injective (by
        have hc := congrArg ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
          (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).homEquiv _ _).symm key
        simp only [Equiv.symm_apply_apply] at hc
        rw [hc]
        apply ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
          (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).homEquiv _ _).injective
        rw [Equiv.apply_symm_apply]
        exact ((h i hi).eq_of_tgt _ _).symm)
    haveI hAdj : Subsingleton ((shiftFunctor _ q).obj
        ((DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules 0).obj
        (SheafOfModules.unit (projectiveSpaceOver n T).ringCatSheaf)) ⟶
        derivedTwist K (twistOver n T (i : ℤ))) :=
      ⟨fun a b => (hf a).trans (hf b).symm⟩
    exact ⟨fun a b => Tf.map_injective
      ((Iso.homCongr eSrc eTgt).injective (Subsingleton.elim _ _))⟩
  -- Step 2: perfectness gives bounded-below and quasi-coherent cohomology (standard model).
  obtain ⟨q₀, hq₀⟩ : ∃ a : ℤ, K.IsGE a := by
    obtain ⟨a, b, ha, -⟩ :=
      Stacks.AlgebraicGeometry.PerfectCohomology.exists_isGE_isLE_of_isPerfect
        (projectiveSpaceOver n T) K hK
    exact ⟨a, ha⟩
  have hqc : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj K).IsQuasicoherent :=
    fun j => Stacks.Duality.StandardModel.isQuasicoherent_homology_of_isPerfect K hK j
  -- Step 3: transport to the locally small model, where twist detection is proved.
  let hStd : HasDerivedCategory (projectiveSpaceOver n T).Modules :=
    HasDerivedCategory.standard _
  let hSmall : HasDerivedCategory (projectiveSpaceOver n T).Modules :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory _
  let E := Stacks.StacksDraft.DerivedModel.modelEquiv hStd hSmall
  let F := E.functor
  have hFshift : F.CommShift ℤ := inferInstance
  haveI : F.IsEquivalence := E.isEquivalence_functor
  have hHom' : ∀ i : ℕ, i ≤ n → ∀ q : ℤ, Subsingleton
      ((shiftFunctor _ q).obj ((@DerivedCategory.singleFunctor
        (projectiveSpaceOver n T).Modules _ _ hSmall 0).obj
        (twistOver n T (-(i : ℤ)))) ⟶ F.obj K) := by
    intro i hi q
    have eSingle : F.obj ((@DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules _ _ hStd 0).obj
        (twistOver n T (-(i : ℤ)))) ≅
        (@DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules _ _ hSmall 0).obj
          (twistOver n T (-(i : ℤ))) :=
      F.mapIso ((@DerivedCategory.singleFunctorIsoCompQ (projectiveSpaceOver n T).Modules _ _
        hStd 0).app _) ≪≫
        (Stacks.StacksDraft.DerivedModel.modelCompQIso hStd hSmall).app _ ≪≫
        ((@DerivedCategory.singleFunctorIsoCompQ (projectiveSpaceOver n T).Modules _ _
          hSmall 0).app _).symm
    have eSrc' : F.obj ((shiftFunctor _ q).obj
        ((@DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules _ _ hStd 0).obj
        (twistOver n T (-(i : ℤ))))) ≅
        (shiftFunctor _ q).obj ((@DerivedCategory.singleFunctor
          (projectiveSpaceOver n T).Modules _ _ hSmall 0).obj
          (twistOver n T (-(i : ℤ)))) :=
      (F.commShiftIso q).app _ ≪≫ (shiftFunctor _ q).mapIso eSingle
    have equiv1 : ((shiftFunctor _ q).obj ((@DerivedCategory.singleFunctor
        (projectiveSpaceOver n T).Modules _ _ hSmall 0).obj
        (twistOver n T (-(i : ℤ)))) ⟶ F.obj K) ≃
        (F.obj ((shiftFunctor _ q).obj
          ((@DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules _ _ hStd 0).obj
          (twistOver n T (-(i : ℤ))))) ⟶ F.obj K) :=
      Iso.homCongr eSrc'.symm (Iso.refl _)
    have hF : F.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful F
    have equiv2 : (F.obj ((shiftFunctor _ q).obj
          ((@DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules _ _ hStd 0).obj
          (twistOver n T (-(i : ℤ))))) ⟶ F.obj K) ≃
        ((shiftFunctor _ q).obj
          ((@DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules _ _ hStd 0).obj
          (twistOver n T (-(i : ℤ)))) ⟶ K) :=
      hF.homEquiv.symm
    haveI : Subsingleton ((shiftFunctor _ q).obj
        ((@DerivedCategory.singleFunctor (projectiveSpaceOver n T).Modules _ _ hStd 0).obj
        (twistOver n T (-(i : ℤ)))) ⟶ K) := hA i hi q
    exact ⟨fun a b => (equiv1.trans equiv2).injective (Subsingleton.elim _ _)⟩
  have hGE' := (@DerivedCategory.isGE_iff _ _ _ hSmall (F.obj K) q₀).2 (fun j hj =>
      IsZero.of_iso ((@DerivedCategory.isGE_iff _ _ _ hStd K q₀).1 hq₀ j hj)
        ((Stacks.StacksDraft.DerivedModel.modelEquivCompHomologyFunctorIso hStd hSmall j).app K))
  have hqc' : ∀ j : ℤ, ((@DerivedCategory.homologyFunctor (projectiveSpaceOver n T).Modules _ _
      hSmall j).obj (F.obj K)).IsQuasicoherent :=
    fun j => (Stacks.Duality.AnyModel.isClosedUnderIsomorphisms_isQuasicoherent _).of_iso
      (((Stacks.StacksDraft.DerivedModel.modelEquivCompHomologyFunctorIso hStd hSmall j).app K).symm)
      (hqc j)
  have hz' : IsZero (F.obj K) :=
    Stacks.Duality.ProjectiveSpace.isZero_of_subsingleton_twistOver_shift_hom n T (F.obj K) q₀
      hGE' hqc'
      (Stacks.Duality.ProjectiveSpace.subsingleton_twistOver_shift_hom n T (F.obj K) hHom')
  exact (Stacks.StacksDraft.DerivedModel.isZero_modelEquiv_functor_obj_iff hStd hSmall K).1 hz'

end HodgeAtoms.SchemeGRR
