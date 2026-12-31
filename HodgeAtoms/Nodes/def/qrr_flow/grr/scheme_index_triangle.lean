module

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_total
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DerivedChernClasses
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
import StacksFrontier.AlgebraicGeometry.FiberRank.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TriangleAdditivity
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectPowerSumChernCharacter
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.ConeChern
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectPowerSum
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.CategoryTheory.Triangulated.TriangleIso
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.CategoryTheory.Adjunction.Additive

/-! # The index of a bundle on a scheme over the stable maps -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree)
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
open Stacks.Chow (HasDefinedChernClasses)

namespace HodgeAtoms

open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance 10000] HasDerivedCategory.standard

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ

/-- For a resolution whose second and third terms push forward to bundles in degree zero,
the Chern character of the derived direct image of its first term is their difference. -/
theorem qrrFlowGRRScheme_indexTriangle (C T : Over B₀) [IsLocallyNoetherian T.left]
    (sT : T.left ⟶ B₀) [LocallyOfFiniteType sT] (q : C.left ⟶ T.left) [IsProper q] [Flat q]
    (N : C.left.Modules) (NA NB : T.left.Modules)
    [IsFiniteLocallyFree.{0, 0, 0} NA] [IsFiniteLocallyFree.{0, 0, 0} NB]
    (S : ShortComplex C.left.Modules) (hsS : S.ShortExact) (eVC : S.X₁ ≅ N)
    (eA : (derivedPushforwardModules q).obj
      ((DerivedCategory.singleFunctor C.left.Modules 0).obj S.X₂) ≅
      (DerivedCategory.singleFunctor T.left.Modules 0).obj NA)
    (eB : (derivedPushforwardModules q).obj
      ((DerivedCategory.singleFunctor C.left.Modules 0).obj S.X₃) ≅
      (DerivedCategory.singleFunctor T.left.Modules 0).obj NB) :
    ∃ hN : HasDefinedChernClasses ((derivedPushforwardModules q).obj
        ((DerivedCategory.singleFunctor C.left.Modules 0).obj N)),
      ∀ t : ℕ, Stacks.Chow.perfectChernCharacterComponent C₀ sT hN t =
        Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ sT NA t -
          Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ sT NB t := by
    classical
    -- The Chern character of a single finite locally free module.
    have hsingle : ∀ (M : T.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} M]
        (hM : HasDefinedChernClasses ((DerivedCategory.singleFunctor T.left.Modules 0).obj M))
        (t : ℕ),
        Stacks.Chow.perfectChernCharacterComponent C₀ sT hM t =
          Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ sT M t := by
      intro M _ hM t
      rw [Stacks.Chow.perfectChernCharacterComponent,
        Stacks.Chow.chernCharacterOfFiniteLocallyFree,
        Stacks.Chow.powerSumClassOfFiniteLocallyFree, Stacks.Chow.perfectPowerSumComponent]
      congr 1
      exact congrFun (Stacks.Chow.perfectPowerSum_eq_powerSumOfFiniteLocallyFree C₀ sT hM M
        (Iso.refl _) t) t
    -- Shifting negates the Chern character.
    have hshift_ch : ∀ {E : DerivedCategory T.left.Modules}
        (hE : HasDefinedChernClasses E) (hE1 : HasDefinedChernClasses (E⟦(1 : ℤ)⟧)) (t : ℕ),
        Stacks.Chow.perfectChernCharacterComponent C₀ sT hE1 t =
          -Stacks.Chow.perfectChernCharacterComponent C₀ sT hE t := by
      intro E hE hE1 t
      have hps : Stacks.Chow.perfectPowerSumComponent C₀ sT hE1 t =
          -Stacks.Chow.perfectPowerSumComponent C₀ sT hE t := by
        set H := hE.some with hHdef
        obtain ⟨rep⟩ := H.representation
        have e1 := ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          H.f.toLRSHom.toShHom).commShiftIso (1 : ℤ)).app E
        have e2 := (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso rep
        have e3 := ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app H.P).symm
        let H' : Stacks.Chow.EnvelopePresentation (E⟦(1 : ℤ)⟧) :=
          ⟨H.Y, H.f, H.envelope, (CategoryTheory.shiftFunctor _ (1 : ℤ)).obj H.P,
            Stacks.Chow.isLocallyBoundedFiniteLocallyFree_shift H.locallyBounded 1,
            ⟨e1 ≪≫ e2 ≪≫ e3⟩⟩
        have hres1 := Stacks.Chow.chowCohomologyRestriction_perfectPowerSumComponent
          C₀ sT hE1 t H'
        have hres := Stacks.Chow.chowCohomologyRestriction_perfectPowerSumComponent
          C₀ sT hE t H
        have hinj := Stacks.Chow.chowCohomologyRestriction_injective_of_isEnvelope C₀
          (Stacks.Chow.gysinSystemOfInvertible C₀) sT H.f (t : ℤ)
          (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) H.envelope
        apply hinj
        rw [map_neg, hres1, hres]
        have hcomp : ∀ (P : CochainComplex H.Y.Modules ℤ)
            (hP : Stacks.Chow.IsLocallyBoundedFiniteLocallyFree P),
            Stacks.Chow.complexPowerSumComponent C₀ (H.f ≫ sT) hP t =
              Stacks.Chow.powerSumComplex C₀ (H.f ≫ sT) hP t t := by
          intro P hP
          rw [Stacks.Chow.powerSumComplex_eq_complexPowerSum,
            Stacks.Chow.complexPowerSumComponent]
        change Stacks.Chow.complexPowerSumComponent C₀ (H.f ≫ sT)
            (Stacks.Chow.isLocallyBoundedFiniteLocallyFree_shift H.locallyBounded 1) t =
          -Stacks.Chow.complexPowerSumComponent C₀ (H.f ≫ sT) H.locallyBounded t
        simp only [hcomp]
        have hsum := congrFun (Stacks.Chow.powerSumComplex_shift_add C₀ (H.f ≫ sT)
          H.locallyBounded t) t
        simp only [Stacks.Chow.TotalChowClass.add_apply,
          Stacks.Chow.TotalChowClass.zero_apply] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      rw [Stacks.Chow.perfectChernCharacterComponent,
        Stacks.Chow.perfectChernCharacterComponent, hps, TensorProduct.tmul_neg]
    -- Defined Chern classes shift back.
    have hshift_defined : ∀ {E : DerivedCategory T.left.Modules}
        (hE : HasDefinedChernClasses (E⟦(1 : ℤ)⟧)), HasDefinedChernClasses E := by
      intro E hE
      obtain ⟨H⟩ := hE
      obtain ⟨rep⟩ := H.representation
      have e0 := (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        H.f.toLRSHom.toShHom).mapIso
          ((CategoryTheory.shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (by norm_num)).app E).symm
      have e1 := ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        H.f.toLRSHom.toShHom).commShiftIso (-1 : ℤ)).app (E⟦(1 : ℤ)⟧)
      have e2 := (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso rep
      have e3 := ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app H.P).symm
      exact ⟨⟨H.Y, H.f, H.envelope, (CategoryTheory.shiftFunctor _ (-1 : ℤ)).obj H.P,
        Stacks.Chow.isLocallyBoundedFiniteLocallyFree_shift H.locallyBounded (-1),
        ⟨e0 ≪≫ e1 ≪≫ e2 ≪≫ e3⟩⟩⟩
    let D := DerivedCategory.singleFunctor T.left.Modules 0
    let b : D.obj NA ⟶ D.obj NB := eA.inv ≫ (derivedPushforwardModules q).map
      ((DerivedCategory.singleFunctor C.left.Modules 0).map S.g) ≫ eB.hom
    let gNA := D.preimage b
    have hg : b = D.map gNA := (D.map_preimage b).symm
    set eV : (derivedPushforwardModules q).obj ((DerivedCategory.singleFunctor C.left.Modules 0).obj S.X₁) ≅
        (derivedPushforwardModules q).obj ((DerivedCategory.singleFunctor C.left.Modules 0).obj N) :=
      (derivedPushforwardModules q).mapIso ((DerivedCategory.singleFunctor C.left.Modules 0).mapIso eVC) with heVdef
    have hdistR : (CategoryTheory.Pretriangulated.Triangle.mk
        (eV.inv ≫ (derivedPushforwardModules q).map ((DerivedCategory.singleFunctor C.left.Modules 0).map S.f) ≫ eA.hom)
        (eA.inv ≫ (derivedPushforwardModules q).map ((DerivedCategory.singleFunctor C.left.Modules 0).map S.g) ≫ eB.hom)
        (eB.inv ≫ ((derivedPushforwardModules q).map hsS.singleδ ≫ ((derivedPushforwardModules q).commShiftIso (1 : ℤ)).hom.app _) ≫
          (CategoryTheory.shiftFunctor _ (1 : ℤ)).map eV.hom)) ∈
        distTriang (DerivedCategory T.left.Modules) :=
      CategoryTheory.Pretriangulated.distinguished_mk_of_iso
        ((derivedPushforwardModules q).map_distinguished hsS.singleTriangle hsS.singleTriangle_distinguished) eV eA eB
    set TR : CategoryTheory.Pretriangulated.Triangle (DerivedCategory T.left.Modules) :=
      CategoryTheory.Pretriangulated.Triangle.mk
        (eV.inv ≫ (derivedPushforwardModules q).map ((DerivedCategory.singleFunctor C.left.Modules 0).map S.f) ≫ eA.hom)
        (eA.inv ≫ (derivedPushforwardModules q).map ((DerivedCategory.singleFunctor C.left.Modules 0).map S.g) ≫ eB.hom)
        (eB.inv ≫ ((derivedPushforwardModules q).map hsS.singleδ ≫ ((derivedPushforwardModules q).commShiftIso (1 : ℤ)).hom.app _) ≫
          (CategoryTheory.shiftFunctor _ (1 : ℤ)).map eV.hom) with hTRdef
    have hrot : TR.rotate ∈
        distTriang (DerivedCategory T.left.Modules) :=
      CategoryTheory.Pretriangulated.rot_of_distTriang TR hdistR
    obtain ⟨h1, h2, h3, -, -, hadd, -⟩ :=
      Stacks.Chow.hasDefinedChernClasses_and_additive_of_map C₀ sT TR.rotate hrot
        ((CochainComplex.singleFunctor T.left.Modules 0).map gNA)
        (Stacks.Chow.isLocallyBoundedFiniteLocallyFree_single NA)
        (Stacks.Chow.isLocallyBoundedFiniteLocallyFree_single NB)
        (Iso.refl _)
        (Iso.refl _) (by
          simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
          have hmor : TR.rotate.mor₁ =
              eA.inv ≫ (derivedPushforwardModules q).map ((DerivedCategory.singleFunctor C.left.Modules 0).map S.g) ≫
                eB.hom := rfl
          rw [hmor]
          have h1 : DerivedCategory.Q.map
              ((CochainComplex.singleFunctor T.left.Modules 0).map gNA) =
              (DerivedCategory.singleFunctor T.left.Modules 0).map gNA := rfl
          rw [h1]
          exact hg.symm)
    refine ⟨hshift_defined h3, fun t => ?_⟩
    have hch := hadd t
    rw [hsingle NA h1 t, hsingle NB h2 t] at hch
    have hsh := hshift_ch (hshift_defined h3) h3 t
    exact eq_sub_iff_add_eq.mpr (by rw [hch, hsh]; abel)

end HodgeAtoms
