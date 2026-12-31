module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Properties
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_diagonal_eq_locus
import StacksFrontier.RingTheory.Branches.Miscellaneous.UnramifiedNeighborhood
import StacksFrontier.AlgebraicGeometry.Properties.Unibranch
import StacksFrontier.AlgebraicGeometry.Properties.PrincipalOpens.GeometricBranches
import StacksFrontier.Topology.Algebra.AdicTopology.EtaleModWeakIdeal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericFibreOrdLocallyIntegral
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusFibre
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleCapRuleDetermination
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.DvrChowSituation
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.DedekindBase
import StacksFrontier.AlgebraicGeometry.Spaces.FlatModuleTorsionFree
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Local
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Localization.AtPrime.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct
open IsLocalRing

universe u

namespace HodgeAtoms

/-- Étale extension of a section over the generic point of a valuation ring. This is the
geometric core of the valuative step: a section of a separated unramified atlas over the
generic fibre extends to an étale neighbourhood meeting the special fibre, and the agreement
with the generic section extends over the whole neighbourhood. -/
theorem exists_etale_extension_section
    {V0 K : Type u} [CommRing V0] [IsDomain V0] [ValuationRing V0] [Field K] [Algebra V0 K]
    [IsFractionRing V0 K]
    {P : Scheme.{u}} [IsAffine P] [IsIntegral P] [Stacks.AlgebraicGeometry.IsNormal P]
    (p : P ⟶ Spec (.of V0)) [Flat p]
    {I : SchemePresheaf.{u}} (q : I ⟶ yoneda.obj P) (hsep : Stack.IsSeparatedHom q)
    (pi : Stack.EtalePresentation I)
    (hun : FormallyUnramified (yoneda.preimage (pi.a ≫ q)))
    (hlft : LocallyOfFiniteType (yoneda.preimage (pi.a ≫ q)))
    (e : Spec (.of V0) ⟶ P) (he : e ≫ p = 𝟙 _)
    (eps : yoneda.obj (Spec (.of V0)) ⟶ I) (heps : eps ≫ q = yoneda.map e)
    (s : yoneda.obj (pullback p (Spec.map (CommRingCat.ofHom (algebraMap V0 K)))) ⟶ I)
    (hs : s ≫ q = yoneda.map (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap V0 K)))))
    (hcomp : yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap V0 K))) ≫ eps =
       yoneda.map (pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap V0 K)) ≫ e)
         (𝟙 (Spec (.of K))) (by simp [he])) ≫ s) :
    ∃ (Q : Scheme.{u}) (c : Q ⟶ P) (m : yoneda.obj Q ⟶ I),
      Etale c ∧ IsIntegral Q ∧ m ≫ q = yoneda.map c ∧
      (∃ z : Q, (c ≫ p) z = closedPoint V0) ∧
      yoneda.map (pullback.fst c (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap V0 K))))) ≫ m =
        yoneda.map (pullback.snd c (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap V0 K))))) ≫ s := by
  let j : Spec (.of K) ⟶ Spec (.of V0) :=
    Spec.map (CommRingCat.ofHom (algebraMap V0 K))
  let PK : Scheme.{u} := pullback p j
  let q1 : PK ⟶ P := pullback.fst p j
  let q2 : PK ⟶ Spec (.of K) := pullback.snd p j
  let secK : Spec (.of K) ⟶ PK :=
    pullback.lift (j ≫ e) (𝟙 _) (by simp [he])
  have hsecK_q1 : secK ≫ q1 = j ≫ e := pullback.lift_fst _ _ _
  have hsecK_q2 : secK ≫ q2 = 𝟙 _ := pullback.lift_snd _ _ _
  have hcomp' : yoneda.map j ≫ eps = yoneda.map secK ≫ s := hcomp
  let U0 : Scheme.{u} := pi.U
  let a : yoneda.obj U0 ⟶ I := pi.a
  let v : U0 ⟶ P := yoneda.preimage (a ≫ q)
  have hv : yoneda.map v = a ≫ q := yoneda.map_preimage _
  -- Step 1: an étale cover of the special fibre and a point over the generic point.
  obtain ⟨C', cP, fstC, hpbC⟩ := pi.isEtaleAtlas.etale.1 eps
  have hcPE : Etale cP := pi.isEtaleAtlas.etale.2 eps fstC cP hpbC
  have hcPS : Surjective cP := pi.isEtaleAtlas.surjective.2 eps fstC cP hpbC
  let cV : C' ⟶ U0 := yoneda.preimage fstC
  have hcVmap : yoneda.map cV = fstC := yoneda.map_preimage _
  have hcVv : cV ≫ v = cP ≫ e := by
    apply yoneda.map_injective
    calc
      yoneda.map (cV ≫ v) = yoneda.map cV ≫ yoneda.map v := by rw [yoneda.map_comp]
      _ = fstC ≫ a ≫ q := by rw [hcVmap, hv]
      _ = (fstC ≫ a) ≫ q := (Category.assoc _ _ _).symm
      _ = (yoneda.map cP ≫ eps) ≫ q := by rw [hpbC.w]
      _ = yoneda.map cP ≫ eps ≫ q := Category.assoc _ _ _
      _ = yoneda.map cP ≫ yoneda.map e := by rw [heps]
      _ = yoneda.map (cP ≫ e) := by rw [yoneda.map_comp]
  have hcVp : (cV ≫ v) ≫ p = cP := by
    rw [hcVv, Category.assoc, he, Category.comp_id]
  let ηV : Spec (.of V0) := genericPoint (Spec (.of V0))
  obtain ⟨c', hc'⟩ := hcPS.surj (closedPoint V0)
  have hflatcP : Flat cP := inferInstance
  have hgen : GeneralizingMap (⇑cP) := @AlgebraicGeometry.Flat.generalizingMap _ _ cP hflatcP
  have hηc' : ηV ⤳ cP c' := by
    rw [hc']
    exact IsLocalRing.specializes_closedPoint ηV
  obtain ⟨c1, hc1c', hcPc1⟩ := hgen (a := c') (b := ηV) hηc'
  let z0 : U0 := cV c'
  -- Step 2: pull the atlas back along the generic section `s`, and lift a point over the
  -- generic fibre to it.
  obtain ⟨O, oK, fstO, hpbO⟩ := pi.isEtaleAtlas.etale.1 s
  have hOE : Etale oK := pi.isEtaleAtlas.etale.2 s fstO oK hpbO
  have hOS : Surjective oK := pi.isEtaleAtlas.surjective.2 s fstO oK hpbO
  let oU : O ⟶ U0 := yoneda.preimage fstO
  have hoUmap : yoneda.map oU = fstO := yoneda.map_preimage _
  have hoUv : oU ≫ v = oK ≫ q1 := by
    apply yoneda.map_injective
    calc
      yoneda.map (oU ≫ v) = yoneda.map oU ≫ yoneda.map v := by rw [yoneda.map_comp]
      _ = fstO ≫ a ≫ q := by rw [hoUmap, hv]
      _ = (fstO ≫ a) ≫ q := (Category.assoc _ _ _).symm
      _ = (yoneda.map oK ≫ s) ≫ q := by rw [hpbO.w]
      _ = yoneda.map oK ≫ s ≫ q := Category.assoc _ _ _
      _ = yoneda.map oK ≫ yoneda.map q1 := by rw [hs]
      _ = yoneda.map (oK ≫ q1) := by rw [yoneda.map_comp]
  let L : CommRingCat.{u} := C'.residueField c1
  let κc1 : Spec L ⟶ C' := C'.fromSpecResidueField c1
  let φ0 : CommRingCat.of V0 ⟶ L := Spec.preimage (κc1 ≫ cP)
  have hφ0map : Spec.map φ0 = κc1 ≫ cP := Spec.map_preimage _
  have hclosed_κc1 : κc1 (closedPoint L) = c1 := Scheme.fromSpecResidueField_apply c1 (closedPoint L)
  have hφ0point : Spec.map φ0 (closedPoint L) = ηV := by
    rw [hφ0map]
    change cP (κc1 (closedPoint L)) = ηV
    rw [hclosed_κc1, hcPc1]
  have hηV_ideal : (ηV : PrimeSpectrum V0).asIdeal = ⊥ := by
    rw [show ηV = (⊥ : PrimeSpectrum V0) from
      AlgebraicGeometry.genericPoint_eq_bot_of_affine (CommRingCat.of V0)]
    simp
  have hφ0inj : Function.Injective φ0.hom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have hclosed_ideal : (closedPoint L).asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    have h1 : (Spec.map φ0 (closedPoint L)).asIdeal =
        Ideal.comap φ0.hom (closedPoint L).asIdeal := rfl
    rw [hφ0point, hclosed_ideal, hηV_ideal] at h1
    rw [RingHom.ker_eq_comap_bot]
    exact h1.symm
  let liftK : K →+* L := IsFractionRing.lift (g := φ0.hom) hφ0inj
  have hliftK_alg : ∀ x : V0, liftK (algebraMap V0 K x) = φ0.hom x :=
    fun x => IsFractionRing.lift_algebraMap hφ0inj x
  let fK : Spec L ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom liftK)
  have hfKj : fK ≫ j = κc1 ≫ cP := by
    have hring : CommRingCat.ofHom (algebraMap V0 K) ≫ CommRingCat.ofHom liftK = φ0 := by
      ext x
      exact hliftK_alg x
    have hspec := congrArg Spec.map hring
    rw [Spec.map_comp, hφ0map] at hspec
    exact hspec
  let PKmap : Spec L ⟶ PK :=
    pullback.lift (κc1 ≫ cV ≫ v) fK (by
      calc
        (κc1 ≫ cV ≫ v) ≫ p = κc1 ≫ ((cV ≫ v) ≫ p) := by simp [Category.assoc]
        _ = κc1 ≫ cP := by rw [hcVp]
        _ = fK ≫ j := hfKj.symm)
  have hPKmap_q1 : PKmap ≫ q1 = κc1 ≫ cV ≫ v := pullback.lift_fst _ _ _
  have hPKmap_q2 : PKmap ≫ q2 = fK := pullback.lift_snd _ _ _
  have hPKmap_sec : PKmap = fK ≫ secK := by
    apply pullback.hom_ext
    · rw [hPKmap_q1, Category.assoc, hsecK_q1]
      calc
        (κc1 ≫ cV) ≫ v = κc1 ≫ (cV ≫ v) := Category.assoc _ _ _
        _ = κc1 ≫ (cP ≫ e) := by rw [hcVv]
        _ = (κc1 ≫ cP) ≫ e := (Category.assoc _ _ _).symm
        _ = (fK ≫ j) ≫ e := by rw [hfKj]
        _ = fK ≫ (j ≫ e) := Category.assoc _ _ _
    · rw [hPKmap_q2, Category.assoc, hsecK_q2, Category.comp_id]
  have hconeO : yoneda.map (κc1 ≫ cV) ≫ a = yoneda.map PKmap ≫ s := by
    calc
      yoneda.map (κc1 ≫ cV) ≫ a =
          (yoneda.map κc1 ≫ yoneda.map cV) ≫ a := by rw [yoneda.map_comp]
      _ = yoneda.map κc1 ≫ (yoneda.map cV ≫ a) := Category.assoc _ _ _
      _ = yoneda.map κc1 ≫ (fstC ≫ a) := by rw [hcVmap]
      _ = yoneda.map κc1 ≫ (yoneda.map cP ≫ eps) := by rw [hpbC.w]
      _ = (yoneda.map κc1 ≫ yoneda.map cP) ≫ eps := (Category.assoc _ _ _).symm
      _ = yoneda.map (κc1 ≫ cP) ≫ eps := by rw [yoneda.map_comp]
      _ = (yoneda.map fK ≫ yoneda.map j) ≫ eps := by rw [← hfKj, yoneda.map_comp]
      _ = yoneda.map fK ≫ (yoneda.map j ≫ eps) := Category.assoc _ _ _
      _ = yoneda.map fK ≫ (yoneda.map secK ≫ s) := by rw [hcomp']
      _ = (yoneda.map fK ≫ yoneda.map secK) ≫ s := (Category.assoc _ _ _).symm
      _ = yoneda.map (fK ≫ secK) ≫ s := by rw [yoneda.map_comp]
      _ = yoneda.map PKmap ≫ s := by rw [hPKmap_sec]
  let lOpre : yoneda.obj (Spec L) ⟶ yoneda.obj O :=
    hpbO.lift (yoneda.map (κc1 ≫ cV)) (yoneda.map PKmap) hconeO
  let lO : Spec L ⟶ O := yoneda.preimage lOpre
  have hlOmap : yoneda.map lO = lOpre := yoneda.map_preimage _
  have hlO_U : lO ≫ oU = κc1 ≫ cV := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, hlOmap, hoUmap]
    exact hpbO.lift_fst _ _ _
  have hlO_K : lO ≫ oK = PKmap := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, hlOmap]
    exact hpbO.lift_snd _ _ _
  let o : O := lO (closedPoint L)
  let w : U0 := oU o
  have hw_c1 : w = cV c1 := by
    change oU (lO (closedPoint L)) = cV c1
    have h := congrArg (fun f : Spec L ⟶ U0 => f (closedPoint L)) hlO_U
    change oU (lO (closedPoint L)) = (κc1 ≫ cV) (closedPoint L) at h
    rw [h]
    change cV (κc1 (closedPoint L)) = cV c1
    rw [hclosed_κc1]
  have hwz0 : w ⤳ z0 := by
    rw [hw_c1]
    exact hc1c'.map cV.continuous
  have hq1oK : q1 (oK o) = v w := by
    have h := congrArg (fun f : O ⟶ P => f o) hoUv
    change v (oU o) = q1 (oK o) at h
    exact h.symm
  -- Step 3: affine charts and the ring-level valuative step.
  obtain ⟨W, hW, hz0W⟩ := Stacks.Chow.exists_isAffineOpen_mem z0
  let A : Type u := Γ(P, ⊤)
  let B : Type u := Γ(U0, W)
  let φ : A →+* B := (v.appLE ⊤ W le_top).hom
  letI : Algebra A B := φ.toAlgebra
  let qP : PrimeSpectrum A := (isAffineOpen_top P).primeIdealOf ⟨v z0, trivial⟩
  let qW : PrimeSpectrum B := hW.primeIdealOf ⟨z0, hz0W⟩
  let pI : Ideal A := qP.asIdeal
  let qI : Ideal B := qW.asIdeal
  haveI hpI : pI.IsPrime := qP.isPrime
  haveI hqI : qI.IsPrime := qW.isPrime
  have hcomap_pt : qW.comap φ = qP :=
    IsAffineOpen.comap_primeIdealOf_appLE (f := v) (x := z0) (U := ⊤)
      (isAffineOpen_top P) W hW le_top hz0W
  have hcomap_id : qI.comap φ = pI := by
    change (qW.comap φ).asIdeal = qP.asIdeal
    rw [hcomap_pt]
  have hLies : qI.LiesOver pI := by
    refine ⟨?_⟩
    change pI = Ideal.comap φ qI
    exact hcomap_id.symm
  haveI hLiesI : qI.LiesOver pI := hLies
  have hPne : Nonempty (⊤ : P.Opens) := by
    obtain ⟨x₀⟩ := (inferInstance : IsIntegral P).nonempty
    exact ⟨⟨x₀, trivial⟩⟩
  haveI : Nonempty (⊤ : P.Opens) := hPne
  haveI hAdom : IsDomain A := (inferInstance : IsIntegral P).component_integral (⊤ : P.Opens)
  -- `A_{pI}` is geometrically unibranch because it is the stalk of the normal scheme `P`.
  letI : Algebra A (P.presheaf.stalk (v z0)) :=
    TopCat.Presheaf.algebra_section_stalk P.presheaf (⟨v z0, trivial⟩ : (⊤ : P.Opens))
  have hlocP : IsLocalization.AtPrime (P.presheaf.stalk (v z0)) pI :=
    (isAffineOpen_top P).isLocalization_stalk (⟨v z0, trivial⟩ : (⊤ : P.Opens))
  let eP_alg : Localization.AtPrime pI ≃ₐ[A] P.presheaf.stalk (v z0) :=
    IsLocalization.algEquiv pI.primeCompl (Localization.AtPrime pI)
      (P.presheaf.stalk (v z0))
  let eP : Localization.AtPrime pI ≃+* P.presheaf.stalk (v z0) := eP_alg.toRingEquiv
  have hGUstalk : Stacks.IsGeometricallyUnibranchRing (P.presheaf.stalk (v z0)) :=
    Stacks.AlgebraicGeometry.isGeometricallyUnibranch_of_isNormal (X := P) (v z0)
  have hGUloc : Stacks.IsGeometricallyUnibranchRing (Localization.AtPrime pI) :=
    Stacks.isGeometricallyUnibranchRing_of_ringEquiv eP.symm hGUstalk
  have hgeom : Stacks.IsGeometricallyUnibranch (Localization.AtPrime pI) :=
    (Stacks.AlgebraicGeometry.isGeometricallyUnibranch_iff_isGeometricallyUnibranchRing
      (Localization.AtPrime pI)).mpr hGUloc
  -- Unramifiedness at `qI`.
  haveI hFUV : FormallyUnramified v := hun
  haveI hLFTV : LocallyOfFiniteType v := hlft
  have hFU_app : φ.FormallyUnramified :=
    FormallyUnramified.formallyUnramified_appLE v (isAffineOpen_top P) hW le_top
  have hFT_app : φ.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE v (isAffineOpen_top P) hW le_top
  have hFUAlg : Algebra.FormallyUnramified A B := by
    rw [← RingHom.formallyUnramified_algebraMap]
    rw [RingHom.algebraMap_toAlgebra]
    exact hFU_app
  have hFTAlg : Algebra.FiniteType A B := by
    rw [← RingHom.finiteType_algebraMap]
    rw [RingHom.algebraMap_toAlgebra]
    exact hFT_app
  haveI hUnramAB : Algebra.Unramified A B := ⟨hFUAlg, hFTAlg⟩
  have hUnramLoc : Algebra.Unramified B (Localization.Away (1 : B)) :=
    Algebra.Unramified.of_isLocalization_Away (1 : B)
  have hUnramComp : Algebra.Unramified A (Localization.Away (1 : B)) :=
    Algebra.Unramified.comp (R := A) (A := B) (B := Localization.Away (1 : B))
  have hunram : ∃ f : B, f ∉ qI ∧ Algebra.Unramified A (Localization.Away f) := by
    refine ⟨1, ?_, hUnramComp⟩
    intro h1
    exact hqI.ne_top ((Ideal.eq_top_iff_one (I := qI)).mpr h1)
  -- Injectivity of the stalk map `O_{P,v(z0)} ⟶ O_{U0,z0}`, via the generic point.
  haveI hEtaleO : Etale oK := hOE
  haveI hFlatJ : Flat j :=
    Stacks.AlgebraicGeometry.flat_Spec_map_algebraMap_of_isFractionRing V0 K
  have hflat_ov : Flat (oU ≫ v) :=
    hoUv ▸ (inferInstance : Flat (oK ≫ q1))
  have hflat_stalk : ((oU ≫ v).stalkMap o).hom.Flat :=
    @AlgebraicGeometry.Flat.stalkMap _ _ (oU ≫ v) hflat_ov o
  have hpt_ov : (oU ≫ v) o = v w := rfl
  haveI hRdom : IsDomain (P.presheaf.stalk ((oU ≫ v) o)) :=
    hpt_ov.symm ▸ ((inferInstance : Stacks.AlgebraicGeometry.IsNormal P).stalk_isDomain (v w))
  have hflat_inj : Function.Injective ((oU ≫ v).stalkMap o).hom := by
    let R := P.presheaf.stalk ((oU ≫ v) o)
    let S := O.presheaf.stalk o
    let f : R →+* S := ((oU ≫ v).stalkMap o).hom
    have hf : f.Flat := hflat_stalk
    letI : Algebra R S := f.toAlgebra
    have hFlatRS : Module.Flat R S := hf
    haveI hTF : Module.IsTorsionFree R S := Module.Flat.isTorsionFree
    intro a b hab
    by_contra hne
    have hd : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hreg : IsRegular (a - b) := isRegular_iff_ne_zero.mpr hd
    have hsmul : IsSMulRegular S (a - b) := Module.IsTorsionFree.isSMulRegular hreg
    have h0 : (a - b) • (1 : S) = 0 := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      change f (a - b) * 1 = 0
      rw [mul_one, map_sub, hab, sub_self]
    have h10 : (1 : S) = 0 := by
      apply hsmul
      change (a - b) • (1 : S) = (a - b) • (0 : S)
      rw [h0, smul_zero]
    exact one_ne_zero h10
  have hspecP : v w ⤳ v z0 := v.base.hom.map_specializes hwz0
  have hstalk_spec : P.presheaf.stalkSpecializes hspecP ≫ v.stalkMap w =
      v.stalkMap z0 ≫ U0.presheaf.stalkSpecializes hwz0 :=
    Scheme.Hom.stalkSpecializes_stalkMap v w z0 hwz0
  have hroute : v.stalkMap z0 ≫ U0.presheaf.stalkSpecializes hwz0 ≫ oU.stalkMap o =
      P.presheaf.stalkSpecializes hspecP ≫ (oU ≫ v).stalkMap o := by
    calc
      v.stalkMap z0 ≫ U0.presheaf.stalkSpecializes hwz0 ≫ oU.stalkMap o =
          (v.stalkMap z0 ≫ U0.presheaf.stalkSpecializes hwz0) ≫ oU.stalkMap o :=
        (Category.assoc _ _ _).symm
      _ = (P.presheaf.stalkSpecializes hspecP ≫ v.stalkMap w) ≫ oU.stalkMap o := by
        rw [hstalk_spec]
      _ = P.presheaf.stalkSpecializes hspecP ≫
          (v.stalkMap w ≫ oU.stalkMap o) := Category.assoc _ _ _
      _ = P.presheaf.stalkSpecializes hspecP ≫ (oU ≫ v).stalkMap o := by
        rw [Scheme.Hom.stalkMap_comp oU v o]
  have hroute_inj : Function.Injective
      ((P.presheaf.stalkSpecializes hspecP ≫ (oU ≫ v).stalkMap o).hom) := by
    have hsinj : Function.Injective (P.presheaf.stalkSpecializes hspecP).hom :=
      Stacks.AlgebraicGeometry.stalkSpecializes_injective_of_isIntegral hspecP
    intro x y hxy
    apply hsinj
    apply hflat_inj
    exact hxy
  have hC_inj : Function.Injective
      ((v.stalkMap z0 ≫ U0.presheaf.stalkSpecializes hwz0 ≫ oU.stalkMap o).hom) := by
    rw [hroute]
    exact hroute_inj
  have hinj_v : Function.Injective (v.stalkMap z0).hom := by
    intro x y hxy
    apply hC_inj
    change ((oU.stalkMap o).hom.comp ((U0.presheaf.stalkSpecializes hwz0).hom.comp
      (v.stalkMap z0).hom)) x =
      ((oU.stalkMap o).hom.comp ((U0.presheaf.stalkSpecializes hwz0).hom.comp
      (v.stalkMap z0).hom)) y
    simp only [RingHom.comp_apply, hxy]
  -- Compare the localization map with the stalk map.
  letI : Algebra B (U0.presheaf.stalk z0) :=
    TopCat.Presheaf.algebra_section_stalk U0.presheaf (⟨z0, hz0W⟩ : W)
  have hlocW : IsLocalization.AtPrime (U0.presheaf.stalk z0) qI :=
    hW.isLocalization_stalk (⟨z0, hz0W⟩ : W)
  let eU_alg : Localization.AtPrime qI ≃ₐ[B] U0.presheaf.stalk z0 :=
    IsLocalization.algEquiv qI.primeCompl (Localization.AtPrime qI)
      (U0.presheaf.stalk z0)
  let eU : Localization.AtPrime qI ≃+* U0.presheaf.stalk z0 := eU_alg.toRingEquiv
  letI algLies : Algebra (Localization.AtPrime pI) (Localization.AtPrime qI) :=
    Localization.AtPrime.algebraOfLiesOver pI qI
  have hθdef :
      @algebraMap (Localization.AtPrime pI) (Localization.AtPrime qI) _ _ algLies =
        Localization.localRingHom pI qI (algebraMap A B)
          (hLies.over) := by
    change @algebraMap (Localization.AtPrime pI) (Localization.AtPrime qI) _ _
      (Localization.localRingHom pI qI (algebraMap A B)
        (hLies.over)).toAlgebra = _
    exact RingHom.algebraMap_toAlgebra _
  have hsquare :
      (eU : Localization.AtPrime qI →+* U0.presheaf.stalk z0).comp
          (algebraMap (Localization.AtPrime pI) (Localization.AtPrime qI)) =
        ((v.stalkMap z0).hom).comp
          (eP : Localization.AtPrime pI →+* P.presheaf.stalk (v z0)) := by
    apply IsLocalization.ringHom_ext (M := pI.primeCompl)
    ext x
    change eU (algebraMap (Localization.AtPrime pI) (Localization.AtPrime qI)
        (algebraMap A (Localization.AtPrime pI) x)) =
      (v.stalkMap z0).hom (eP (algebraMap A (Localization.AtPrime pI) x))
    rw [hθdef, Localization.localRingHom_to_map]
    have hAB : algebraMap A B x = φ x := by
      rw [RingHom.algebraMap_toAlgebra]
    rw [hAB]
    rw [show eU (algebraMap B (Localization.AtPrime qI) (φ x)) =
        algebraMap B (U0.presheaf.stalk z0) (φ x) from eU_alg.commutes (φ x)]
    rw [show eP (algebraMap A (Localization.AtPrime pI) x) =
        algebraMap A (P.presheaf.stalk (v z0)) x from eP_alg.commutes x]
    rw [TopCat.Presheaf.stalk_open_algebraMap (F := U0.presheaf) (x := (⟨z0, hz0W⟩ : W))]
    rw [TopCat.Presheaf.stalk_open_algebraMap (F := P.presheaf)
      (x := (⟨v z0, trivial⟩ : (⊤ : P.Opens)))]
    have happ := Scheme.Hom.appLE_germ v ⊤ W le_top (x := z0) hz0W
    have happ_x := congrArg (fun h => h.hom x) happ
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using happ_x
  let hinj : Function.Injective
      (letI := Localization.AtPrime.algebraOfLiesOver pI qI
       algebraMap (Localization.AtPrime pI) (Localization.AtPrime qI)) := by
    intro a b hab
    apply eP.injective
    apply hinj_v
    have ha : eU (algebraMap (Localization.AtPrime pI) (Localization.AtPrime qI) a) =
        (v.stalkMap z0).hom (eP a) := by
      simpa [RingHom.comp_apply] using
        congrArg (fun f : Localization.AtPrime pI →+* U0.presheaf.stalk z0 => f a) hsquare
    have hb : eU (algebraMap (Localization.AtPrime pI) (Localization.AtPrime qI) b) =
        (v.stalkMap z0).hom (eP b) := by
      simpa [RingHom.comp_apply] using
        congrArg (fun f : Localization.AtPrime pI →+* U0.presheaf.stalk z0 => f b) hsquare
    rw [← ha, ← hb, hab]
  obtain ⟨g, hgq, hEtaleRing⟩ :=
    Stacks.exists_etale_away_of_isGeometricallyUnibranch_of_isUnramifiedAt
      pI qI hgeom hunram hinj
  -- Step 4: turn the ring-theoretic étale neighbourhood into a scheme neighbourhood.
  let Q1 : U0.Opens := U0.basicOpen g
  have hQ1aff : IsAffineOpen Q1 := hW.basicOpen g
  have hz0Q1 : z0 ∈ Q1 := by
    change z0 ∈ U0.basicOpen g
    rw [← IsAffineOpen.fromSpec_image_basicOpen hW g]
    refine ⟨qW, ?_, ?_⟩
    · exact hgq
    · exact hW.fromSpec_primeIdealOf ⟨z0, hz0W⟩
  have hQ1W : Q1 ≤ W := Scheme.basicOpen_le U0 g
  haveI hQloc : IsLocalization.Away g (Γ(U0, Q1)) := hW.isLocalization_basicOpen g
  let eQ_alg : (Γ(U0, Q1) : Type u) ≃ₐ[B] Localization.Away g :=
    IsLocalization.algEquiv (Submonoid.powers g) (Γ(U0, Q1)) (Localization.Away g)
  let eQ : (Γ(U0, Q1) : Type u) ≃+* Localization.Away g := eQ_alg.toRingEquiv
  let g0 : A →+* Γ(U0, Q1) := (v.appLE ⊤ Q1 le_top).hom
  have hg0_cat : v.appLE ⊤ Q1 le_top =
      v.appLE ⊤ W le_top ≫ U0.presheaf.map (homOfLE hQ1W).op := by
    symm
    exact Scheme.Hom.appLE_map (f := v) (U := ⊤) (V := W) (V' := Q1) (e := le_top)
      (i := (homOfLE hQ1W).op)
  have heQ_comp : ((eQ : (Γ(U0, Q1) : Type u) →+* Localization.Away g).comp g0) =
      algebraMap A (Localization.Away g) := by
    ext x
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A B (Localization.Away g)]
    have hg0x : g0 x = (U0.presheaf.map (homOfLE hQ1W).op).hom (φ x) := by
      have hhom : g0 = (U0.presheaf.map (homOfLE hQ1W).op).hom.comp φ := by
        change (v.appLE ⊤ Q1 le_top).hom = _
        rw [hg0_cat]
        rfl
      exact congrArg (fun f : A →+* Γ(U0, Q1) => f x) hhom
    rw [hg0x]
    have hres_eq : (U0.presheaf.map (homOfLE hQ1W).op).hom (φ x) =
        algebraMap B (Γ(U0, Q1)) (φ x) := by
      change (U0.presheaf.map (homOfLE hQ1W).op).hom (φ x) =
        (U0.presheaf.map (homOfLE (Scheme.basicOpen_le U0 g)).op).hom (φ x)
      rfl
    rw [hres_eq]
    exact eQ_alg.commutes (φ x)
  have hring_etale_g0 : g0.Etale :=
    Stacks.RingHom.etale_of_ringEquiv_comp g0 eQ
      (by
        rw [heQ_comp]
        exact RingHom.etale_algebraMap.mpr hEtaleRing)
  have hres_etale : Etale (v.resLE ⊤ Q1 le_top) :=
    (AlgebraicGeometry.HasRingHomProperty.resLE_iff (P := @AlgebraicGeometry.Etale)
      (f := v) (U := ⊤) (hU := isAffineOpen_top P) (V := Q1) (hV := hQ1aff)
      (hVU := le_top)).mpr hring_etale_g0
  have hQ1_etale : Etale (Q1.ι ≫ v) := by
    haveI : Etale (v.resLE ⊤ Q1 le_top) := hres_etale
    rw [← Scheme.Hom.resLE_comp_ι (f := v) (U := ⊤) (V := Q1) (e := le_top)]
    infer_instance
  let z1 : Q1.toScheme := ⟨z0, hz0Q1⟩
  let c1 : Q1.toScheme ⟶ P := Q1.ι ≫ v
  haveI hc1_etale : Etale c1 := hQ1_etale
  obtain ⟨Wint, hz1Wint, hWintInt⟩ :=
    Stacks.EtaleCohomology.exists_isIntegral_opens_of_etale (X := P) (Y := Q1.toScheme) c1 z1
  let zW : Wint.toScheme := ⟨z1, hz1Wint⟩
  obtain ⟨Qaff, hQaff_aff, hzWQaff⟩ := Stacks.Chow.exists_isAffineOpen_mem zW
  let Q : Scheme.{u} := Qaff.toScheme
  let qU : Q ⟶ U0 := Qaff.ι ≫ Wint.ι ≫ Q1.ι
  let c : Q ⟶ P := qU ≫ v
  let m : yoneda.obj Q ⟶ I := yoneda.map qU ≫ a
  haveI hQne : Nonempty Q := ⟨⟨zW, hzWQaff⟩⟩
  haveI hWintIntI : IsIntegral Wint.toScheme := hWintInt
  have hQ_int : IsIntegral Q :=
    AlgebraicGeometry.isIntegral_of_isOpenImmersion Qaff.ι
  have hqU_eq : qU = (Qaff.ι ≫ Wint.ι) ≫ Q1.ι := by
    simp only [qU, Category.assoc]
  have hQ_etale : Etale c := by
    haveI hQ1_etale_I : Etale (Q1.ι ≫ v) := hQ1_etale
    rw [show c = (Qaff.ι ≫ Wint.ι) ≫ (Q1.ι ≫ v) by
      simp only [c, hqU_eq, Category.assoc]]
    infer_instance
  have hQ_c_q : m ≫ q = yoneda.map c := by
    calc
      m ≫ q = (yoneda.map qU ≫ a) ≫ q := rfl
      _ = yoneda.map qU ≫ (a ≫ q) := Category.assoc _ _ _
      _ = yoneda.map qU ≫ yoneda.map v := by rw [hv]
      _ = yoneda.map (qU ≫ v) := (yoneda.map_comp _ _).symm
      _ = yoneda.map c := rfl
  let zq : Q := ⟨zW, hzWQaff⟩
  have hqU_zq : qU zq = z0 := by
    change Q1.ι (Wint.ι (Qaff.ι zq)) = z0
    rfl
  have hQ_z0 : ∃ z : Q, (c ≫ p) z = closedPoint V0 := by
    refine ⟨zq, ?_⟩
    change p (v (qU zq)) = closedPoint V0
    rw [hqU_zq]
    change p (v (cV c')) = closedPoint V0
    have h1 := congrArg (fun f : C' ⟶ Spec (.of V0) => f c') hcVp
    change p (v (cV c')) = cP c' at h1
    rw [h1, hc']
  have hwQ1 : w ∈ Q1 := hwz0.mem_open Q1.isOpen hz0Q1
  let wQ1 : Q1.toScheme := ⟨w, hwQ1⟩
  have hQ1_ind : Topology.IsInducing (Q1.ι : Q1.toScheme ⟶ U0) :=
    (Scheme.Hom.isOpenEmbedding (f := Q1.ι)).isInducing
  have hwQ1_z1 : wQ1 ⤳ z1 := by
    apply hQ1_ind.specializes_iff.mp
    change w ⤳ z0
    exact hwz0
  have hwWint : wQ1 ∈ Wint := hwQ1_z1.mem_open Wint.isOpen hz1Wint
  let wWint : Wint.toScheme := ⟨wQ1, hwWint⟩
  have hWint_ind : Topology.IsInducing (Wint.ι : Wint.toScheme ⟶ Q1.toScheme) :=
    (Scheme.Hom.isOpenEmbedding (f := Wint.ι)).isInducing
  have hwWint_zW : wWint ⤳ zW := by
    apply hWint_ind.specializes_iff.mp
    change wQ1 ⤳ z1
    exact hwQ1_z1
  have hwQaff : wWint ∈ Qaff := hwWint_zW.mem_open Qaff.isOpen hzWQaff
  let qw : Q := ⟨wWint, hwQaff⟩
  have hqw : qU qw = w := rfl
  -- Step 5: the agreement locus is all of `QK`.
  let QK : Scheme.{u} := pullback c q1
  let fstQK : QK ⟶ Q := pullback.fst c q1
  let sndQK : QK ⟶ PK := pullback.snd c q1
  let σ1 : yoneda.obj QK ⟶ I := yoneda.map fstQK ≫ m
  let σ2 : yoneda.obj QK ⟶ I := yoneda.map sndQK ≫ s
  let zP : QK ⟶ P := fstQK ≫ c
  have hzP_alt : zP = sndQK ≫ q1 := pullback.condition
  have hσ1_q : σ1 ≫ q = yoneda.map zP := by
    dsimp [σ1, zP]
    rw [Category.assoc, hQ_c_q, ← yoneda.map_comp]
  have hσ2_q : σ2 ≫ q = yoneda.map zP := by
    calc
      σ2 ≫ q = yoneda.map sndQK ≫ (s ≫ q) := by
        dsimp [σ2]
        rw [Category.assoc]
      _ = yoneda.map sndQK ≫ yoneda.map q1 := by rw [hs]
      _ = yoneda.map (sndQK ≫ q1) := (yoneda.map_comp _ _).symm
      _ = yoneda.map zP := by rw [hzP_alt]
  obtain ⟨E, e, heCI, hE_univ⟩ :=
    Stack.atlasCompositeDiagonalEqLocus q hsep σ1 σ2 zP hσ1_q hσ2_q
  haveI hCI_e : IsClosedImmersion e := heCI
  haveI hMono_e : Mono e := inferInstance
  -- The comparison pullback `E' = Q ×_{U0} O`.
  let E' : Scheme.{u} := pullback qU oU
  let fstE' : E' ⟶ Q := pullback.fst qU oU
  let sndE' : E' ⟶ O := pullback.snd qU oU
  have hE'_w : fstE' ≫ qU = sndE' ≫ oU := pullback.condition
  have hqU_etale : Etale qU := by
    dsimp [qU]
    infer_instance
  haveI hEt_qU : Etale qU := hqU_etale
  haveI hEt_sndE' : Etale sndE' := inferInstance
  haveI hEt_oK : Etale oK := hOE
  have hEt_sndE'_oK : Etale (sndE' ≫ oK) := inferInstance
  let toQK : E' ⟶ QK :=
    pullback.lift fstE' (sndE' ≫ oK) (by
      calc
        fstE' ≫ c = fstE' ≫ (qU ≫ v) := rfl
        _ = (fstE' ≫ qU) ≫ v := (Category.assoc _ _ _).symm
        _ = (sndE' ≫ oU) ≫ v := by rw [hE'_w]
        _ = sndE' ≫ (oU ≫ v) := Category.assoc _ _ _
        _ = sndE' ≫ (oK ≫ q1) := by rw [hoUv]
        _ = (sndE' ≫ oK) ≫ q1 := (Category.assoc _ _ _).symm)
  have htoQK_fst : toQK ≫ fstQK = fstE' := pullback.lift_fst _ _ _
  have htoQK_snd : toQK ≫ sndQK = sndE' ≫ oK := pullback.lift_snd _ _ _
  haveI hEt_sndQK : Etale sndQK := by
    dsimp [sndQK]
    infer_instance
  haveI hEt_toQK_snd : Etale (toQK ≫ sndQK) := htoQK_snd ▸ hEt_sndE'_oK
  have htoQK_etale : Etale toQK :=
    Stacks.AlgebraicGeometry.Etale.of_comp_right toQK sndQK
  -- The map `O` is determined by its two projections to `U0` and `PK`.
  have hO_ext : ∀ {T : Scheme.{u}} (r₁ r₂ : T ⟶ O),
      r₁ ≫ oU = r₂ ≫ oU → r₁ ≫ oK = r₂ ≫ oK → r₁ = r₂ := by
    intro T r₁ r₂ hU hK
    apply yoneda.map_injective
    apply hpbO.hom_ext
    · rw [← hoUmap, ← yoneda.map_comp, ← yoneda.map_comp, hU]
    · rw [← yoneda.map_comp, ← yoneda.map_comp, hK]
  -- Agreement on `QK` pulls back to `E'`, giving `toE' : E ⟶ E'`.
  have he_agree : yoneda.map e ≫ σ1 = yoneda.map e ≫ σ2 := by
    rw [hE_univ (yoneda.obj E) (yoneda.map e)]
    exact ⟨𝟙 (yoneda.obj E), by simp⟩
  have hconeO' : yoneda.map (e ≫ fstQK ≫ qU) ≫ a =
      yoneda.map (e ≫ sndQK) ≫ s := by
    have hL : yoneda.map (e ≫ fstQK ≫ qU) ≫ a =
        yoneda.map e ≫ σ1 := by
      simp only [σ1, m, yoneda.map_comp, Category.assoc]
    have hR : yoneda.map (e ≫ sndQK) ≫ s = yoneda.map e ≫ σ2 := by
      simp only [σ2, yoneda.map_comp, Category.assoc]
    rw [hL, hR, he_agree]
  let liftO : yoneda.obj E ⟶ yoneda.obj O :=
    hpbO.lift (yoneda.map (e ≫ fstQK ≫ qU)) (yoneda.map (e ≫ sndQK)) hconeO'
  let aO : E ⟶ O := yoneda.preimage liftO
  have haO_map : yoneda.map aO = liftO := yoneda.map_preimage _
  have haO_U : aO ≫ oU = e ≫ fstQK ≫ qU := by
    apply yoneda.map_injective
    calc
      yoneda.map (aO ≫ oU) = yoneda.map aO ≫ yoneda.map oU := by rw [yoneda.map_comp]
      _ = liftO ≫ yoneda.map oU := by rw [haO_map]
      _ = liftO ≫ fstO := by rw [hoUmap]
      _ = yoneda.map (e ≫ fstQK ≫ qU) :=
        hpbO.lift_fst (yoneda.map (e ≫ fstQK ≫ qU)) (yoneda.map (e ≫ sndQK)) hconeO'
  have haO_K : aO ≫ oK = e ≫ sndQK := by
    apply yoneda.map_injective
    calc
      yoneda.map (aO ≫ oK) = yoneda.map aO ≫ yoneda.map oK := by rw [yoneda.map_comp]
      _ = liftO ≫ yoneda.map oK := by rw [haO_map]
      _ = yoneda.map (e ≫ sndQK) :=
        hpbO.lift_snd (yoneda.map (e ≫ fstQK ≫ qU)) (yoneda.map (e ≫ sndQK)) hconeO'
  let toE' : E ⟶ E' :=
    pullback.lift (e ≫ fstQK) aO (by
      rw [haO_U]
      rw [Category.assoc])
  have htoE'_fst : toE' ≫ fstE' = e ≫ fstQK := pullback.lift_fst _ _ _
  have htoE'_snd : toE' ≫ sndE' = aO := pullback.lift_snd _ _ _
  have htoE'_toQK : toE' ≫ toQK = e := by
    apply pullback.hom_ext
    · calc
        (toE' ≫ toQK) ≫ fstQK = toE' ≫ (toQK ≫ fstQK) := Category.assoc _ _ _
        _ = toE' ≫ fstE' := by rw [htoQK_fst]
        _ = e ≫ fstQK := htoE'_fst
        _ = e ≫ fstQK := rfl
    · calc
        (toE' ≫ toQK) ≫ sndQK = toE' ≫ (toQK ≫ sndQK) := Category.assoc _ _ _
        _ = toE' ≫ (sndE' ≫ oK) := by rw [htoQK_snd]
        _ = (toE' ≫ sndE') ≫ oK := (Category.assoc _ _ _).symm
        _ = aO ≫ oK := by rw [htoE'_snd]
        _ = e ≫ sndQK := haO_K
  -- Agreement over `QK` gives `fromE' : E' ⟶ E`.
  have htoQK_agree : yoneda.map toQK ≫ σ1 = yoneda.map toQK ≫ σ2 := by
    have hL : yoneda.map toQK ≫ σ1 = yoneda.map (fstE' ≫ qU) ≫ a := by
      calc
        yoneda.map toQK ≫ σ1 =
            yoneda.map toQK ≫ (yoneda.map fstQK ≫ m) := rfl
        _ = (yoneda.map toQK ≫ yoneda.map fstQK) ≫ m :=
            (Category.assoc _ _ _).symm
        _ = yoneda.map (toQK ≫ fstQK) ≫ m := by rw [← yoneda.map_comp]
        _ = yoneda.map fstE' ≫ m := by rw [htoQK_fst]
        _ = yoneda.map fstE' ≫ (yoneda.map qU ≫ a) := rfl
        _ = (yoneda.map fstE' ≫ yoneda.map qU) ≫ a :=
            (Category.assoc _ _ _).symm
        _ = yoneda.map (fstE' ≫ qU) ≫ a := by rw [← yoneda.map_comp]
    have hR : yoneda.map toQK ≫ σ2 = yoneda.map (sndE' ≫ oU) ≫ a := by
      calc
        yoneda.map toQK ≫ σ2 =
            yoneda.map toQK ≫ (yoneda.map sndQK ≫ s) := rfl
        _ = (yoneda.map toQK ≫ yoneda.map sndQK) ≫ s :=
            (Category.assoc _ _ _).symm
        _ = yoneda.map (toQK ≫ sndQK) ≫ s := by rw [← yoneda.map_comp]
        _ = yoneda.map (sndE' ≫ oK) ≫ s := by rw [htoQK_snd]
        _ = (yoneda.map sndE' ≫ yoneda.map oK) ≫ s := by rw [yoneda.map_comp]
        _ = yoneda.map sndE' ≫ (yoneda.map oK ≫ s) := Category.assoc _ _ _
        _ = yoneda.map sndE' ≫ (yoneda.map oU ≫ a) := by
          have hw : yoneda.map oU ≫ a = yoneda.map oK ≫ s := by
            rw [hoUmap]
            exact hpbO.w
          rw [hw]
        _ = (yoneda.map sndE' ≫ yoneda.map oU) ≫ a :=
            (Category.assoc _ _ _).symm
        _ = yoneda.map (sndE' ≫ oU) ≫ a := by rw [← yoneda.map_comp]
    rw [hL, hR, hE'_w]
  obtain ⟨ℓE, hℓE⟩ := (hE_univ (yoneda.obj E') (yoneda.map toQK)).mp htoQK_agree
  let fromE' : E' ⟶ E := yoneda.preimage ℓE
  have hfromE'_map : yoneda.map fromE' = ℓE := yoneda.map_preimage _
  have hfromE'_e : fromE' ≫ e = toQK := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, hfromE'_map, hℓE]
  have htoE'_fromE' : toE' ≫ fromE' = 𝟙 E := by
    apply (cancel_mono e).1
    calc
      (toE' ≫ fromE') ≫ e = toE' ≫ (fromE' ≫ e) := Category.assoc _ _ _
      _ = toE' ≫ toQK := by rw [hfromE'_e]
      _ = e := htoE'_toQK
      _ = 𝟙 E ≫ e := (Category.id_comp _).symm
  have hfromE'_fst : fromE' ≫ (e ≫ fstQK) = fstE' := by
    calc
      fromE' ≫ (e ≫ fstQK) = (fromE' ≫ e) ≫ fstQK := (Category.assoc _ _ _).symm
      _ = toQK ≫ fstQK := by rw [hfromE'_e]
      _ = fstE' := htoQK_fst
  have hfromE'_snd_oK : fromE' ≫ (e ≫ sndQK) = sndE' ≫ oK := by
    calc
      fromE' ≫ (e ≫ sndQK) = (fromE' ≫ e) ≫ sndQK := (Category.assoc _ _ _).symm
      _ = toQK ≫ sndQK := by rw [hfromE'_e]
      _ = sndE' ≫ oK := htoQK_snd
  have hfromE'_toE' : fromE' ≫ toE' = 𝟙 E' := by
    apply pullback.hom_ext
    · calc
        (fromE' ≫ toE') ≫ fstE' = fromE' ≫ (toE' ≫ fstE') := Category.assoc _ _ _
        _ = fromE' ≫ (e ≫ fstQK) := by rw [htoE'_fst]
        _ = fstE' := hfromE'_fst
        _ = 𝟙 E' ≫ fstE' := (Category.id_comp _).symm
    · have h1 : fromE' ≫ (toE' ≫ sndE') = sndE' := by
        apply hO_ext
        · calc
            (fromE' ≫ (toE' ≫ sndE')) ≫ oU =
                fromE' ≫ ((toE' ≫ sndE') ≫ oU) := Category.assoc _ _ _
            _ = fromE' ≫ (aO ≫ oU) := by rw [htoE'_snd]
            _ = fromE' ≫ (e ≫ fstQK ≫ qU) := by rw [haO_U]
            _ = (fromE' ≫ (e ≫ fstQK)) ≫ qU := (Category.assoc _ _ _).symm
            _ = fstE' ≫ qU := by rw [hfromE'_fst]
            _ = sndE' ≫ oU := hE'_w
            _ = sndE' ≫ oU := rfl
        · calc
            (fromE' ≫ (toE' ≫ sndE')) ≫ oK =
                fromE' ≫ ((toE' ≫ sndE') ≫ oK) := Category.assoc _ _ _
            _ = fromE' ≫ (aO ≫ oK) := by rw [htoE'_snd]
            _ = fromE' ≫ (e ≫ sndQK) := by rw [haO_K]
            _ = sndE' ≫ oK := hfromE'_snd_oK
      calc
        (fromE' ≫ toE') ≫ sndE' = fromE' ≫ (toE' ≫ sndE') := Category.assoc _ _ _
        _ = sndE' := h1
        _ = 𝟙 E' ≫ sndE' := (Category.id_comp _).symm
  let isoE' : E ≅ E' := ⟨toE', fromE', htoE'_fromE', hfromE'_toE'⟩
  -- `E` is nonempty: lift a residue-field point of `O` along the open immersion `qU`.
  let ZO : Scheme.{u} := Spec (O.residueField o)
  let κO : ZO ⟶ O := O.fromSpecResidueField o
  have hκO_o : κO = O.fromSpecResidueField o := rfl
  have hrange : Set.range (κO ≫ oU) ⊆ Set.range qU := by
    rintro y ⟨z, rfl⟩
    refine ⟨qw, ?_⟩
    change qU qw = oU (κO z)
    rw [show κO z = o from Scheme.fromSpecResidueField_apply o z]
    exact hqw
  let liftQ : ZO ⟶ Q := IsOpenImmersion.lift qU (κO ≫ oU) hrange
  have hliftQ : liftQ ≫ qU = κO ≫ oU := IsOpenImmersion.lift_fac qU (κO ≫ oU) hrange
  let ptE' : ZO ⟶ E' := pullback.lift liftQ κO (by rw [hliftQ])
  haveI hNonemptyZO : Nonempty ZO := by infer_instance
  haveI hNonemptyE' : Nonempty E' :=
    ⟨ptE' (Classical.choice hNonemptyZO)⟩
  haveI hNonemptyE : Nonempty E :=
    ⟨isoE'.inv (Classical.choice hNonemptyE')⟩
  -- `e` is an open map: an isomorphism composed with the étale map `toQK`.
  have he_open : IsOpenMap (e : E → QK) := by
    rw [← htoE'_toQK]
    have hcomp : ((⇑toQK) ∘ (⇑toE')) = ⇑(toE' ≫ toQK) := rfl
    rw [← hcomp]
    exact (Stacks.AlgebraicGeometry.isOpenMap_of_etale toQK htoQK_etale).comp
      (Scheme.homeoOfIso isoE').isOpenMap
  -- Step 5 continued: `QK` is integral and `e` is surjective, hence an isomorphism.
  -- First identify `QK` with the generic fibre pullback `Q ×_{Spec V0} Spec K`.
  let P1 : Scheme.{u} := pullback (c ≫ p) j
  let rQ : P1 ⟶ Q := pullback.fst (c ≫ p) j
  let rK : P1 ⟶ Spec (.of K) := pullback.snd (c ≫ p) j
  have hrP1 : rQ ≫ (c ≫ p) = rK ≫ j := pullback.condition
  let φQK_P1 : QK ⟶ P1 :=
    pullback.lift fstQK (sndQK ≫ q2) (by
      calc
        fstQK ≫ (c ≫ p) = (fstQK ≫ c) ≫ p := (Category.assoc _ _ _).symm
        _ = (sndQK ≫ q1) ≫ p := by rw [pullback.condition (f := c) (g := q1)]
        _ = sndQK ≫ (q1 ≫ p) := Category.assoc _ _ _
        _ = sndQK ≫ (q2 ≫ j) := by rw [pullback.condition (f := p) (g := j)]
        _ = (sndQK ≫ q2) ≫ j := (Category.assoc _ _ _).symm)
  have hφQK_fst : φQK_P1 ≫ rQ = fstQK := pullback.lift_fst _ _ _
  have hφQK_snd : φQK_P1 ≫ rK = sndQK ≫ q2 := pullback.lift_snd _ _ _
  let toPK : P1 ⟶ PK :=
    pullback.lift (rQ ≫ c) rK (by
      calc
        (rQ ≫ c) ≫ p = rQ ≫ (c ≫ p) := Category.assoc _ _ _
        _ = rK ≫ j := hrP1)
  have htoPK_q1 : toPK ≫ q1 = rQ ≫ c := pullback.lift_fst _ _ _
  have htoPK_q2 : toPK ≫ q2 = rK := pullback.lift_snd _ _ _
  let φP1_QK : P1 ⟶ QK :=
    pullback.lift rQ toPK (by rw [htoPK_q1])
  have hφP1_fst : φP1_QK ≫ fstQK = rQ := pullback.lift_fst _ _ _
  have hφP1_snd : φP1_QK ≫ sndQK = toPK := pullback.lift_snd _ _ _
  have hφ12 : φQK_P1 ≫ φP1_QK = 𝟙 QK := by
    apply pullback.hom_ext
    · calc
        (φQK_P1 ≫ φP1_QK) ≫ fstQK = φQK_P1 ≫ (φP1_QK ≫ fstQK) :=
            Category.assoc _ _ _
        _ = φQK_P1 ≫ rQ := by rw [hφP1_fst]
        _ = fstQK := hφQK_fst
        _ = 𝟙 QK ≫ fstQK := (Category.id_comp _).symm
    · calc
        (φQK_P1 ≫ φP1_QK) ≫ sndQK = φQK_P1 ≫ (φP1_QK ≫ sndQK) :=
            Category.assoc _ _ _
        _ = φQK_P1 ≫ toPK := by rw [hφP1_snd]
        _ = sndQK := by
          apply pullback.hom_ext
          · calc
              (φQK_P1 ≫ toPK) ≫ q1 = φQK_P1 ≫ (toPK ≫ q1) :=
                  Category.assoc _ _ _
              _ = φQK_P1 ≫ (rQ ≫ c) := by rw [htoPK_q1]
              _ = (φQK_P1 ≫ rQ) ≫ c := (Category.assoc _ _ _).symm
              _ = fstQK ≫ c := by rw [hφQK_fst]
              _ = sndQK ≫ q1 := pullback.condition (f := c) (g := q1)
          · calc
              (φQK_P1 ≫ toPK) ≫ q2 = φQK_P1 ≫ (toPK ≫ q2) :=
                  Category.assoc _ _ _
              _ = φQK_P1 ≫ rK := by rw [htoPK_q2]
              _ = sndQK ≫ q2 := hφQK_snd
              _ = sndQK ≫ q2 := rfl
        _ = 𝟙 QK ≫ sndQK := (Category.id_comp _).symm
  have hφ21 : φP1_QK ≫ φQK_P1 = 𝟙 P1 := by
    apply pullback.hom_ext
    · calc
        (φP1_QK ≫ φQK_P1) ≫ rQ = φP1_QK ≫ (φQK_P1 ≫ rQ) :=
            Category.assoc _ _ _
        _ = φP1_QK ≫ fstQK := by rw [hφQK_fst]
        _ = rQ := hφP1_fst
        _ = 𝟙 P1 ≫ rQ := (Category.id_comp _).symm
    · calc
        (φP1_QK ≫ φQK_P1) ≫ rK = φP1_QK ≫ (φQK_P1 ≫ rK) :=
            Category.assoc _ _ _
        _ = φP1_QK ≫ (sndQK ≫ q2) := by rw [hφQK_snd]
        _ = (φP1_QK ≫ sndQK) ≫ q2 := (Category.assoc _ _ _).symm
        _ = toPK ≫ q2 := by rw [hφP1_snd]
        _ = rK := htoPK_q2
        _ = 𝟙 P1 ≫ rK := (Category.id_comp _).symm
  let isoQKP1 : QK ≅ P1 := ⟨φQK_P1, φP1_QK, hφ12, hφ21⟩
  -- Ring-level computation: `P1 = Spec (K ⊗_{V0} Γ(Q, ⊤))`.
  let R0 : CommRingCat.{u} := CommRingCat.of V0
  let Kc : CommRingCat.{u} := CommRingCat.of K
  let BQ : CommRingCat.{u} := Γ(Q, ⊤)
  haveI hQ_aff : IsAffine Q := by
    dsimp [Q]
    exact hQaff_aff
  haveI hQ_intI : IsIntegral Q := hQ_int
  let fQp : Q ⟶ Spec R0 := c ≫ p
  have hSpecQ_int : IsIntegral (Spec BQ) :=
    AlgebraicGeometry.IsIntegral.of_isIso Q.isoSpec.hom
  haveI hBQ_dom : IsDomain BQ :=
    (AlgebraicGeometry.affine_isIntegral_iff BQ).mp hSpecQ_int
  let algR0BQ : R0 →+* BQ :=
    fQp.appTop.hom.comp (Scheme.ΓSpecIso R0).inv.hom
  letI : Algebra R0 BQ := algR0BQ.toAlgebra
  let φVK : R0 ⟶ Kc := CommRingCat.ofHom (algebraMap V0 K)
  letI : Algebra R0 Kc := inferInstance
  have hcomp_alg : (CommRingCat.ofHom algR0BQ : R0 ⟶ BQ) =
      (Scheme.ΓSpecIso R0).inv ≫ fQp.appTop := by
    ext x
    rfl
  have hB : fQp ≫ (Iso.refl (Spec R0)).hom =
      Q.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R0 BQ)) := by
    rw [Iso.refl_hom, Category.comp_id]
    rw [show (algebraMap R0 BQ) = algR0BQ from RingHom.algebraMap_toAlgebra algR0BQ]
    rw [hcomp_alg, Spec.map_comp]
    calc
      fQp = fQp ≫ 𝟙 (Spec R0) := (Category.comp_id _).symm
      _ = fQp ≫ (Spec R0).isoSpec.hom ≫ (Spec R0).isoSpec.inv := by
            rw [Iso.hom_inv_id, Category.comp_id]
      _ = (fQp ≫ (Spec R0).isoSpec.hom) ≫ (Spec R0).isoSpec.inv :=
            (Category.assoc _ _ _).symm
      _ = (Q.isoSpec.hom ≫ Spec.map fQp.appTop) ≫ (Spec R0).isoSpec.inv := by
            rw [Scheme.isoSpec_hom_naturality (f := fQp)]
      _ = Q.isoSpec.hom ≫ Spec.map fQp.appTop ≫
            (Spec R0).isoSpec.inv := Category.assoc _ _ _
      _ = Q.isoSpec.hom ≫ Spec.map fQp.appTop ≫
            Spec.map (Scheme.ΓSpecIso R0).inv := by
            rw [Scheme.isoSpec_Spec_inv]
  have hφVK_alg : (CommRingCat.ofHom (algebraMap R0 Kc) : R0 ⟶ Kc) = φVK := by
    rfl
  have hA : j ≫ (Iso.refl (Spec R0)).hom =
      (Iso.refl (Spec Kc)).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R0 Kc)) := by
    calc
      j ≫ (Iso.refl (Spec R0)).hom = j := Category.comp_id _
      _ = Spec.map φVK := rfl
      _ = Spec.map (CommRingCat.ofHom (algebraMap R0 Kc)) := by rw [hφVK_alg]
      _ = (Iso.refl (Spec Kc)).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R0 Kc)) := by
            rw [Iso.refl_hom, Category.id_comp]
  have hflat_c : Flat c :=
    (AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp hQ_etale).1
  haveI : Flat c := hflat_c
  haveI : Flat fQp := inferInstance
  have hV_aff : IsAffineOpen (fQp ⁻¹ᵁ (⊤ : (Spec R0).Opens)) := by
    rw [Scheme.Hom.preimage_top]
    exact isAffineOpen_top Q
  have hflat_appLE :=
    AlgebraicGeometry.Flat.flat_appLE fQp (isAffineOpen_top (Spec R0)) hV_aff le_rfl
  have hflat_appTop : fQp.appTop.hom.Flat := by
    have h := hflat_appLE
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  have hinv_bij : Function.Bijective (Scheme.ΓSpecIso R0).inv.hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R0).inv
  have hflat_alg : algR0BQ.Flat := by
    change (fQp.appTop.hom.comp (Scheme.ΓSpecIso R0).inv.hom).Flat
    exact (RingHom.Flat.comp_iff_of_bijective_right hinv_bij).2 hflat_appTop
  have hFlatR0BQ : Module.Flat R0 BQ := hflat_alg
  have hsubBQ : Algebra.algebraMapSubmonoid BQ (nonZeroDivisors R0) ≤
      nonZeroDivisors BQ := by
    rintro _ ⟨r, hr, rfl⟩
    have hreg : IsSMulRegular BQ r :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors hr
    rw [mem_nonZeroDivisors_iff_right]
    intro q hq
    exact hreg (by
      change r • q = r • (0 : BQ)
      rw [Algebra.smul_def, Algebra.smul_def, mul_zero, mul_comm]
      exact hq)
  obtain ⟨iTensor, _, _⟩ :=
    Scheme.Hom.exists_pullback_isoSpec_tensorProduct (q := fQp) (s := j)
      (R := R0) (A := Kc) (B := BQ)
      (e0 := Iso.refl (Spec R0)) (eB := Q.isoSpec) (eA := Iso.refl (Spec Kc)) hB hA
  letI : Algebra BQ (Kc ⊗[R0] BQ) := Algebra.TensorProduct.rightAlgebra
  haveI hLocTensor : IsLocalization
      (Algebra.algebraMapSubmonoid BQ (nonZeroDivisors R0)) (Kc ⊗[R0] BQ) :=
    IsLocalization.tensorRight (R := R0) (S := BQ) (A := Kc) (M := nonZeroDivisors R0)
  haveI hTdom : IsDomain (Kc ⊗[R0] BQ) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Kc ⊗[R0] BQ) hsubBQ
  have hSpecTensor_int : IsIntegral (Spec (.of (Kc ⊗[R0] BQ))) :=
    (AlgebraicGeometry.affine_isIntegral_iff (.of (Kc ⊗[R0] BQ))).mpr hTdom
  have hP1_int : IsIntegral P1 := by
    haveI : IsIntegral (Spec (.of (Kc ⊗[R0] BQ))) := hSpecTensor_int
    exact AlgebraicGeometry.IsIntegral.of_isIso iTensor.inv
  have hQK_int : IsIntegral QK := by
    haveI : IsIntegral P1 := hP1_int
    haveI hIsoQKP1inv : IsIso isoQKP1.inv := isoQKP1.isIso_inv
    exact AlgebraicGeometry.IsIntegral.of_isIso isoQKP1.inv
  -- `QK` is irreducible and reduced, `e` is an open map, and `E` is nonempty.
  haveI hQK_intI : IsIntegral QK := hQK_int
  have he_open : IsOpenMap (e : E → QK) := by
    have hcomp_map : (⇑toQK ∘ ⇑(Scheme.homeoOfIso isoE')) = (⇑e : E → QK) := by
      funext x
      change toQK ((Scheme.homeoOfIso isoE') x) = e x
      rw [Scheme.homeoOfIso_apply]
      rw [← htoE'_toQK]
      rfl
    rw [← hcomp_map]
    exact (Stacks.AlgebraicGeometry.isOpenMap_of_etale toQK htoQK_etale).comp
      (Scheme.homeoOfIso isoE').isOpenMap
  have hRangeOpen : IsOpen (Set.range (e : E → QK)) := he_open.isOpen_range
  have hRange_nonempty : (Set.range (e : E → QK)).Nonempty :=
    ⟨e (Classical.choice hNonemptyE), Set.mem_range_self _⟩
  have hDenseRange : Dense (Set.range (e : E → QK)) :=
    hRangeOpen.dense hRange_nonempty
  have hRangeClosed : IsClosed (Set.range (e : E → QK)) :=
    e.isClosedEmbedding.isClosed_range
  have hSurj_e : Surjective e := by
    refine ⟨?_⟩
    rw [← Set.range_eq_univ]
    exact hRangeClosed.closure_eq ▸ hDenseRange.closure_eq
  have hIso_e : IsIso e :=
    AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective e
  haveI hIso_eI : IsIso e := hIso_e
  -- Finally, `e` is an isomorphism, so the two sections agree on `QK`.
  have hσeq : σ1 = σ2 := by
    have hinv : ∃ ℓE : yoneda.obj QK ⟶ yoneda.obj E,
        ℓE ≫ yoneda.map e = 𝟙 (yoneda.obj QK) := by
      refine ⟨yoneda.map (CategoryTheory.inv e), ?_⟩
      have h := congrArg yoneda.map (IsIso.inv_hom_id e)
      simpa [yoneda.map_comp] using h
    have h := (hE_univ (yoneda.obj QK) (𝟙 (yoneda.obj QK))).mpr hinv
    simpa using h
  exact ⟨Q, c, m, hQ_etale, hQ_int, hQ_c_q, hQ_z0, hσeq⟩

end HodgeAtoms
