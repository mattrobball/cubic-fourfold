module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
import TauCeti.Topology.VectorBundle.Thom.Prod
import TauCeti.Topology.VectorBundle.Smul

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- Two complex line bundles over the same base, given by vector bundle cores and carrying a
continuous perfect bilinear pairing, have opposite Euler classes with complex coefficients of
their chosen complex-orientation Thom classes. -/
@[blueprint "HodgeAtoms.eulerClass_neg_of_perfectPairing"]
theorem eulerClass_neg_of_perfectPairing
    {B ιL ιM : Type} [TopologicalSpace B]
    (ZL : VectorBundleCore ℂ B ℂ ιL) (ZM : VectorBundleCore ℂ B ℂ ιM)
    (pairB : ∀ (b : B), ZL.Fiber b →L[ℂ] ZM.Fiber b →L[ℂ] ℂ)
    (hpairB_cont : Continuous
      (fun q : {p : TotalSpace ℂ ZL.Fiber × TotalSpace ℂ ZM.Fiber // p.1.1 = p.2.1} =>
        pairB q.1.1.1 q.1.1.2 (cast (congrArg ZM.Fiber q.2.symm) q.1.2.2)))
    (hpairB_perf : ∀ (b : B) (v : ZL.Fiber b) (w : ZM.Fiber b),
      v ≠ 0 → w ≠ 0 → pairB b v w ≠ 0) :
    (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) ZM).Fiber
      (Module.finrank ℝ ℂ)).hom
      (Classical.choose (complexCoeffOrientationThomClass_exists_unique ZM).exists) =
    -(TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) ZL).Fiber
      (Module.finrank ℝ ℂ)).hom
      (Classical.choose (complexCoeffOrientationThomClass_exists_unique ZL).exists) := by
  classical
  let ZrL := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) ZL
  let ZrM := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) ZM
  let n : ℕ := Module.finrank ℝ ℂ
  let uL := Classical.choose (complexCoeffOrientationThomClass_exists_unique ZL).exists
  let uM := Classical.choose (complexCoeffOrientationThomClass_exists_unique ZM).exists
  have huL := Classical.choose_spec (complexCoeffOrientationThomClass_exists_unique ZL).exists
  have huM := Classical.choose_spec (complexCoeffOrientationThomClass_exists_unique ZM).exists
  let eL := (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ ZrL.Fiber n).hom uL
  let eM := (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ ZrM.Fiber n).hom uM
  -- The model generator of `H²(ℂ, ℂ ∖ {0}; ℂ)` used in the Thom class characterization.
  let G0 : (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
    (let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)) :=
        ContinuousLinearEquiv.ofFinrankEq
          (Complex.finrank_real_complex.trans
            (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)
      let bE : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
        (PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift
      let d : ℝ :=
        Matrix.det (LinearMap.toMatrix Complex.basisOneI bE L.toLinearEquiv.toLinearMap)
      let s : ℂ := if 0 < d then 1 else -1
      s • (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
        (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ 0)).symm (1 : ℂ))
  -- The punctured Whitney sum of the two underlying real line bundles.
  let Eprod : B → Type := ZrL.Fiber ×ᵇ ZrM.Fiber
  let X0 : Type := ↥(TauCeti.zeroSectionCompl (ℂ × ℂ) Eprod)
  let S : Set X0 := {p | p.1.snd.1 = 0}
  let T : Set X0 := {p | p.1.snd.2 = 0}
  have hSdef : S = {p : X0 | p.1.snd.1 = 0} := rfl
  have hTdef : T = {p : X0 | p.1.snd.2 = 0} := rfl
  have hfLcont : Continuous fun p : X0 =>
      (⟨p.1.proj, p.1.snd.1⟩ : TotalSpace ℂ ZrL.Fiber) := by
    have h : Continuous (fun p : X0 =>
        TauCeti.totalSpaceProdFst ℂ ZrL.Fiber ℂ ZrM.Fiber p.1) :=
      (TauCeti.totalSpaceProdFst ℂ ZrL.Fiber ℂ ZrM.Fiber).hom.continuous.comp
        continuous_subtypeVal
    exact h.congr fun p => TauCeti.totalSpaceProdFst_apply ℂ ZrL.Fiber ℂ ZrM.Fiber p.1
  have hfMcont : Continuous fun p : X0 =>
      (⟨p.1.proj, p.1.snd.2⟩ : TotalSpace ℂ ZrM.Fiber) := by
    have h : Continuous (fun p : X0 =>
        TauCeti.totalSpaceProdSnd ℂ ZrL.Fiber ℂ ZrM.Fiber p.1) :=
      (TauCeti.totalSpaceProdSnd ℂ ZrL.Fiber ℂ ZrM.Fiber).hom.continuous.comp
        continuous_subtypeVal
    exact h.congr fun p => TauCeti.totalSpaceProdSnd_apply ℂ ZrL.Fiber ℂ ZrM.Fiber p.1
  let fLcont : C(X0, TotalSpace ℂ ZrL.Fiber) :=
    ⟨fun p => ⟨p.1.proj, p.1.snd.1⟩, hfLcont⟩
  let fMcont : C(X0, TotalSpace ℂ ZrM.Fiber) :=
    ⟨fun p => ⟨p.1.proj, p.1.snd.2⟩, hfMcont⟩
  have hpcont : Continuous fun p : X0 => pairB p.1.proj p.1.snd.1 p.1.snd.2 := by
    have hemb : Continuous fun p : X0 =>
        (⟨((⟨p.1.proj, p.1.snd.1⟩ : TotalSpace ℂ ZL.Fiber),
          (⟨p.1.proj, p.1.snd.2⟩ : TotalSpace ℂ ZM.Fiber)), rfl⟩ :
          {p : TotalSpace ℂ ZL.Fiber × TotalSpace ℂ ZM.Fiber // p.1.proj = p.2.proj}) :=
      Continuous.subtype_mk (Continuous.prodMk hfLcont hfMcont) _
    exact hpairB_cont.comp hemb
  let Pcont : C(X0, ℂ) := ⟨fun p => pairB p.1.proj p.1.snd.1 p.1.snd.2, hpcont⟩
  let pairPair : TopPair.ofSubset (X := TopCat.of X0) ((S ∪ T)ᶜ : Set (TopCat.of X0)) ⟶
      TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) :=
    TopPair.ofSubsetMap (TopCat.ofHom Pcont) (by
      intro p hp
      simp only [hSdef, hTdef, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hp
      exact Set.mem_compl_singleton_iff.mpr (hpairB_perf _ _ _ hp.1 hp.2))
  let a : (TopPair.ofSubset (X := TopCat.of X0) (Sᶜ : Set (TopCat.of X0))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
    TopPair.singularCohomologyMap
      (TauCeti.thomPairMapOfNeZero (S := S) fLcont (fun p hp => hp)) n uL
  let b : (TopPair.ofSubset (X := TopCat.of X0) (Tᶜ : Set (TopCat.of X0))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
    TopPair.singularCohomologyMap
      (TauCeti.thomPairMapOfNeZero (S := T) fMcont (fun p hp => hp)) n uM
  let c : (TopPair.ofSubset (X := TopCat.of X0) ((S ∪ T)ᶜ : Set (TopCat.of X0))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
    TopPair.singularCohomologyMap pairPair n G0
  have hfLapply : ∀ p : X0, (fLcont p).snd = p.1.snd.1 := fun _ => rfl
  have hfMapply : ∀ p : X0, (fMcont p).snd = p.1.snd.2 := fun _ => rfl
  have hSeq : S = (fLcont ⁻¹' TauCeti.zeroSectionCompl ℂ ZrL.Fiber)ᶜ := by
    ext p
    simp [hSdef, TauCeti.mem_zeroSectionCompl, hfLapply]
  have hTeq : T = (fMcont ⁻¹' TauCeti.zeroSectionCompl ℂ ZrM.Fiber)ᶜ := by
    ext p
    simp [hTdef, TauCeti.mem_zeroSectionCompl, hfMapply]
  have hSclosed : IsClosed S := by
    rw [hSeq]
    exact ((TauCeti.isOpen_zeroSectionCompl ℂ ZrL.Fiber).preimage
      fLcont.continuous).isClosed_compl
  have hTclosed : IsClosed T := by
    rw [hTeq]
    exact ((TauCeti.isOpen_zeroSectionCompl ℂ ZrM.Fiber).preimage
      fMcont.continuous).isClosed_compl
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro p hpS hpT
    have hp0 : p.1.snd ≠ 0 := TauCeti.mem_zeroSectionCompl.1 p.2
    have hpS' : p.1.snd.1 = 0 := hpS
    have hpT' : p.1.snd.2 = 0 := hpT
    exact hp0 (Prod.ext hpS' hpT')
  have ha : TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset (X := TopCat.of X0)
        ((Set.inter_comm Tᶜ Sᶜ).trans (Set.compl_union S T).symm).subset) n c =
      TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of X0) Tᶜ Sᶜ) n a := by
    -- The pullback of `L` to the punctured total space of `M`, and the identification of the
    -- inter-pair `(X0 ∖ T, (X0 ∖ T) ∖ S)` with its Thom pair.
    let Bm : Type := ↥(TauCeti.zeroSectionCompl ℂ ZrM.Fiber)
    let projM : C(Bm, B) := TauCeti.zeroSectionComplProj ℂ ZrM.Fiber
    have hfMcont' : Continuous (fun p : ↥Tᶜ =>
        (⟨p.1.1.proj, p.1.1.snd.2⟩ : TotalSpace ℂ ZrM.Fiber)) := by
      have h : Continuous (fun p : ↥Tᶜ =>
          TauCeti.totalSpaceProdSnd ℂ ZrL.Fiber ℂ ZrM.Fiber p.1.1) :=
        (TauCeti.totalSpaceProdSnd ℂ ZrL.Fiber ℂ ZrM.Fiber).hom.continuous.comp
          (continuous_subtypeVal.comp continuous_subtypeVal)
      exact h.congr fun p => TauCeti.totalSpaceProdSnd_apply ℂ ZrL.Fiber ℂ ZrM.Fiber p.1.1
    have hΦcont : Continuous (fun p : ↥Tᶜ =>
        (⟨(⟨(⟨p.1.1.proj, p.1.1.snd.2⟩ : TotalSpace ℂ ZrM.Fiber),
            TauCeti.mem_zeroSectionCompl.2 p.2⟩ : Bm), p.1.1.snd.1⟩ :
          TotalSpace ℂ (⇑projM *ᵖ ZrL.Fiber))) := by
      rw [(inducing_pullbackTotalSpaceEmbedding ℂ ZrL.Fiber ⇑projM).continuous_iff]
      apply Continuous.prodMk
      · exact Continuous.subtype_mk hfMcont' _
      · exact fLcont.continuous.comp continuous_subtypeVal
    let Φcont : C(↥Tᶜ, TotalSpace ℂ (⇑projM *ᵖ ZrL.Fiber)) :=
      ⟨fun p => ⟨(⟨(⟨p.1.1.proj, p.1.1.snd.2⟩ : TotalSpace ℂ ZrM.Fiber),
            TauCeti.mem_zeroSectionCompl.2 p.2⟩ : Bm), p.1.1.snd.1⟩,
        hΦcont⟩
    let Φ : TopPair.interPair (X := TopCat.of X0) Tᶜ Sᶜ ⟶ TauCeti.thomPair ℂ (⇑projM *ᵖ ZrL.Fiber) :=
      TopPair.ofSubsetMap (B := Subtype.val ⁻¹' Sᶜ) (TopCat.ofHom Φcont) (by
        intro x hx
        have hv : x.1.1.snd.1 ≠ 0 := hx
        exact TauCeti.mem_zeroSectionCompl.2 hv)
    have hpaircontEm : Continuous (fun x : TotalSpace ℂ (⇑projM *ᵖ ZrL.Fiber) =>
        pairB x.proj.1.proj x.snd x.proj.1.snd) := by
      have hemb : Continuous (fun x : TotalSpace ℂ (⇑projM *ᵖ ZrL.Fiber) =>
          (⟨((⟨x.proj.1.proj, x.snd⟩ : TotalSpace ℂ ZL.Fiber),
            (⟨x.proj.1.proj, x.proj.1.snd⟩ : TotalSpace ℂ ZM.Fiber)), rfl⟩ :
            {p : TotalSpace ℂ ZL.Fiber × TotalSpace ℂ ZM.Fiber // p.1.proj = p.2.proj})) :=
        Continuous.subtype_mk (Continuous.prodMk
          (Pullback.continuous_lift ℂ ZrL.Fiber ⇑projM)
          (continuous_subtypeVal.comp (FiberBundle.continuous_proj ℂ (⇑projM *ᵖ ZrL.Fiber)))) (fun _ => rfl)
      exact hpairB_cont.comp hemb
    let pairingContEm : C(TotalSpace ℂ (⇑projM *ᵖ ZrL.Fiber), ℂ) :=
      ⟨fun x => pairB x.proj.1.proj x.snd x.proj.1.snd, hpaircontEm⟩
    let pairingPairMapEm : TauCeti.thomPair ℂ (⇑projM *ᵖ ZrL.Fiber) ⟶
        TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) :=
      TopPair.ofSubsetMap (TopCat.ofHom pairingContEm) (by
        intro x hx
        exact Set.mem_compl_singleton_iff.mpr
          (hpairB_perf _ _ _ (TauCeti.mem_zeroSectionCompl.1 hx)
            (TauCeti.mem_zeroSectionCompl.1 x.proj.2)))
    have hpairfst : TopPair.Hom.fst pairPair = TopCat.ofHom Pcont :=
      TopPair.ofSubsetMap_fst _ _
    have hΦfst : TopPair.Hom.fst Φ = TopCat.ofHom Φcont :=
      TopPair.ofSubsetMap_fst _ _
    have hpairingfst : TopPair.Hom.fst pairingPairMapEm = TopCat.ofHom pairingContEm :=
      TopPair.ofSubsetMap_fst _ _
    -- The two classes on the Thom pair of `Em` agree on every fibre.
    have key : TopPair.singularCohomologyMap (TauCeti.pullbackThomPairMap ℂ ZrL.Fiber projM) n uL =
        TopPair.singularCohomologyMap pairingPairMapEm n G0 := by
      apply TauCeti.singularCohomology_thomPair_ext
      intro q
      have hw0 : q.1.snd ≠ 0 := TauCeti.mem_zeroSectionCompl.1 q.2
      let fcC : ZL.Fiber q.1.proj ≃L[ℂ] ℂ :=
        (ZL.localTriv (ZL.indexAt q.1.proj)).continuousLinearEquivAt ℂ q.1.proj
          (ZL.mem_baseSet_at _)
      let fcR : ZrL.Fiber q.1.proj ≃L[ℝ] ℂ :=
        (ZrL.localTriv (ZL.indexAt q.1.proj)).continuousLinearEquivAt ℝ q.1.proj
          (ZL.mem_baseSet_at _)
      haveI : IsNormableSpace ℂ (ZL.Fiber q.1.proj) := fcC.isNormableSpace
      haveI : IsNormableSpace ℂ (ZM.Fiber q.1.proj) :=
        ((ZM.localTriv (ZM.indexAt q.1.proj)).continuousLinearEquivAt ℂ q.1.proj
          (ZM.mem_baseSet_at _)).isNormableSpace
      let pairCLM : ZL.Fiber q.1.proj →L[ℂ] ℂ := (pairB q.1.proj).flip q.1.snd
      have hpairCLM_apply : ∀ v : ZL.Fiber q.1.proj,
          pairCLM v = pairB q.1.proj v q.1.snd := fun _ => rfl
      have hinj : Function.Injective pairCLM := by
        intro v1 v2 h
        by_contra hne
        have hsub : pairCLM (v1 - v2) = 0 := by rw [map_sub, h, sub_self]
        exact hpairB_perf _ _ _ (sub_ne_zero.mpr hne) hw0 hsub
      have hc0 : pairB q.1.proj (fcC.symm 1) q.1.snd ≠ 0 :=
        hpairB_perf _ _ _ (fcC.symm.map_ne_zero_iff.2 one_ne_zero) hw0
      have hsurj : Function.Surjective pairCLM := by
        intro y
        refine ⟨(y / pairB q.1.proj (fcC.symm 1) q.1.snd) • fcC.symm 1, ?_⟩
        rw [map_smul]
        simp [hpairCLM_apply, smul_eq_mul, div_mul_cancel₀ _ hc0]
      let eC : ZL.Fiber q.1.proj ≃L[ℂ] ℂ :=
        { toLinearEquiv := LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩
          continuous_toFun := pairCLM.continuous
          continuous_invFun := by
            have hinv : ∀ y : ℂ,
                (LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩).symm y =
                  (y / pairB q.1.proj (fcC.symm 1) q.1.snd) • fcC.symm 1 := by
              intro y
              apply hinj
              have h1 : pairCLM
                  ((LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩).symm y) = y := by
                change (LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩)
                  ((LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩).symm y) = y
                exact LinearEquiv.apply_symm_apply _ _
              rw [h1, map_smul]
              simp [hpairCLM_apply, smul_eq_mul, div_mul_cancel₀ _ hc0]
            exact (continuous_id.div_const _).smul continuous_const |>.congr
              (fun y => (hinv y).symm) }
      let eR : ZrL.Fiber q.1.proj ≃L[ℝ] ℂ :=
        { toLinearEquiv := eC.toLinearEquiv.restrictScalars ℝ
          continuous_toFun := eC.continuous_toFun
          continuous_invFun := eC.continuous_invFun }
      have hA1 : (fcR.symm.trans eR) 1 ≠ 0 :=
        (fcR.symm.trans eR).map_ne_zero_iff.2 one_ne_zero
      have hAapply : ∀ z : ℂ, (fcR.symm.trans eR) z = ((fcR.symm.trans eR) 1) * z := by
        intro z
        change (fcC.symm.trans eC) z = ((fcC.symm.trans eC) 1) * z
        rw [show z = z • (1 : ℂ) by simp, map_smul]
        simp [smul_eq_mul, mul_comm]
      have hdetpos : 0 < ((fcR.symm.trans eR : ℂ →L[ℝ] ℂ).det) := by
        have hLM : (((fcR.symm.trans eR : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) =
            Algebra.lmul ℝ ℂ ((fcR.symm.trans eR) 1) := by
          ext z
          exact hAapply z
        have h1 : ((fcR.symm.trans eR : ℂ →L[ℝ] ℂ).det) =
            Complex.normSq ((fcR.symm.trans eR) 1) := by
          show LinearMap.det (((fcR.symm.trans eR : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) = _
          rw [hLM, ← Algebra.norm_apply, Algebra.norm_complex_apply]
        rw [h1]
        exact Complex.normSq_pos.2 hA1
      have hsign := ContinuousLinearEquiv.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul
        (R := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) fcR eR (Module.finrank ℝ ℂ) G0
      have pairEqFibre : TauCeti.fiberThomPairMap ℂ (⇑projM *ᵖ ZrL.Fiber) q ≫ pairingPairMapEm =
          eR.complZeroPairIso.hom := by
        apply TopPair.hom_ext_of_fst
        simp only [TopPair.Hom.fst_comp, hpairingfst, TauCeti.fiberThomPairMap_fst]
        apply TopCat.ext
        intro v
        change pairingContEm (⟨q, v⟩ : TotalSpace ℂ (⇑projM *ᵖ ZrL.Fiber)) =
          (TopPair.Hom.fst eR.complZeroPairIso.hom) v
        exact (ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply eR v).symm
      have pairEqChartFc : fcR.complZeroPairIso.hom =
          TopPair.ofSubsetMap (TopCat.ofHom (fcR.toHomeomorph.toContinuousMap : C(ZrL.Fiber q.1.proj, ℂ)))
            (fun x hx => by
              rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
              exact (ContinuousLinearEquiv.map_eq_zero_iff fcR).not.mpr hx) := by
        apply TopPair.hom_ext_of_fst
        rw [ContinuousLinearEquiv.complZeroPairIso_hom]
        apply TopCat.ext
        intro v
        exact (TopPair.ofSubsetMap_fst_apply _ _ v).trans
          (TopPair.ofSubsetMap_fst_apply _ _ v).symm
      have hchart := huL.2 (ZL.indexAt q.1.proj) q.1.proj (ZL.mem_baseSet_at _)
      change TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ (⇑projM *ᵖ ZrL.Fiber) q) (Module.finrank ℝ ℂ)
          (TopPair.singularCohomologyMap (TauCeti.pullbackThomPairMap ℂ ZrL.Fiber projM)
            (Module.finrank ℝ ℂ) uL) =
        TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ (⇑projM *ᵖ ZrL.Fiber) q) (Module.finrank ℝ ℂ)
          (TopPair.singularCohomologyMap pairingPairMapEm (Module.finrank ℝ ℂ) G0)
      have hsign' : TopPair.singularCohomologyMap fcR.complZeroPairIso.hom
            (Module.finrank ℝ ℂ) G0 =
          TopPair.singularCohomologyMap eR.complZeroPairIso.hom (Module.finrank ℝ ℂ) G0 := by
        simpa only [sign_pos hdetpos, SignType.coe_one, one_smul] using hsign.symm
      exact (TopPair.singularCohomologyMap_comp_apply _ _ _ _).symm.trans
        ((congrArg (fun F => TopPair.singularCohomologyMap F (Module.finrank ℝ ℂ) uL)
            (TauCeti.fiberThomPairMap_comp_pullbackThomPairMap ℂ ZrL.Fiber projM q)).trans
          (hchart.trans
            ((congrArg (fun F => TopPair.singularCohomologyMap F (Module.finrank ℝ ℂ) G0)
                pairEqChartFc.symm).trans
              (hsign'.trans
                ((congrArg (fun F => TopPair.singularCohomologyMap F (Module.finrank ℝ ℂ) G0)
                    pairEqFibre.symm).trans
                  (TopPair.singularCohomologyMap_comp_apply _ _ _ _))))))
    -- Transport along `Φ`.
    have pairEqL : TopPair.interPairMapOfSubset (X := TopCat.of X0)
          ((Set.inter_comm Tᶜ Sᶜ).trans (Set.compl_union S T).symm).subset ≫
        pairPair = Φ ≫ pairingPairMapEm := by
      apply TopPair.hom_ext_of_fst
      simp only [TopPair.Hom.fst_comp, hpairfst, hΦfst, hpairingfst,
        TopPair.interPairMapOfSubset_fst]
      apply TopCat.ext
      intro x
      change Pcont x.1 = pairingContEm (Φcont x)
      exact Eq.refl _
    have pairEqR : TopPair.excisionMap (X := TopCat.of X0) Tᶜ Sᶜ ≫
          TauCeti.thomPairMapOfNeZero (S := S) fLcont (fun p hp => hp) =
        Φ ≫ TauCeti.pullbackThomPairMap ℂ ZrL.Fiber projM := by
      apply TopPair.hom_ext_of_fst
      have e1 : TopPair.Hom.fst (TopPair.excisionMap (X := TopCat.of X0) Tᶜ Sᶜ ≫
            TauCeti.thomPairMapOfNeZero (S := S) fLcont (fun p hp => hp)) =
          TopPair.Hom.fst (TopPair.excisionMap (X := TopCat.of X0) Tᶜ Sᶜ) ≫
            TopCat.ofHom fLcont :=
        (TopPair.Hom.fst_comp _ _).trans
          (congrArg₂ (· ≫ ·) (Eq.refl _)
            (TauCeti.thomPairMapOfNeZero_fst fLcont (fun p hp => hp)))
      have e2 : TopPair.Hom.fst (Φ ≫ TauCeti.pullbackThomPairMap ℂ ZrL.Fiber projM) =
          TopCat.ofHom Φcont ≫ TopPair.Hom.fst (TauCeti.pullbackThomPairMap ℂ ZrL.Fiber projM) :=
        (TopPair.Hom.fst_comp _ _).trans (congrArg₂ (· ≫ ·) hΦfst (Eq.refl _))
      rw [e1, e2]
      apply TopCat.ext
      intro x
      change fLcont x.1 = (TopPair.Hom.fst (TauCeti.pullbackThomPairMap ℂ ZrL.Fiber projM)) (Φcont x)
      rw [TauCeti.pullbackThomPairMap_fst_apply]
      exact Eq.refl _
    change TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset (X := TopCat.of X0)
          ((Set.inter_comm Tᶜ Sᶜ).trans (Set.compl_union S T).symm).subset) n
        (TopPair.singularCohomologyMap pairPair n G0) =
      TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of X0) Tᶜ Sᶜ) n
        (TopPair.singularCohomologyMap
          (TauCeti.thomPairMapOfNeZero (S := S) fLcont (fun p hp => hp)) n uL)
    rw [← TopPair.singularCohomologyMap_comp_apply]
    rw [← TopPair.singularCohomologyMap_comp_apply]
    rw [pairEqL, pairEqR]
    exact (TopPair.singularCohomologyMap_comp_apply Φ pairingPairMapEm n G0).trans
      ((congrArg (TopPair.singularCohomologyMap Φ n) key.symm).trans
        (TopPair.singularCohomologyMap_comp_apply Φ
          (TauCeti.pullbackThomPairMap ℂ ZrL.Fiber projM) n uL).symm)
  have hb : TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset (X := TopCat.of X0)
        (Set.compl_union S T).symm.subset) n c =
      TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of X0) Sᶜ Tᶜ) n b := by
    -- The pullback of `M` to the punctured total space of `L`, and the identification of the
    -- inter-pair `(X0 ∖ S, (X0 ∖ S) ∖ T)` with its Thom pair.
    let Bl : Type := ↥(TauCeti.zeroSectionCompl ℂ ZrL.Fiber)
    let projL : C(Bl, B) := TauCeti.zeroSectionComplProj ℂ ZrL.Fiber
    have hfLcont' : Continuous (fun p : ↥Sᶜ =>
        (⟨p.1.1.proj, p.1.1.snd.1⟩ : TotalSpace ℂ ZrL.Fiber)) := by
      have h : Continuous (fun p : ↥Sᶜ =>
          TauCeti.totalSpaceProdFst ℂ ZrL.Fiber ℂ ZrM.Fiber p.1.1) :=
        (TauCeti.totalSpaceProdFst ℂ ZrL.Fiber ℂ ZrM.Fiber).hom.continuous.comp
          (continuous_subtypeVal.comp continuous_subtypeVal)
      exact h.congr fun p => TauCeti.totalSpaceProdFst_apply ℂ ZrL.Fiber ℂ ZrM.Fiber p.1.1
    have hΦcont : Continuous (fun p : ↥Sᶜ =>
        (⟨(⟨(⟨p.1.1.proj, p.1.1.snd.1⟩ : TotalSpace ℂ ZrL.Fiber),
            TauCeti.mem_zeroSectionCompl.2 p.2⟩ : Bl), p.1.1.snd.2⟩ :
          TotalSpace ℂ (⇑projL *ᵖ ZrM.Fiber))) := by
      rw [(inducing_pullbackTotalSpaceEmbedding ℂ ZrM.Fiber ⇑projL).continuous_iff]
      apply Continuous.prodMk
      · exact Continuous.subtype_mk hfLcont' _
      · exact fMcont.continuous.comp continuous_subtypeVal
    let Φcont : C(↥Sᶜ, TotalSpace ℂ (⇑projL *ᵖ ZrM.Fiber)) :=
      ⟨fun p => ⟨(⟨(⟨p.1.1.proj, p.1.1.snd.1⟩ : TotalSpace ℂ ZrL.Fiber),
            TauCeti.mem_zeroSectionCompl.2 p.2⟩ : Bl), p.1.1.snd.2⟩,
        hΦcont⟩
    let Φ : TopPair.interPair (X := TopCat.of X0) Sᶜ Tᶜ ⟶ TauCeti.thomPair ℂ (⇑projL *ᵖ ZrM.Fiber) :=
      TopPair.ofSubsetMap (B := Subtype.val ⁻¹' Tᶜ) (TopCat.ofHom Φcont) (by
        intro x hx
        have hv : x.1.1.snd.2 ≠ 0 := hx
        exact TauCeti.mem_zeroSectionCompl.2 hv)
    have hpaircontEm : Continuous (fun x : TotalSpace ℂ (⇑projL *ᵖ ZrM.Fiber) =>
        pairB x.proj.1.proj x.proj.1.snd x.snd) := by
      have hemb : Continuous (fun x : TotalSpace ℂ (⇑projL *ᵖ ZrM.Fiber) =>
          (⟨((⟨x.proj.1.proj, x.proj.1.snd⟩ : TotalSpace ℂ ZL.Fiber),
            (⟨x.proj.1.proj, x.snd⟩ : TotalSpace ℂ ZM.Fiber)), rfl⟩ :
            {p : TotalSpace ℂ ZL.Fiber × TotalSpace ℂ ZM.Fiber // p.1.proj = p.2.proj})) :=
        Continuous.subtype_mk (Continuous.prodMk
          (continuous_subtypeVal.comp (FiberBundle.continuous_proj ℂ (⇑projL *ᵖ ZrM.Fiber)))
          (Pullback.continuous_lift ℂ ZrM.Fiber ⇑projL)) (fun _ => rfl)
      exact hpairB_cont.comp hemb
    let pairingContEm : C(TotalSpace ℂ (⇑projL *ᵖ ZrM.Fiber), ℂ) :=
      ⟨fun x => pairB x.proj.1.proj x.proj.1.snd x.snd, hpaircontEm⟩
    let pairingPairMapEm : TauCeti.thomPair ℂ (⇑projL *ᵖ ZrM.Fiber) ⟶
        TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) :=
      TopPair.ofSubsetMap (TopCat.ofHom pairingContEm) (by
        intro x hx
        exact Set.mem_compl_singleton_iff.mpr
          (hpairB_perf _ _ _ (TauCeti.mem_zeroSectionCompl.1 x.proj.2)
            (TauCeti.mem_zeroSectionCompl.1 hx)))
    have hpairfst : TopPair.Hom.fst pairPair = TopCat.ofHom Pcont :=
      TopPair.ofSubsetMap_fst _ _
    have hΦfst : TopPair.Hom.fst Φ = TopCat.ofHom Φcont :=
      TopPair.ofSubsetMap_fst _ _
    have hpairingfst : TopPair.Hom.fst pairingPairMapEm = TopCat.ofHom pairingContEm :=
      TopPair.ofSubsetMap_fst _ _
    -- The two classes on the Thom pair of the pullback agree on every fibre.
    have key : TopPair.singularCohomologyMap (TauCeti.pullbackThomPairMap ℂ ZrM.Fiber projL) n uM =
        TopPair.singularCohomologyMap pairingPairMapEm n G0 := by
      apply TauCeti.singularCohomology_thomPair_ext
      intro q
      have hv0 : q.1.snd ≠ 0 := TauCeti.mem_zeroSectionCompl.1 q.2
      let fcC : ZM.Fiber q.1.proj ≃L[ℂ] ℂ :=
        (ZM.localTriv (ZM.indexAt q.1.proj)).continuousLinearEquivAt ℂ q.1.proj
          (ZM.mem_baseSet_at _)
      let fcR : ZrM.Fiber q.1.proj ≃L[ℝ] ℂ :=
        (ZrM.localTriv (ZM.indexAt q.1.proj)).continuousLinearEquivAt ℝ q.1.proj
          (ZM.mem_baseSet_at _)
      haveI : IsNormableSpace ℂ (ZM.Fiber q.1.proj) := fcC.isNormableSpace
      let pairCLM : ZM.Fiber q.1.proj →L[ℂ] ℂ := pairB q.1.proj q.1.snd
      have hpairCLM_apply : ∀ w : ZM.Fiber q.1.proj,
          pairCLM w = pairB q.1.proj q.1.snd w := fun _ => rfl
      have hinj : Function.Injective pairCLM := by
        intro w1 w2 h
        by_contra hne
        have hsub : pairCLM (w1 - w2) = 0 := by rw [map_sub, h, sub_self]
        exact hpairB_perf _ _ _ hv0 (sub_ne_zero.mpr hne) hsub
      have hc0 : pairB q.1.proj q.1.snd (fcC.symm 1) ≠ 0 :=
        hpairB_perf _ _ _ hv0 (fcC.symm.map_ne_zero_iff.2 one_ne_zero)
      have hsurj : Function.Surjective pairCLM := by
        intro y
        refine ⟨(y / pairB q.1.proj q.1.snd (fcC.symm 1)) • fcC.symm 1, ?_⟩
        rw [map_smul]
        simp [hpairCLM_apply, smul_eq_mul, div_mul_cancel₀ _ hc0]
      let eC : ZM.Fiber q.1.proj ≃L[ℂ] ℂ :=
        { toLinearEquiv := LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩
          continuous_toFun := pairCLM.continuous
          continuous_invFun := by
            have hinv : ∀ y : ℂ,
                (LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩).symm y =
                  (y / pairB q.1.proj q.1.snd (fcC.symm 1)) • fcC.symm 1 := by
              intro y
              apply hinj
              have h1 : pairCLM
                  ((LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩).symm y) = y := by
                change (LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩)
                  ((LinearEquiv.ofBijective pairCLM.toLinearMap ⟨hinj, hsurj⟩).symm y) = y
                exact LinearEquiv.apply_symm_apply _ _
              rw [h1, map_smul]
              simp [hpairCLM_apply, smul_eq_mul, div_mul_cancel₀ _ hc0]
            exact (continuous_id.div_const _).smul continuous_const |>.congr
              (fun y => (hinv y).symm) }
      let eR : ZrM.Fiber q.1.proj ≃L[ℝ] ℂ :=
        { toLinearEquiv := eC.toLinearEquiv.restrictScalars ℝ
          continuous_toFun := eC.continuous_toFun
          continuous_invFun := eC.continuous_invFun }
      have hA1 : (fcR.symm.trans eR) 1 ≠ 0 :=
        (fcR.symm.trans eR).map_ne_zero_iff.2 one_ne_zero
      have hAapply : ∀ z : ℂ, (fcR.symm.trans eR) z = ((fcR.symm.trans eR) 1) * z := by
        intro z
        change (fcC.symm.trans eC) z = ((fcC.symm.trans eC) 1) * z
        rw [show z = z • (1 : ℂ) by simp, map_smul]
        simp [smul_eq_mul, mul_comm]
      have hdetpos : 0 < ((fcR.symm.trans eR : ℂ →L[ℝ] ℂ).det) := by
        have hLM : (((fcR.symm.trans eR : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) =
            Algebra.lmul ℝ ℂ ((fcR.symm.trans eR) 1) := by
          ext z
          exact hAapply z
        have h1 : ((fcR.symm.trans eR : ℂ →L[ℝ] ℂ).det) =
            Complex.normSq ((fcR.symm.trans eR) 1) := by
          show LinearMap.det (((fcR.symm.trans eR : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) = _
          rw [hLM, ← Algebra.norm_apply, Algebra.norm_complex_apply]
        rw [h1]
        exact Complex.normSq_pos.2 hA1
      have hsign := ContinuousLinearEquiv.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul
        (R := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) fcR eR (Module.finrank ℝ ℂ) G0
      have pairEqFibre : TauCeti.fiberThomPairMap ℂ (⇑projL *ᵖ ZrM.Fiber) q ≫ pairingPairMapEm =
          eR.complZeroPairIso.hom := by
        apply TopPair.hom_ext_of_fst
        simp only [TopPair.Hom.fst_comp, hpairingfst, TauCeti.fiberThomPairMap_fst]
        apply TopCat.ext
        intro v
        change pairingContEm (⟨q, v⟩ : TotalSpace ℂ (⇑projL *ᵖ ZrM.Fiber)) =
          (TopPair.Hom.fst eR.complZeroPairIso.hom) v
        exact (ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply eR v).symm
      have pairEqChartFc : fcR.complZeroPairIso.hom =
          TopPair.ofSubsetMap (TopCat.ofHom (fcR.toHomeomorph.toContinuousMap : C(ZrM.Fiber q.1.proj, ℂ)))
            (fun x hx => by
              rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
              exact (ContinuousLinearEquiv.map_eq_zero_iff fcR).not.mpr hx) := by
        apply TopPair.hom_ext_of_fst
        rw [ContinuousLinearEquiv.complZeroPairIso_hom]
        apply TopCat.ext
        intro v
        exact (TopPair.ofSubsetMap_fst_apply _ _ v).trans
          (TopPair.ofSubsetMap_fst_apply _ _ v).symm
      have hchart := huM.2 (ZM.indexAt q.1.proj) q.1.proj (ZM.mem_baseSet_at _)
      change TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ (⇑projL *ᵖ ZrM.Fiber) q) (Module.finrank ℝ ℂ)
          (TopPair.singularCohomologyMap (TauCeti.pullbackThomPairMap ℂ ZrM.Fiber projL)
            (Module.finrank ℝ ℂ) uM) =
        TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ (⇑projL *ᵖ ZrM.Fiber) q) (Module.finrank ℝ ℂ)
          (TopPair.singularCohomologyMap pairingPairMapEm (Module.finrank ℝ ℂ) G0)
      have hsign' : TopPair.singularCohomologyMap fcR.complZeroPairIso.hom
            (Module.finrank ℝ ℂ) G0 =
          TopPair.singularCohomologyMap eR.complZeroPairIso.hom (Module.finrank ℝ ℂ) G0 := by
        simpa only [sign_pos hdetpos, SignType.coe_one, one_smul] using hsign.symm
      exact (TopPair.singularCohomologyMap_comp_apply _ _ _ _).symm.trans
        ((congrArg (fun F => TopPair.singularCohomologyMap F (Module.finrank ℝ ℂ) uM)
            (TauCeti.fiberThomPairMap_comp_pullbackThomPairMap ℂ ZrM.Fiber projL q)).trans
          (hchart.trans
            ((congrArg (fun F => TopPair.singularCohomologyMap F (Module.finrank ℝ ℂ) G0)
                pairEqChartFc.symm).trans
              (hsign'.trans
                ((congrArg (fun F => TopPair.singularCohomologyMap F (Module.finrank ℝ ℂ) G0)
                    pairEqFibre.symm).trans
                  (TopPair.singularCohomologyMap_comp_apply _ _ _ _))))))
    -- Transport along `Φ`.
    have pairEqL : TopPair.interPairMapOfSubset (X := TopCat.of X0)
          (Set.compl_union S T).symm.subset ≫
        pairPair = Φ ≫ pairingPairMapEm := by
      apply TopPair.hom_ext_of_fst
      simp only [TopPair.Hom.fst_comp, hpairfst, hΦfst, hpairingfst,
        TopPair.interPairMapOfSubset_fst]
      apply TopCat.ext
      intro x
      change Pcont x.1 = pairingContEm (Φcont x)
      exact Eq.refl _
    have pairEqR : TopPair.excisionMap (X := TopCat.of X0) Sᶜ Tᶜ ≫
          TauCeti.thomPairMapOfNeZero (S := T) fMcont (fun p hp => hp) =
        Φ ≫ TauCeti.pullbackThomPairMap ℂ ZrM.Fiber projL := by
      apply TopPair.hom_ext_of_fst
      have e1 : TopPair.Hom.fst (TopPair.excisionMap (X := TopCat.of X0) Sᶜ Tᶜ ≫
            TauCeti.thomPairMapOfNeZero (S := T) fMcont (fun p hp => hp)) =
          TopPair.Hom.fst (TopPair.excisionMap (X := TopCat.of X0) Sᶜ Tᶜ) ≫
            TopCat.ofHom fMcont :=
        (TopPair.Hom.fst_comp _ _).trans
          (congrArg₂ (· ≫ ·) (Eq.refl _)
            (TauCeti.thomPairMapOfNeZero_fst fMcont (fun p hp => hp)))
      have e2 : TopPair.Hom.fst (Φ ≫ TauCeti.pullbackThomPairMap ℂ ZrM.Fiber projL) =
          TopCat.ofHom Φcont ≫ TopPair.Hom.fst (TauCeti.pullbackThomPairMap ℂ ZrM.Fiber projL) :=
        (TopPair.Hom.fst_comp _ _).trans (congrArg₂ (· ≫ ·) hΦfst (Eq.refl _))
      rw [e1, e2]
      apply TopCat.ext
      intro x
      change fMcont x.1 = (TopPair.Hom.fst (TauCeti.pullbackThomPairMap ℂ ZrM.Fiber projL)) (Φcont x)
      rw [TauCeti.pullbackThomPairMap_fst_apply]
      exact Eq.refl _
    change TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset (X := TopCat.of X0)
          (Set.compl_union S T).symm.subset) n
        (TopPair.singularCohomologyMap pairPair n G0) =
      TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of X0) Sᶜ Tᶜ) n
        (TopPair.singularCohomologyMap
          (TauCeti.thomPairMapOfNeZero (S := T) fMcont (fun p hp => hp)) n uM)
    rw [← TopPair.singularCohomologyMap_comp_apply]
    rw [← TopPair.singularCohomologyMap_comp_apply]
    rw [pairEqL, pairEqR]
    exact (TopPair.singularCohomologyMap_comp_apply Φ pairingPairMapEm n G0).trans
      ((congrArg (TopPair.singularCohomologyMap Φ n) key.symm).trans
        (TopPair.singularCohomologyMap_comp_apply Φ
          (TauCeti.pullbackThomPairMap ℂ ZrM.Fiber projL) n uM).symm)
  have hsum := TopCat.eq_singularCohomologyComplRestrict_add_of_disjoint
    hSclosed hTclosed hdisj a b c ha hb
  -- Generic step: for a map `fcont : X0 → E` over the base projection, forgetting supports in
  -- the pullback of a Thom class `u` is the pullback along `X0 → B` of the Euler class of `u`.
  have hπgen : ∀ {ι : Type} (Z : VectorBundleCore ℝ B ℂ ι)
      (u : (TauCeti.thomPair ℂ Z.Fiber).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
      (fcont : C(X0, TotalSpace ℂ Z.Fiber)) (S0 : Set X0)
      (hf0 : ∀ p ∉ S0, (fcont p).snd ≠ 0) (hfproj : ∀ p, (fcont p).proj = p.1.proj),
      (TopPair.ofSubset (X := TopCat.of X0) (S0ᶜ : Set (TopCat.of X0))).singularCohomologyπ
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
        (TopPair.singularCohomologyMap (TauCeti.thomPairMapOfNeZero fcont hf0) n u) =
      TopCat.singularCohomologyMap (TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod) n
        ((TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Z.Fiber n).hom u) := by
    intro ι Z u fcont S0 hf0 hfproj
    have step1 : (TopPair.ofSubset (X := TopCat.of X0)
          (S0ᶜ : Set (TopCat.of X0))).singularCohomologyπ
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
          (TopPair.singularCohomologyMap (TauCeti.thomPairMapOfNeZero fcont hf0) n u) =
        TopCat.singularCohomologyMap (TopCat.ofHom fcont) n
          ((TauCeti.thomPair ℂ Z.Fiber).singularCohomologyπ
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n u) := by
      have h := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TauCeti.thomPairMapOfNeZero fcont hf0) n) u
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at h
      rw [TauCeti.thomPairMapOfNeZero_fst] at h
      exact h.symm
    have he : (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Z.Fiber n).hom u =
        TopCat.singularCohomologyMap (TauCeti.zeroSectionHom ℂ Z.Fiber) n
          ((TauCeti.thomPair ℂ Z.Fiber).singularCohomologyπ
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n u) := by
      rw [TauCeti.eulerClass_def]
      simp
    have hhom : TopCat.Homotopy
        (TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod ≫ TauCeti.zeroSectionHom ℂ Z.Fiber)
        (TopCat.ofHom fcont) :=
      { toContinuousMap :=
          ⟨fun q : unitInterval × X0 => ⟨(fcont q.2).proj, (q.1 : ℝ) • (fcont q.2).snd⟩,
            Continuous.smul_totalSpace (𝕜 := ℝ) (F := ℂ) (E := Z.Fiber)
              (c := fun q : unitInterval × X0 => (q.1 : ℝ))
              (φ := fun q : unitInterval × X0 => fcont q.2)
              (continuous_subtypeVal.comp continuous_fst)
              (fcont.continuous.comp continuous_snd)⟩
        map_zero_left := fun p => by
          change (⟨(fcont p).proj, ((0 : unitInterval) : ℝ) • (fcont p).snd⟩ :
              TotalSpace ℂ Z.Fiber) =
            TauCeti.zeroSectionHom ℂ Z.Fiber
              (TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod p)
          have e1 : TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod p = p.1.proj :=
            TauCeti.zeroSectionComplProjHom_apply (ℂ × ℂ) Eprod p
          have e2 : TauCeti.zeroSectionHom ℂ Z.Fiber (p.1.proj) =
              (⟨p.1.proj, 0⟩ : TotalSpace ℂ Z.Fiber) :=
            TauCeti.zeroSectionHom_apply ℂ Z.Fiber p.1.proj
          rw [e1, e2]
          change (⟨(fcont p).proj, (0 : ℝ) • (fcont p).snd⟩ : TotalSpace ℂ Z.Fiber) =
            ⟨p.1.proj, 0⟩
          rw [zero_smul, hfproj p]
        map_one_left := fun p => by
          change (⟨(fcont p).proj, ((1 : unitInterval) : ℝ) • (fcont p).snd⟩ :
              TotalSpace ℂ Z.Fiber) = fcont p
          simp }
    rw [step1, he]
    have hcong := ConcreteCategory.congr_hom (TopCat.Homotopy.congr_singularCohomologyMap hhom
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).symm
      ((TauCeti.thomPair ℂ Z.Fiber).singularCohomologyπ
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n u)
    have hcomp := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod) (TauCeti.zeroSectionHom ℂ Z.Fiber) n)
      ((TauCeti.thomPair ℂ Z.Fiber).singularCohomologyπ
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n u)
    exact hcong.trans hcomp
  have hpic : (TopPair.ofSubset (X := TopCat.of X0)
        ((S ∪ T)ᶜ : Set (TopCat.of X0))).singularCohomologyπ
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n c = 0 := by
    have hπG0 : (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)).singularCohomologyπ
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n G0 = 0 := by
      have hz := TauCeti.isZero_singularCohomology_of_contractibleSpace
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (TopCat.of ℂ) (n := n) (by
          show Module.finrank ℝ ℂ ≠ 0
          simp [Complex.finrank_real_complex])
      have hsub : Subsingleton (↑((TopPair.ofSubset (X := TopCat.of ℂ)
          ({0}ᶜ : Set ℂ)).fst.singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) :=
        ModuleCat.isZero_iff_subsingleton.1 hz
      exact @Subsingleton.elim _ hsub _ _
    have h1 : (TopPair.ofSubset (X := TopCat.of X0)
          ((S ∪ T)ᶜ : Set (TopCat.of X0))).singularCohomologyπ
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n c =
        TopCat.singularCohomologyMap (TopCat.ofHom Pcont) n
          ((TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)).singularCohomologyπ
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n G0) :=
      TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap _ _ _ _
    rw [h1, hπG0]
    exact map_zero _
  have hπa : (TopPair.ofSubset (X := TopCat.of X0)
        (Sᶜ : Set (TopCat.of X0))).singularCohomologyπ
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n a =
      TopCat.singularCohomologyMap (TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod) n eL :=
    hπgen ZrL uL fLcont S (fun p hp => hp) (fun _ => rfl)
  have hπb : (TopPair.ofSubset (X := TopCat.of X0)
        (Tᶜ : Set (TopCat.of X0))).singularCohomologyπ
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n b =
      TopCat.singularCohomologyMap (TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod) n eM :=
    hπgen ZrM uM fMcont T (fun p hp => hp) (fun _ => rfl)
  have hinj := TauCeti.injective_singularCohomologyMap_zeroSectionComplProjHom
    (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (F := ℂ × ℂ) (E := Eprod) (n := n) (by
      show Module.finrank ℝ ℂ < Module.finrank ℝ (ℂ × ℂ)
      simp [Module.finrank_prod, Complex.finrank_real_complex])
  have hzero : TopCat.singularCohomologyMap (TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod) n
        (eL + eM) =
      TopCat.singularCohomologyMap (TauCeti.zeroSectionComplProjHom (ℂ × ℂ) Eprod) n 0 := by
    rw [map_add, ← hπa, ← hπb, map_zero]
    refine Eq.trans ?_ hpic
    rw [hsum, map_add,
      TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply,
      TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply]
    exact Eq.refl _
  have hsum0 : eL + eM = 0 := hinj hzero
  have hsum0' : eM + eL = 0 := by
    rw [add_comm]
    exact hsum0
  exact eq_neg_of_add_eq_zero_left hsum0'

end HodgeAtoms
