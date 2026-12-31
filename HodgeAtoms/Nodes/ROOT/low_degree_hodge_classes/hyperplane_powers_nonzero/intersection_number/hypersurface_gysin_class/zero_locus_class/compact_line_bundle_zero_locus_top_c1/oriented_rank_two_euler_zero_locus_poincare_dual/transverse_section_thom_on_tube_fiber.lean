module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.Topology.VectorBundle.Trivialization
import SymplecticGeometry.AlgebraicTopology.Cohomology.Local.Restrict
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Topology.VectorBundle.Thom.FiberCoordinate

public section

open Bundle
open scoped CategoryTheory Manifold ContDiff

namespace HodgeAtoms

local notation "ℤₗ" => ModuleCat.of ℤ (ULift ℤ)

/-- The local fiber calculation in the transverse section Thom-class argument. -/
@[blueprint "transverse_section_thom_on_tube_fiber"]
theorem transverseSectionThomOnTube_fiber
    {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, Fin n → ℝ)]
    (s : ContMDiffSection 𝓘(ℝ, Fin n → ℝ) F ∞ E)
    (o : TauCeti.VectorBundleOrientation F E (Fin (r + 1)))
    (hF : Module.finrank ℝ F = r + 1)
    (Z : Set M) (i : C(↥Z, M))
    (hzero : ∀ z : ↥Z, s (i z) = 0)
    (hne : ∀ x ∉ Z, s x ≠ 0) :
    let N := (⇑i) *ᵖ E
    let verticalDerivative := fun z : ↥Z =>
      TauCeti.sectionLinearization (F := F) 𝓘(ℝ, Fin n → ℝ) id (fun x : M => s x) (i z)
    ∀ (τ : TauCeti.thomPair F N ⟶ TopPair.ofSubset (Zᶜ : Set (TopCat.of M))),
      (∀ z : ↥Z, (TopPair.Hom.fst τ) (zeroSection F N z) = i z) →
      (∀ z : ↥Z, ∃ d : F →L[ℝ] (Fin n → ℝ),
        HasMFDerivAt (M := F) (M' := M) 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ)
          (fun v : F => (TopPair.Hom.fst τ (TotalSpace.mk' F z
            ((trivializationAt F N z).symmL ℝ z v)) : M)) 0 d ∧
        ∀ v : F, verticalDerivative z (d v) = (trivializationAt F N z).symmL ℝ z v) →
      ∀ (e : Trivialization F (π F N)) [e.IsLinear ℝ] (z : ↥Z)
        (hz : z ∈ e.baseSet),
        TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ)
            (TauCeti.fiberThomPairMap F N z) (r + 1)
          (TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ) τ (r + 1)
            (TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ)
              (TauCeti.thomPairMapOfNeZero
                ⟨fun x : M => TotalSpace.mk' F x (s x), s.contMDiff.continuous⟩ hne)
              (r + 1) (o.thomClass hF))) =
          TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ)
            ((e.continuousLinearEquivAt ℝ z hz).complZeroPairIso.hom) (r + 1)
            ((e.mapOrientation (Fin (r + 1)) hz ((o.pullback i) z)).localCohomologyClass hF) := by
  intro N verticalDerivative τ hτ0 hd e _ z hz
  have : StronglyLocallyContractibleSpace (Fin n → ℝ) :=
    𝓘(ℝ, Fin n → ℝ).stronglyLocallyContractibleSpace
  have : StronglyLocallyContractibleSpace M :=
    ChartedSpace.stronglyLocallyContractibleSpace (Fin n → ℝ) M
  set e' := trivializationAt F E (i z) with he'def
  have hz' : i z ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt F E (i z)
  set ℓ := e'.continuousLinearEquivAt ℝ (i z) hz' with hℓdef
  set tN := trivializationAt F N z with htNdef
  have hzN : z ∈ tN.baseSet := FiberBundle.mem_baseSet_trivializationAt F N z
  set m := (tN.continuousLinearEquivAt ℝ z hzN).symm with hmdef
  set L := m.trans ℓ with hLdef
  obtain ⟨d, hdderiv, hdlin⟩ := hd z
  have hm_apply : ∀ v : F, m v = (trivializationAt F N z).symmL ℝ z v := by
    intro v
    have h1 : m v = tN.symm z v :=
      congrFun (Bundle.Trivialization.continuousLinearEquivAt_symm_apply ℝ tN z hzN) v
    rw [h1]
    exact (Bundle.Trivialization.symmL_apply tN hzN v).symm
  set p : F → M := fun w => (TopPair.Hom.fst τ (TotalSpace.mk' F z (m w)) : M) with hpdef
  have hp0 : p 0 = i z := by
    have h0 : TotalSpace.mk' F z (m 0) = Bundle.zeroSection F N z := by
      simp [Bundle.zeroSection]
    show (TopPair.Hom.fst τ (TotalSpace.mk' F z (m 0)) : M) = i z
    rw [h0]
    exact hτ0 z
  have hpcont : Continuous p := by
    show Continuous (fun w : F => (TopPair.Hom.fst τ (TotalSpace.mk' F z (m w)) : M))
    exact ((CategoryTheory.ConcreteCategory.hom (TopPair.Hom.fst τ)).continuous).comp
      ((FiberBundle.continuous_totalSpaceMk F N z).comp m.continuous)
  set g : F → TotalSpace F E := fun w => TotalSpace.mk' F (p w) (s (p w)) with hgdef
  have hgS : ContinuousOn g Set.univ := (s.contMDiff.continuous.comp hpcont).continuousOn
  have hg0 : g 0 = Bundle.zeroSection F E (i z) := by
    show TotalSpace.mk' F (p 0) (s (p 0)) = Bundle.zeroSection F E (i z)
    rw [hp0]
    simp [Bundle.zeroSection, hzero z]
  have hgS0 : ∀ w ∈ (Set.univ : Set F), w ≠ 0 → (g w).snd ≠ 0 := by
    intro w _ hw hgzero
    have hmw : m w ≠ 0 := fun h => hw (m.map_eq_zero_iff.1 h)
    have hpmem : p w ∈ Zᶜ :=
      TopPair.mapsTo_range_map_of_hom τ
        ⟨⟨TotalSpace.mk' F z (m w), TauCeti.mem_zeroSectionCompl.2 hmw⟩, rfl⟩
    have hpZ : p w ∈ Z := by
      by_contra hpZ
      exact hne (p w) hpZ hgzero
    exact hpmem hpZ
  have hpderiv : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) p 0 d := by
    have hfun : (fun v : F => (TopPair.Hom.fst τ
        (TotalSpace.mk' F z ((trivializationAt F N z).symmL ℝ z v)) : M)) = p := by
      funext v
      show (TopPair.Hom.fst τ (TotalSpace.mk' F z ((trivializationAt F N z).symmL ℝ z v)) : M) =
        (TopPair.Hom.fst τ (TotalSpace.mk' F z (m v)) : M)
      rw [hm_apply v]
    rw [hfun] at hdderiv
    exact hdderiv
  set c : M → F := fun y => (e' (TotalSpace.mk' F y (s y))).2 with hcdef
  have hc : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) c (i z) := by
    have he := e'.contMDiffAt_iff (n := ∞) (IM := 𝓘(ℝ, Fin n → ℝ)) (IB := 𝓘(ℝ, Fin n → ℝ))
      (f := fun x : M => TotalSpace.mk' F x (s x)) (x₀ := i z) (e'.mem_source.2 hz')
    exact (he.1 (s.contMDiff (i z))).2.mdifferentiableAt (by norm_num)
  have hcD (D : TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z)) :
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) c (i z) D =
        ℓ (TauCeti.sectionLinearization (F := F) 𝓘(ℝ, Fin n → ℝ) id (fun x : M => s x)
          (i z) D) := by
    rw [Bundle.Trivialization.continuousLinearEquivAt_apply (R := ℝ)]
    exact (TauCeti.snd_trivialization_sectionLinearization_apply (e := e') continuousAt_id hz' hc
      (hzero z) D).symm
  have hA : HasFDerivAt (fun w => (e' (g w)).2) (L : F →L[ℝ] F) 0 := by
    have hcomp := (hp0.symm ▸ hc).hasMFDerivAt.comp 0 hpderiv
    rw [hasMFDerivAt_iff_hasFDerivAt] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    refine (TauCeti.apply_eq_of_tangentSpaceCast
      (fun y D => mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) c y D) hp0
      (tangentSpaceCast_apply _ _ _)).trans ((hcD _).trans ?_)
    have hcast : TauCeti.sectionLinearization (F := F) 𝓘(ℝ, Fin n → ℝ) id (fun x : M => s x)
        (i z) (tangentSpaceCast 𝓘(ℝ, Fin n → ℝ) (p 0) (i z) (d w)) = m w :=
      (hdlin w).trans (hm_apply w).symm
    exact congrArg ℓ hcast
  have h1 := TauCeti.singularCohomologyMap_ofSubsetMap_eq_complZeroPairIso_inv_of_hasFDerivAt
    e' hz' Filter.univ_mem hgS hg0 hgS0 hA L.antilipschitzWith (o.thomClass hF)
  have hthom : TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E (i z)) (r + 1)
        (o.thomClass hF) =
      TopPair.singularCohomologyMap ℓ.complZeroPairIso.hom (r + 1)
        ((e'.mapOrientation (Fin (r + 1)) hz' (o (i z))).localCohomologyClass hF) :=
    o.singularCohomologyMap_fiberThomPairMap_thomClass hF e' hz'
  have h1red : TopPair.singularCohomologyMap ℓ.complZeroPairIso.inv (r + 1)
        (TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E (i z)) (r + 1)
          (o.thomClass hF)) =
      (e'.mapOrientation (Fin (r + 1)) hz' (o (i z))).localCohomologyClass hF := by
    rw [hthom, ← TopPair.singularCohomologyMap_comp_apply, CategoryTheory.Iso.inv_hom_id]
    simp
  set ℓe := e.continuousLinearEquivAt ℝ z hz with hℓedef
  have hωe : e.mapOrientation (Fin (r + 1)) hz ((o.pullback i) z) =
      Orientation.map (Fin (r + 1)) ℓe.toLinearEquiv ((o.pullback i) z) := by
    rw [hℓedef, Bundle.Trivialization.mapOrientation_apply,
      Bundle.Trivialization.continuousLinearEquivAt_toLinearEquiv]
  have hω' : e'.mapOrientation (Fin (r + 1)) hz' (o (i z)) =
      Orientation.map (Fin (r + 1)) ℓ.toLinearEquiv ((o.pullback i) z) := by
    rw [hℓdef, Bundle.Trivialization.mapOrientation_apply,
      Bundle.Trivialization.continuousLinearEquivAt_toLinearEquiv,
      TauCeti.VectorBundleOrientation.pullback_apply]
  have hmapEq : TopPair.singularCohomologyMap ℓe.complZeroPairIso.hom (r + 1)
        ((e.mapOrientation (Fin (r + 1)) hz ((o.pullback i) z)).localCohomologyClass hF) =
      TopPair.singularCohomologyMap ℓ.complZeroPairIso.hom (r + 1)
        ((e'.mapOrientation (Fin (r + 1)) hz' (o (i z))).localCohomologyClass hF) := by
    rw [hωe, hω']
    exact Orientation.singularCohomologyMap_localCohomologyClass_map_eq
      ((o.pullback i) z) ℓe ℓ hF hF
  have hLHSmap : ((((TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set F))
          (Y := TopCat.of F) (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))
          (B := {⟨0, Set.mem_univ 0⟩}ᶜ) (B' := {0}ᶜ)
          (fun _ hw h ↦ hw (Subtype.ext (Set.mem_singleton_iff.1 h)))) ≫
        m.complZeroPairIso.hom) ≫ TauCeti.fiberThomPairMap F N z) ≫ τ) ≫
        TauCeti.thomPairMapOfNeZero ⟨fun x : M => TotalSpace.mk' F x (s x), s.contMDiff.continuous⟩
          hne =
      TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set F))
        (Y := TopCat.of (TotalSpace F E))
        (TopCat.ofHom ⟨Set.univ.domRestrict g, hgS.domRestrict⟩)
        (B := {⟨0, mem_of_mem_nhds Filter.univ_mem⟩}ᶜ)
        (B' := TauCeti.zeroSectionCompl F E)
        (fun w hw ↦ TauCeti.mem_zeroSectionCompl.2
          (hgS0 w w.property fun h ↦ hw (Subtype.ext h))) := by
    refine TopPair.hom_ext_of_fst _ (CategoryTheory.ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
    simp only [TopPair.Hom.fst_comp, CategoryTheory.ConcreteCategory.comp_apply]
    generalize_proofs
    rw [TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
      ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply, TauCeti.fiberThomPairMap_fst_apply]
    exact TauCeti.thomPairMapOfNeZero_fst_apply _ _ _
  have hAmap : TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set F)) (Y := TopCat.of F)
        (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ)) (B := {⟨0, Set.mem_univ 0⟩}ᶜ)
        (B' := {0}ᶜ) (fun _ hw h ↦ hw (Subtype.ext (Set.mem_singleton_iff.1 h))) ≫
        L.complZeroPairIso.hom =
      TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set F)) (Y := TopCat.of F)
        (TopCat.ofHom ⟨fun w : (Set.univ : Set F) ↦ (L : F →L[ℝ] F) w, by fun_prop⟩)
        (B := {⟨0, Set.mem_univ 0⟩}ᶜ) (B' := {0}ᶜ)
        (fun w hw h ↦ hw (Subtype.ext (L.map_eq_zero_iff.1 (Set.mem_singleton_iff.1 h)))) := by
    rw [ContinuousLinearEquiv.complZeroPairIso_hom]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  have hLiso : (m.trans ℓ).complZeroPairIso =
      m.complZeroPairIso ≪≫ ℓ.complZeroPairIso :=
    ContinuousLinearEquiv.complZeroPairIso_trans m ℓ
  have hLhom : (m.trans ℓ).complZeroPairIso.hom =
      m.complZeroPairIso.hom ≫ ℓ.complZeroPairIso.hom :=
    congrArg CategoryTheory.Iso.hom hLiso
  have hcompML : TopPair.singularCohomologyMap
        (m.complZeroPairIso.hom ≫ ℓ.complZeroPairIso.hom) (r + 1)
        ((e'.mapOrientation (Fin (r + 1)) hz' (o (i z))).localCohomologyClass hF) =
      TopPair.singularCohomologyMap m.complZeroPairIso.hom (r + 1)
        (TopPair.singularCohomologyMap ℓ.complZeroPairIso.hom (r + 1)
          ((e'.mapOrientation (Fin (r + 1)) hz' (o (i z))).localCohomologyClass hF)) :=
    TopPair.singularCohomologyMap_comp_apply _ _ _ _
  refine TopPair.injective_singularCohomologyMap_ofSubsetMap_subtypeVal_univ_comp ℤₗ ℤ ℤₗ
    (0 : F) m.complZeroPairIso (r + 1) ?_
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    ← TopPair.singularCohomologyMap_comp_apply, hLHSmap, h1, h1red, ← hAmap, hLdef,
    hLhom,
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    hcompML, ← hmapEq]

end HodgeAtoms
