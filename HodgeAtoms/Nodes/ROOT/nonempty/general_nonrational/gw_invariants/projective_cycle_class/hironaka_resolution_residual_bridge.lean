module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.complex_spec_identity_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.integral_connected
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36
public import Hironaka.Scheme.BlowUp.Transform.Reduced
public import Hironaka.Scheme.BlowUp.InvertibleSheaf
public import Hironaka.Scheme.BlowUp.Glue.GlobalCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.chart_domain
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_morphism_comp
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
public import Mathlib.AlgebraicGeometry.Birational.Birational

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/- The old resolution conclusions are recorded together because the cycle-class consumer uses
them as one package for a chosen resolution. -/

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.structure_projective"]
theorem hironakaResolutionStructureProjective
    (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsProjective X.hom]
    (S : X.left.BlowUpSequence)
    (hS : AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution S) :
    AlgebraicGeometry.IsProjective (S.composite ≫ X.hom) := by
  have hProjective : AlgebraicGeometry.IsProjective (Over.mk X.hom).hom := by
    simpa using (inferInstance : AlgebraicGeometry.IsProjective X.hom)
  have hNoetherian : AlgebraicGeometry.IsNoetherian X.left :=
    @AlgebraicGeometry.isNoetherian_of_isProjective (Over.mk X.hom) hProjective
  letI : AlgebraicGeometry.IsNoetherian X.left := hNoetherian
  letI : AlgebraicGeometry.IsGrothendieckProjective S.composite :=
    AlgebraicGeometry.Scheme.BlowUpSequence.isProjective_composite S
  have hRelative : AlgebraicGeometry.IsProjective S.composite :=
    hironakaGrothendieckProjectiveToHC X S.composite
  exact projectiveMorphism_comp S.composite X.hom hRelative hProjective

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.resolution_dimension"]
theorem hironakaResolutionResidualDimension
    (k : ℕ) (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsIntegral X.left]
    (hXdim : topologicalKrullDim X.left = (k : WithBot ℕ∞))
    (S : X.left.BlowUpSequence)
    (hS : AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution S) :
    topologicalKrullDim S.last = (k : WithBot ℕ∞) := by
  have hBirational : AlgebraicGeometry.Scheme.Birational S.last X.left := by
    obtain ⟨U, hU, hIso⟩ := hS.exists_dense_isIso
    let U' : S.last.Opens := (TopologicalSpace.Opens.map S.composite.base).obj U
    have hU'ne : (U' : Set S.last).Nonempty := by
      obtain ⟨u, hu⟩ := hU.nonempty
      let e := @asIso _ _ _ _ (S.composite ∣_ U) hIso
      refine ⟨(e.inv ⟨u, hu⟩).1, ?_⟩
      exact (e.inv ⟨u, hu⟩).2
    let p : S.last.PartialIso X.left :=
      { source := U'
        dense_source := by
          have hIntegral : AlgebraicGeometry.IsIntegral S.last :=
            (hironakaResolutionLastIntegralConnected X S hS).1
          have hPre : PreirreducibleSpace S.last :=
            ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced S.last).mp
              hIntegral).1.toPreirreducibleSpace
          exact (preirreducibleSpace_iff_open_dense S.last).mp hPre U'.2 hU'ne
        target := U
        dense_target := hU
        iso := @asIso _ _ _ _ (S.composite ∣_ U) hIso }
    exact ⟨p⟩
  letI : AlgebraicGeometry.Smooth (S.composite ≫ X.hom) := hS.1.smooth
  exact
    (AlgebraicGeometry.Scheme.Birational.topologicalKrullDim_eq_of_locallyOfFiniteType
      hBirational (S.composite ≫ X.hom)
        (X.left ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ))).trans hXdim

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants"]
theorem hironakaResolutionBaseInvariants
    (k : ℕ) (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsProjective X.hom]
    (hXdim : topologicalKrullDim X.left = (k : WithBot ℕ∞))
    (S : X.left.BlowUpSequence)
    (hS : AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution S) :
    AlgebraicGeometry.IsIntegral S.last ∧
      ConnectedSpace ↥S.last ∧
      AlgebraicGeometry.IsProjective (S.composite ≫ X.hom) ∧
      topologicalKrullDim S.last = (k : WithBot ℕ∞) ∧
      AlgebraicGeometry.Scheme.BirationalOver S.composite (𝟙 X.left) := by
  obtain ⟨hIntegral, hConnected⟩ := hironakaResolutionLastIntegralConnected X S hS
  have hBirational :
      AlgebraicGeometry.Scheme.BirationalOver S.composite (𝟙 X.left) := by
    obtain ⟨U, hU, hIso⟩ := hS.exists_dense_isIso
    let U' : S.last.Opens := (TopologicalSpace.Opens.map S.composite.base).obj U
    have hU'ne : (U' : Set S.last).Nonempty := by
      obtain ⟨u, hu⟩ := hU.nonempty
      let e := @asIso _ _ _ _ (S.composite ∣_ U) hIso
      refine ⟨(e.inv ⟨u, hu⟩).1, ?_⟩
      exact (e.inv ⟨u, hu⟩).2
    have hPre : PreirreducibleSpace S.last :=
      ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced S.last).mp
        hIntegral).1.toPreirreducibleSpace
    have hU' : Dense (U' : Set S.last) :=
      (preirreducibleSpace_iff_open_dense S.last).mp hPre U'.2 hU'ne
    let p : S.last.PartialIso X.left :=
      { source := U'
        dense_source := hU'
        target := U
        dense_target := hU
        iso := @asIso _ _ _ _ (S.composite ∣_ U) hIso }
    have hcomm : p.iso.hom ≫ p.target.ι = p.source.ι ≫ S.composite := by
      simp [p, U']
    exact ⟨p, by
      change p.iso.hom ≫ p.target.ι ≫ 𝟙 X.left = p.source.ι ≫ S.composite
      simpa using hcomm⟩
  exact ⟨hIntegral, hConnected, hironakaResolutionStructureProjective X S hS,
    hironakaResolutionResidualDimension k X hXdim S hS, hBirational⟩

/- Hironaka's projectivity field has the Grothendieck-projective interface. -/

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.smooth_relative_dimension"]
theorem hironakaResolutionSmoothRelativeDimension
    (k : ℕ) (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsProjective X.hom]
    (hXdim : topologicalKrullDim X.left = (k : WithBot ℕ∞))
    (S : X.left.BlowUpSequence)
    (hS : AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution S) :
    AlgebraicGeometry.SmoothOfRelativeDimension k (S.composite ≫ X.hom) := by
  have hBase := hironakaResolutionBaseInvariants k X hXdim S hS
  let hYIntegral : AlgebraicGeometry.IsIntegral S.last := hBase.1
  let hCompositeSmooth : AlgebraicGeometry.Smooth (S.composite ≫ X.hom) := hS.1.smooth
  have hDim : TopologicalSpace.dim S.last = k := by
    change ((topologicalKrullDim S.last).unbotD 0).toNat = k
    rw [hBase.2.2.2.1]
    simp
  have hRelative :
      AlgebraicGeometry.SmoothOfRelativeDimension
        (TopologicalSpace.dim S.last) (S.composite ≫ X.hom) :=
    @AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral
      S.last (S.composite ≫ X.hom) hYIntegral hCompositeSmooth
  rw [← hDim]
  exact hRelative

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.partial_iso_over_struct_maps.dense_preimage_of_isomorphism.blow_up_sequence_empty_or_preirreducible.integral_blow_up_empty_or_integral.integral_blow_up_empty_or_irreducible"]
theorem hironakaIntegralSchemeBlowUpEmptyOrIrreducible
    (X : AlgebraicGeometry.Scheme)
    [AlgebraicGeometry.IsIntegral X]
    (D : X.IdealSheafData) :
    IsEmpty D.blowUp ∨ IrreducibleSpace D.blowUp := by
  open AlgebraicGeometry TopologicalSpace Scheme.IdealSheafData in
  have chart_base_dense (U : X.affineOpens) (a : D.ideal U)
      (ha : (a : Γ(X, U)) ≠ 0) (hUne : Nonempty (U.1 : Set X)) :
      DenseRange (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a ≫ D.blowUpπ) := by
    have hDomA : IsDomain Γ(X, U) := @IsIntegral.component_integral X ‹AlgebraicGeometry.IsIntegral X› U.1 hUne
    let B := AlgebraicGeometry.affineBlowUpAlgebra (D.ideal U) (a : Γ(X, U))
    have hchart := @HodgeAtoms.affine_blowup_chart_domain (Γ(X, U)) _ hDomA (D.ideal U) (a : Γ(X, U)) a.2
    have hDom : IsDomain B := (hchart.2 ha).1
    have hInj : Function.Injective (algebraMap Γ(X, U) B) := (hchart.2 ha).2
    have hSpecDense : DenseRange (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) B))) := by
      change DenseRange (PrimeSpectrum.comap (algebraMap Γ(X, U) B))
      rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap Γ(X, U) B)).mp hInj]
      simp
    have hUneSet : (U.1 : Set X).Nonempty := by
      rcases hUne with ⟨x⟩
      exact ⟨x, x.2⟩
    have hUDense : Dense (U.1 : Set X) :=
      (preirreducibleSpace_iff_open_dense X).mp inferInstance U.1.isOpen hUneSet
    have hIotaDense : DenseRange U.1.ι := by
      rw [denseRange_iff_closure_range, Scheme.Opens.range_ι]
      exact hUDense.closure_eq
    have hIsoDense : DenseRange ((affineOpens_isAffineOpen U).isoSpec.inv) :=
      ((affineOpens_isAffineOpen U).isoSpec.inv.homeomorph.surjective).denseRange
    have hToBaseDense : DenseRange
        ((affineOpens_isAffineOpen U).isoSpec.inv ≫ U.1.ι) := by
      change DenseRange (fun z => U.1.ι ((affineOpens_isAffineOpen U).isoSpec.inv z))
      exact DenseRange.comp hIotaDense hIsoDense U.1.ι.continuous
    rw [AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart_π D U a]
    change DenseRange (fun z => ((affineOpens_isAffineOpen U).isoSpec.inv ≫ U.1.ι)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) B)) z))
    exact DenseRange.comp hToBaseDense hSpecDense
      ((affineOpens_isAffineOpen U).isoSpec.inv ≫ U.1.ι).continuous
  by_cases hs : D.support = ⊤
  · have hzero : D = ⊥ := (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_top_iff).mp hs
    left
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU⟩ := Scheme.IdealSheafData.exists_affineOpens_mem (D.blowUpπ x)
    have hUune : Nonempty (U.1 : Set X) := ⟨D.blowUpπ x, hU⟩
    have hDomU : IsDomain Γ(X, U) := @IsIntegral.component_integral X ‹AlgebraicGeometry.IsIntegral X› U.1 hUune
    have hx : x ∈ ⋃ a : D.ideal U, Set.range (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a) := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.blowUp.iUnion_range_chart D U]
      exact hU
    obtain ⟨a, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, hz⟩ := hx
    have ha : (a : Γ(X, U)) = 0 := by
      have hIdeal : D.ideal U = (⊥ : Ideal Γ(X, U)) := by
        rw [hzero]
        rfl
      have haBot : (a : Γ(X, U)) ∈ (⊥ : Ideal Γ(X, U)) := by
        rw [← hIdeal]
        exact a.2
      exact Ideal.mem_bot.mp haBot
    have hchart := @HodgeAtoms.affine_blowup_chart_domain (Γ(X,U)) _ hDomU (D.ideal U) (a : Γ(X,U)) a.2
    have hempty := (hchart.1 ha).2.2
    exact hempty.false z
  · have hS : D.support ≠ ⊤ := hs
    let W : X.Opens := D.support.compl
    have hWset : (W : Set X).Nonempty := by
      apply Set.nonempty_compl.mpr
      simpa [W] using hS
    have hWne : Nonempty (W : Scheme) := by
      rcases hWset with ⟨x, hx⟩
      exact ⟨⟨x, hx⟩⟩
    let Bopen : D.blowUp.Opens := D.blowUpπ ⁻¹ᵁ W
    let f : (Bopen : Scheme) ⟶ (W : Scheme) := D.blowUpπ ∣_ W
    have hIso : IsIso f := by
      dsimp [f, Bopen, W]
      exact Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support D
    have hWIntegral : AlgebraicGeometry.IsIntegral (W : Scheme) :=
      @AlgebraicGeometry.isIntegral_of_isOpenImmersion (W : Scheme) X W.ι inferInstance ‹AlgebraicGeometry.IsIntegral X› hWne
    have hWirr : IrreducibleSpace (W : Scheme) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral (W : Scheme) hWIntegral
    have hBopenIrr : IrreducibleSpace (Bopen : Scheme) :=
      (@AlgebraicGeometry.Scheme.Hom.homeomorph (Bopen : Scheme) (W : Scheme) f hIso).irreducibleSpace_iff.mpr hWirr
    have hBopenSetIrr : IsIrreducible (Bopen : Set D.blowUp) :=
      isIrreducible_iff_irreducibleSpace.mpr hBopenIrr
    have hDense : Dense (Bopen : Set D.blowUp) := by
      rw [dense_iff_inter_open]
      intro V hV hVne
      obtain ⟨y, hy⟩ := hVne
      obtain ⟨U, hyU⟩ := Scheme.IdealSheafData.exists_affineOpens_mem (D.blowUpπ y)
      have hUune : Nonempty (U.1 : Set X) := ⟨D.blowUpπ y, hyU⟩
      have hDomU : IsDomain Γ(X,U) := @IsIntegral.component_integral X ‹AlgebraicGeometry.IsIntegral X› U.1 hUune
      have hyChart : y ∈ ⋃ a : D.ideal U, Set.range (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.blowUp.iUnion_range_chart D U]
        exact hyU
      obtain ⟨a, hya⟩ := Set.mem_iUnion.mp hyChart
      obtain ⟨z, hzy⟩ := hya
      have ha : (a : Γ(X,U)) ≠ 0 := by
        intro h0
        let B := AlgebraicGeometry.affineBlowUpAlgebra (D.ideal U) (a : Γ(X,U))
        have hchart := @HodgeAtoms.affine_blowup_chart_domain (Γ(X,U)) _ hDomU (D.ideal U) (a : Γ(X,U)) a.2
        have hempty := (hchart.1 h0).2.2
        exact hempty.false z
      let C := AlgebraicGeometry.affineBlowUpAlgebra (D.ideal U) (a : Γ(X,U))
      have hA : IsDomain Γ(X,U) := @IsIntegral.component_integral X ‹AlgebraicGeometry.IsIntegral X› U.1 hUune
      have hchart := @HodgeAtoms.affine_blowup_chart_domain (Γ(X,U)) _ hDomU (D.ideal U) (a : Γ(X,U)) a.2
      have hDom : IsDomain C := (hchart.2 ha).1
      have hInj : Function.Injective (algebraMap Γ(X,U) C) := (hchart.2 ha).2
      have hDenseChart := chart_base_dense U a ha ⟨D.blowUpπ y, hyU⟩
      have hSpecIntegral : AlgebraicGeometry.IsIntegral (Spec (.of C)) :=
        (AlgebraicGeometry.affine_isIntegral_iff (.of C)).mpr hDom
      have hSpecIrr : IrreducibleSpace (Spec (.of C)) :=
        @AlgebraicGeometry.irreducibleSpace_of_isIntegral (Spec (.of C)) hSpecIntegral
      have hSpecQ : QuasiSober (Spec (.of C)) := inferInstance
      let g : Spec (.of C) := genericPoint (Spec (.of C))
      let F : (Spec (.of C)) → X := AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a ≫ D.blowUpπ
      have hFcont : Continuous F := (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a ≫ D.blowUpπ).continuous
      have hDenseF : DenseRange F := by simpa [F] using hDenseChart
      have hGimage0 : IsGenericPoint (F g) (closure (F '' (Set.univ : Set (Spec (.of C))))) :=
        (genericPoint_spec (Spec (.of C))).image hFcont
      have hClosureRange : closure (Set.range F) = Set.univ :=
        denseRange_iff_closure_range.mp hDenseF
      have hGimageRange : IsGenericPoint (F g) (closure (Set.range F)) := by
        simpa only [Set.image_univ] using hGimage0
      have hGimage : IsGenericPoint (F g) (Set.univ : Set X) := by
        rw [hClosureRange] at hGimageRange
        exact hGimageRange
      have hEq : F g = genericPoint X := hGimage.eq (genericPoint_spec X)
      have hetaW : genericPoint X ∈ (W : Set X) :=
        ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hWset)
      have hzspec : g ⤳ z := @genericPoint_specializes (Spec (.of C)) inferInstance hSpecQ hSpecIrr z
      have hmapSpec : (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a) g ⤳ (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a) z :=
        hzspec.map (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a).continuous
      have hmapV : (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a) g ∈ V := by
        apply hmapSpec.mem_open hV
        simpa [hzy] using hy
      have hmapW : (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a) g ∈ (Bopen : Set D.blowUp) := by
        change F g ∈ (W : Set X)
        rw [hEq]
        exact hetaW
      exact ⟨(AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart D U a) g, hmapV, hmapW⟩
    right
    have hClosure : IsIrreducible (closure (Bopen : Set D.blowUp)) :=
      IsIrreducible.closure hBopenSetIrr
    have hUniv : closure (Bopen : Set D.blowUp) = Set.univ := hDense.closure_eq
    rw [hUniv] at hClosure
    exact @IrreducibleSpace.mk (D.blowUp) _ (PreirreducibleSpace.mk hClosure.2) ⟨hClosure.1.some⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.partial_iso_over_struct_maps.dense_preimage_of_isomorphism.blow_up_sequence_empty_or_preirreducible.integral_blow_up_empty_or_integral"]
theorem hironakaIntegralSchemeBlowUpEmptyOrIntegral
    (X : AlgebraicGeometry.Scheme)
    [AlgebraicGeometry.IsIntegral X]
    (D : X.IdealSheafData) :
    IsEmpty D.blowUp ∨ AlgebraicGeometry.IsIntegral D.blowUp := by
  rcases hironakaIntegralSchemeBlowUpEmptyOrIrreducible X D with hEmpty | hIrr
  · exact Or.inl hEmpty
  · exact Or.inr <|
      (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced D.blowUp).mpr
        ⟨hIrr, AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isReduced D⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.partial_iso_over_struct_maps.dense_preimage_of_isomorphism.blow_up_sequence_empty_or_preirreducible"]
theorem hironakaBlowUpSequenceLastEmptyOrPreirreducible
    (X : AlgebraicGeometry.Scheme)
    [AlgebraicGeometry.IsIntegral X]
    (S : X.BlowUpSequence) :
    IsEmpty S.last ∨ PreirreducibleSpace S.last := by
  suffices h : ∀ (X : AlgebraicGeometry.Scheme)
      (hX : AlgebraicGeometry.IsIntegral X) (S : X.BlowUpSequence),
      IsEmpty S.last ∨ PreirreducibleSpace S.last by
    exact h X inferInstance S
  intro X hX S
  induction S with
  | nil X =>
      change IsEmpty X ∨ PreirreducibleSpace X
      right
      exact ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced X).mp hX).1
        |>.toPreirreducibleSpace
  | @cons X D rest ih =>
      rcases hironakaIntegralSchemeBlowUpEmptyOrIntegral X D with hEmpty | hIntegral
      · left
        change IsEmpty rest.last
        exact ⟨fun x => hEmpty.false (rest.composite.base x)⟩
      · change IsEmpty rest.last ∨ PreirreducibleSpace rest.last
        exact ih hIntegral

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.partial_iso_over_struct_maps.dense_preimage_of_isomorphism"]
theorem hironakaResolutionDensePreimageOfIsomorphism
    (X : AlgebraicGeometry.Scheme)
    [AlgebraicGeometry.IsIntegral X]
    (S : X.BlowUpSequence) (U : X.Opens)
    (_hU : Dense (U : Set X))
    (_hIso : IsIso (S.composite ∣_ U)) :
    Dense (((TopologicalSpace.Opens.map S.composite.base).obj U : Set S.last)) := by
  let V : S.last.Opens := (TopologicalSpace.Opens.map S.composite.base).obj U
  have hVopen : IsOpen (V : Set S.last) := V.2
  have hVne : (V : Set S.last).Nonempty := by
    have hUne : (U : Set X).Nonempty := _hU.nonempty
    obtain ⟨u, hu⟩ := hUne
    let e := asIso (S.composite ∣_ U)
    refine ⟨(e.inv ⟨u, hu⟩).1, ?_⟩
    change S.composite.base (e.inv ⟨u, hu⟩).1 ∈ (U : Set X)
    exact (e.inv ⟨u, hu⟩).2
  rcases hironakaBlowUpSequenceLastEmptyOrPreirreducible X S with hempty | hpre
  · rcases hVne with ⟨x, _⟩
    exact False.elim (hempty.false x)
  · exact (preirreducibleSpace_iff_open_dense S.last).mp hpre hVopen hVne

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.partial_iso_over_struct_maps"]
theorem hironakaResolutionPartialIsoOverStructureMaps
    (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsProjective X.hom]
    (S : X.left.BlowUpSequence)
    (hS : AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution S) :
    ∃ p : S.last.PartialIso X.left,
      p.IsOver (S.composite ≫ X.hom) X.hom ∧
        p.iso.hom ≫ p.target.ι = p.source.ι ≫ S.composite := by
  obtain ⟨U, hU, hIso⟩ := hS.exists_dense_isIso
  let U' : S.last.Opens := (TopologicalSpace.Opens.map S.composite.base).obj U
  have hU' : Dense (U' : Set S.last) := by
    exact hironakaResolutionDensePreimageOfIsomorphism X.left S U hU hIso
  let p : S.last.PartialIso X.left :=
    { source := U'
      dense_source := hU'
      target := U
      dense_target := hU
      iso := asIso (S.composite ∣_ U) }
  have hcomm : p.iso.hom ≫ U.ι = U'.ι ≫ S.composite := by
    simp [p, U']
  refine ⟨p, ?_, ?_⟩
  · change p.iso.hom ≫ p.target.ι ≫ X.hom = p.source.ι ≫ S.composite ≫ X.hom
    simpa [p] using congrArg (fun g : U'.toScheme ⟶ X.left => g ≫ X.hom) hcomm
  · simpa [p] using hcomm


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge"]
theorem hironakaResolutionResidualBridge
    (k : ℕ) (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsProjective X.hom]
    (hXdim : topologicalKrullDim X.left = (k : WithBot ℕ∞))
    (S : X.left.BlowUpSequence)
    (hS : AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution S) :
    AlgebraicGeometry.IsIntegral S.last ∧
      ConnectedSpace ↥S.last ∧
      AlgebraicGeometry.IsProjective (S.composite ≫ X.hom) ∧
      topologicalKrullDim S.last = (k : WithBot ℕ∞) ∧
      AlgebraicGeometry.Scheme.BirationalOver S.composite (𝟙 X.left) ∧
      AlgebraicGeometry.IsProjective S.composite ∧
      AlgebraicGeometry.SmoothOfRelativeDimension k (S.composite ≫ X.hom) ∧
      (∃ p : S.last.PartialIso X.left,
        p.IsOver (S.composite ≫ X.hom) X.hom ∧
          p.iso.hom ≫ p.target.ι = p.source.ι ≫ S.composite) ∧
      (X = AlgebraicGeometry.AlgScheme.of
          (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) →
        k = 0 →
          AlgebraicGeometry.Scheme.BlowUpSequence.IsResolution (X := X)
            (AlgebraicGeometry.Scheme.BlowUpSequence.nil X.left)) := by
  rcases hironakaResolutionBaseInvariants k X hXdim S hS with
    ⟨hYIntegral, hYConnected, hStructureProjective, hYdim, hBirational⟩
  exact ⟨hYIntegral, hYConnected, hStructureProjective, hYdim, hBirational,
    hironakaResolutionHCProjectiveComposite k X hXdim S hS,
    hironakaResolutionSmoothRelativeDimension k X hXdim S hS,
    hironakaResolutionPartialIsoOverStructureMaps X S hS,
    fun hXspec hk0 => hironakaComplexSpecIdentityResolution k X hXspec hk0⟩

end HodgeAtoms
