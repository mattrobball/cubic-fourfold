module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
import TauCeti.AlgebraicGeometry.Cohomology.ConnectedComponents.Basic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-! # The components of the blowup of a prestable curve at its nodes -/

public section
open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms.Stack

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]

/-- Every component of the blowup of a prestable curve at its nodes has dimension one. -/
theorem topologicalKrullDim_blowupComponent_eq_one (v : irreducibleComponents (X.singularLocus K).blowup) :
    topologicalKrullDim (X.blowupComponent v) = 1 := by
  apply le_antisymm (X.topologicalKrullDim_blowupComponent_le_one v)
  let I := X.singularLocus K
  let π := I.blowupToBase
  let U := (X ↘ Spec (.of K)).smoothLocus
  have hE : (I.comap π).IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
  have : IsSchemeTheoreticallyDominant (Scheme.Opens.ι (I.comap π).support.compl) :=
    hE.isSchemeTheoreticallyDominant_support_compl_ι
  have hdense : Dense ((I.comap π).support.compl : Set I.blowup) := by
    have hdr : DenseRange (Scheme.Opens.ι (I.comap π).support.compl) :=
      IsDominant.denseRange
    simpa only [DenseRange, Scheme.Opens.range_ι] using hdr
  obtain ⟨b, hbV, hbE⟩ := hdense.inter_open_nonempty _ (X.blowupComponent v).isOpen
    ((X.coe_blowupComponent v).symm ▸ v.property.1.nonempty)
  have hbU : π b ∈ U := by
    have hnot : b ∉ (I.comap π).support := hbE
    rw [Scheme.IdealSheafData.support_comap] at hnot
    have hnot' : π b ∉ I.support := hnot
    simpa only [I, U, X.mem_support_singularLocus_iff_notMem_smoothLocus, not_not] using hnot'
  let W : (X.blowupComponent v).toScheme.Opens := (X.blowupComponent v).ι ⁻¹ᵁ (π ⁻¹ᵁ U)
  have hWne : Nonempty W.toScheme := ⟨⟨⟨b, hbV⟩, hbU⟩⟩
  have hWsub : Set.range (W.ι ≫ (X.blowupComponent v).ι) ⊆ Set.range (π ⁻¹ᵁ U).ι := by
    rintro _ ⟨⟨⟨x, hxV⟩, hxU⟩, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hxU
  let liftW : W.toScheme ⟶ (π ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift (π ⁻¹ᵁ U).ι (W.ι ≫ (X.blowupComponent v).ι) hWsub
  have : IsOpenImmersion (liftW ≫ (π ⁻¹ᵁ U).ι) := by
    rw [IsOpenImmersion.lift_fac]; infer_instance
  have : IsOpenImmersion liftW := IsOpenImmersion.of_comp liftW (π ⁻¹ᵁ U).ι
  have : IsIso (π ∣_ U) := X.isIso_blowupToBase_singularLocus_restrict_smoothLocus
  have : SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of K))) := inferInstance
  have : SmoothOfRelativeDimension 0 (liftW ≫ (π ∣_ U)) := inferInstance
  have hWcomp : (liftW ≫ (π ∣_ U)) ≫ (U.ι ≫ (X ↘ Spec (.of K))) =
      W.ι ≫ ((X.blowupComponent v).toScheme ↘ Spec (.of K)) := by
    rw [Category.assoc, morphismRestrict_ι_assoc, ← Category.assoc liftW,
      IsOpenImmersion.lift_fac, Category.assoc, Scheme.blowupComponent_over]
  have hWsm : SmoothOfRelativeDimension 1
      (W.ι ≫ ((X.blowupComponent v).toScheme ↘ Spec (.of K))) := by
    rw [← hWcomp]
    have : SmoothOfRelativeDimension (0 + 1)
        ((liftW ≫ (π ∣_ U)) ≫ (U.ι ≫ (X ↘ Spec (.of K)))) := inferInstance
    simpa only [zero_add] using this
  have hWdim : topologicalKrullDim W.toScheme = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (W.ι ≫ ((X.blowupComponent v).toScheme ↘ Spec (.of K))) (n := 1)
  rw [← hWdim]
  exact W.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- Over a perfect field, every component of the blowup of a prestable curve at its nodes is a smooth curve. -/
theorem smoothOfRelativeDimension_one_blowupComponent [PerfectField K]
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    SmoothOfRelativeDimension 1 ((X.blowupComponent v).toScheme ↘ Spec (.of K)) := by
  have : IsRegular (X.singularLocus K).blowup := X.isRegular_blowup_singularLocus_of_prestableFamily
  have : ∀ x : (X.blowupComponent v).toScheme,
      IsRegularLocalRing ((X.blowupComponent v).toScheme.presheaf.stalk x) := fun x =>
    (isRegularLocalRing_stalk_iff_of_isOpenImmersion (X.blowupComponent v).ι x).mp inferInstance
  have : Smooth ((X.blowupComponent v).toScheme ↘ Spec (.of K)) :=
    ((X.blowupComponent v).toScheme ↘ Spec (.of K)).smooth_of_isRegularLocalRing_stalk
  exact smoothOfRelativeDimension_of_topologicalKrullDim_eq _ (topologicalKrullDim_blowupComponent_eq_one X v)

/-- The components of the blowup at the nodes of a prestable curve without first cohomology of the structure
sheaf have no first cohomology of the structure sheaf. -/
theorem subsingleton_cohomology_blowupComponent
    (hsubXK : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    (w : irreducibleComponents (X.singularLocus K).blowup) :
    Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (X.blowupComponent w).toScheme).obj 1) := by
  have hnodalK : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsReduced X := hnodalK.isReduced
  let IK := X.singularLocus K
  let πK := IK.blowupToBase
  have : IsFinite πK := X.isFinite_blowupToBase_singularLocus hnodalK
  have : Surjective πK := X.surjective_blowupToBase_singularLocus hnodalK
  have : IsRegular IK.blowup := X.isRegular_blowup_singularLocus_of_prestableFamily
  have : IsSchemeTheoreticallyDominant πK := IsSchemeTheoreticallyDominant.of_isDominant πK
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have hdimK : topologicalKrullDim X ≤ 1 :=
    ((familyOfCurves_iff_of_field (X ↘ Spec (.of K))).mp inferInstance).2
  have hintK : interior (IK.support : Set X) = ∅ := by
    have hE : (IK.comap πK).IsEffectiveCartier := IK.isEffectiveCartier_comap_blowupToBase
    have : IsSchemeTheoreticallyDominant (Scheme.Opens.ι (IK.comap πK).support.compl) :=
      hE.isSchemeTheoreticallyDominant_support_compl_ι
    have hdense : Dense ((IK.comap πK).support.compl : Set IK.blowup) := by
      have hdr : DenseRange (Scheme.Opens.ι (IK.comap πK).support.compl) :=
        IsDominant.denseRange
      simpa only [DenseRange, Scheme.Opens.range_ι] using hdr
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨b, hb⟩ := πK.surjective x
    have hopen : IsOpen (πK ⁻¹' interior (IK.support : Set X)) :=
      isOpen_interior.preimage πK.continuous
    obtain ⟨b', hb'1, hb'2⟩ := hdense.inter_open_nonempty _ hopen ⟨b, by simpa [hb] using hx⟩
    have hmem : πK b' ∈ IK.support := interior_subset hb'1
    have hnot : b' ∉ (IK.comap πK).support := hb'2
    rw [Scheme.IdealSheafData.support_comap] at hnot
    exact hnot hmem
  have : IsModification πK :=
    IK.isModification_blowupToBase (fun U => by
      have := IsLocallyNoetherian.component_noetherian U
      exact IsNoetherian.noetherian _) hintK
  have hsurjK := πK.cohomologyMap_unitToPushforwardObjUnit_one_surjective hdimK
  have hsubPush : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pushforward πK).obj (SheafOfModules.unit IK.blowup.ringCatSheaf)) 1) :=
    hsurjK.subsingleton
  let _ : IK.blowup.Over (Spec (.of K)) := ⟨πK ≫ (X ↘ Spec (.of K))⟩
  have : πK.IsOver (Spec (.of K)) := ⟨rfl⟩
  have hsubBlowup : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit IK.blowup.ringCatSheaf) 1) :=
    (πK.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K
      (SheafOfModules.unit IK.blowup.ringCatSheaf) 1).toEquiv.subsingleton_congr.mp hsubPush
  -- Decompose `IK.blowup` into its clopen irreducible components.
  have hfinK : (irreducibleComponents IK.blowup).Finite := by
    have : CompactSpace IK.blowup :=
      (quasiCompact_iff_compactSpace (πK ≫ X ↘ Spec (.of K))).mp inferInstance
    have : IsNoetherian IK.blowup := {}
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let : Fintype (irreducibleComponents IK.blowup) := hfinK.fintype
  have hcoverK : ⨆ w : irreducibleComponents IK.blowup, X.blowupComponent w = ⊤ := by
    apply top_unique
    intro b _
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨TauCeti.irreducibleComponentOf b, ?_⟩
    change b ∈ (X.blowupComponent (TauCeti.irreducibleComponentOf b) : Set IK.blowup)
    rw [Scheme.coe_blowupComponent]
    exact TauCeti.mem_irreducibleComponentOf b
  have hdisjK : Pairwise (Function.onFun Disjoint (X.blowupComponent (K := K))) := by
    intro w₁ w₂ hne
    rw [Function.onFun, disjoint_iff]
    apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      Scheme.coe_blowupComponent, Scheme.coe_blowupComponent]
    refine Set.eq_empty_iff_forall_notMem.mpr fun b hb => ?_
    exact hne ((irreducibleComponentOf_eq_iff.mpr hb.1).symm.trans
      (irreducibleComponentOf_eq_iff.mpr hb.2))
  have hsubAll := (Scheme.Modules.cohomologyClopenCoverLinearEquiv (X.blowupComponent (K := K)) K
    hcoverK hdisjK (SheafOfModules.unit IK.blowup.ringCatSheaf) 1).toEquiv.subsingleton_congr.mp
      hsubBlowup
  have hsub_w : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.restrictFunctor (X.blowupComponent w).ι).obj
        (SheafOfModules.unit IK.blowup.ringCatSheaf)) 1) := by
    have := hsubAll
    refine ⟨fun a b => ?_⟩
    have := Subsingleton.elim (fun u : irreducibleComponents IK.blowup =>
      if h : u = w then h ▸ a else 0) (fun u : irreducibleComponents IK.blowup =>
      if h : u = w then h ▸ b else 0)
    simpa using congrFun this w
  let e₁ := (Scheme.Modules.cohomologyFunctor (X.blowupComponent w).toScheme 1).mapIso
    (InvertibleSheaf.trivialObjIsoUnit (X.blowupComponent w).toScheme ≪≫
      (Scheme.Modules.restrictUnitIso (X.blowupComponent w).ι).symm)
  exact e₁.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hsub_w

end HodgeAtoms.Stack
