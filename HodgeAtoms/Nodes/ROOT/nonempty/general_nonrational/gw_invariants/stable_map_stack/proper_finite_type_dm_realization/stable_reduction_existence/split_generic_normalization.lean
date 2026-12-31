module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Curves.Node.Splitting
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.FieldExtension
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

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- **Split normalization of a genus-zero curve after a finite extension.** Let `R` be a discrete
valuation ring whose fraction field `K` has characteristic zero, and `P` an `n`-pointed prestable
curve of genus zero over `Spec K`. After a finite separable extension `K'/K` with a chosen place
above `R`, the base change `Q` of `P` to `Spec K'` has finitely many morphisms
`ν i : ℙ¹_{K'} ⟶ Q` over `K'` that together form its normalization: each `ν i` is finite, together
they are surjective, over the smooth locus of `Q` they are jointly injective and each is an open
immersion; and every point of `ℙ¹_{K'}` over a non-smooth point of `Q` (a branch of a node) is a
`K'`-rational point.

Over an algebraic closure of `K`, the normalization sequence gives vanishing first
structure-sheaf cohomology on each normalized component. Each component is then a projective
line. The isomorphism with the disjoint union of projective lines and the finitely many points
above the nodes descend to a common finite subextension, which is separable in characteristic
zero. This also splits a smooth genus-zero curve with no markings. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.split_generic_normalization"]
theorem split_generic_normalization {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] {n : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n) (hP : GenusZero P.toBase) :
    ∃ E : TauCeti.FiniteDVRExtension R K,
      let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
      let Q := P.pullback k
      ∃ (m : ℕ) (ν : Fin m → (projectiveLine E.extensionField ⟶ Q.total)),
        (∀ i, ν i ≫ Q.toBase =
          projectiveLine E.extensionField ↘ Spec (.of E.extensionField)) ∧
        (∀ i, IsFinite (ν i)) ∧
        (∀ x : Q.total, ∃ i y, ν i y = x) ∧
        (∀ i i' y y', ν i y = ν i' y' → ν i y ∈ Q.toBase.smoothLocus → i = i' ∧ y = y') ∧
        (∀ i, IsOpenImmersion ((ν i) ∣_ Q.toBase.smoothLocus)) ∧
        ∀ i y, ν i y ∉ Q.toBase.smoothLocus →
          ∃ p : Spec (.of E.extensionField) ⟶ projectiveLine E.extensionField,
            p ≫ (projectiveLine E.extensionField ↘ Spec (.of E.extensionField)) = 𝟙 _ ∧
              y ∈ Set.range p := by
  classical
  -- Step 1: Split the nodes and branches of `P.total` over a finite Galois extension `L₀ / K`,
  -- then split the geometric irreducible components of the blowup over a finite separable `L₁ / L₀`.
  let X : Scheme.{u} := P.total
  let : X.Over (Spec (.of K)) := ⟨P.toBase⟩
  have : PrestableFamily (X ↘ Spec (.of K)) := P.prestableFamily
  have hnodalX : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  obtain ⟨L₀, _, _, _, _, nNodes, hsplit₀⟩ := X.exists_split_branchScheme hnodalX
  let X₀ : Scheme.{u} := pullback P.toBase (Spec.algebraMap K L₀)
  let : X₀.Over (Spec (.of L₀)) := ⟨pullback.snd P.toBase (Spec.algebraMap K L₀)⟩
  have : PrestableFamily (X₀ ↘ Spec (.of L₀)) :=
    inferInstanceAs (PrestableFamily (pullback.snd P.toBase (Spec.algebraMap K L₀)))
  have : IsFinite (X₀.singularLocus L₀).blowupToBase :=
    X₀.isFinite_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne
  let g₀ : (X₀.singularLocus L₀).blowup ⟶ Spec (.of L₀) :=
    (X₀.singularLocus L₀).blowupToBase ≫ (X₀ ↘ Spec (.of L₀))
  obtain ⟨L₁, _, _, _, _, hcomp₁⟩ := g₀.exists_forall_bijOn_preimage_irreducibleComponents
  let : Algebra K L₁ := ((algebraMap L₀ L₁).comp (algebraMap K L₀)).toAlgebra
  have : IsScalarTower K L₀ L₁ := .of_algebraMap_eq' rfl
  have : Module.Finite K L₁ := .trans L₀ L₁
  have : CharZero L₁ := charZero_of_injective_algebraMap (algebraMap K L₁).injective
  let X₁ : Scheme.{u} := pullback P.toBase (Spec.algebraMap K L₁)
  let : X₁.Over (Spec (.of L₁)) := ⟨pullback.snd P.toBase (Spec.algebraMap K L₁)⟩
  have : PrestableFamily (X₁ ↘ Spec (.of L₁)) :=
    inferInstanceAs (PrestableFamily (pullback.snd P.toBase (Spec.algebraMap K L₁)))
  have : IsFinite (X₁.singularLocus L₁).blowupToBase :=
    X₁.isFinite_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsRegular (X₁.singularLocus L₁).blowup :=
    X₁.isRegular_blowup_singularLocus_of_prestableFamily
  -- Pullback square relating `X₁` to `X₀` and their blowups.
  let gX₀K : X₀ ⟶ P.total := pullback.fst P.toBase (Spec.algebraMap K L₀)
  let gX₁K : X₁ ⟶ P.total := pullback.fst P.toBase (Spec.algebraMap K L₁)
  have hX₀K : IsPullback gX₀K (X₀ ↘ Spec (.of L₀)) P.toBase (Spec.algebraMap K L₀) :=
    IsPullback.of_hasPullback P.toBase (Spec.algebraMap K L₀)
  have hX₁K_base : IsPullback gX₁K (X₁ ↘ Spec (.of L₁)) P.toBase (Spec.algebraMap K L₁) :=
    IsPullback.of_hasPullback P.toBase (Spec.algebraMap K L₁)
  have hX₁K : IsPullback gX₁K (X₁ ↘ Spec (.of L₁)) P.toBase
      (Spec.algebraMap L₀ L₁ ≫ Spec.algebraMap K L₀) := by
    rw [Spec.algebraMap_comp_algebraMap K L₀ L₁]
    exact hX₁K_base
  have hX₁₀ := IsPullback.of_right' hX₁K hX₀K
  have hB₁₀ := hX₁₀.isPullback_blowupMapOfEq_singularLocus.flip.paste_vert hX₁₀
  have hbij₁ : ∀ (M : Type u) [Field M] [Algebra L₁ M] {XM : Scheme.{u}}
      {h : XM ⟶ (X₁.singularLocus L₁).blowup} {fM : XM ⟶ Spec (.of M)},
      IsPullback h fM ((X₁.singularLocus L₁).blowupToBase ≫ (X₁ ↘ Spec (.of L₁)))
        (Spec.algebraMap L₁ M) →
      Set.BijOn (h ⁻¹' ·) (irreducibleComponents (X₁.singularLocus L₁).blowup)
        (irreducibleComponents XM) := by
    intro M _ _ XM h fM hM
    exact hcomp₁ L₁ hB₁₀ M hM
  -- Step 2: Every blowup component of `X₁` is smooth proper geometrically integral of dim 1 and genus 0.
  have hcomp_dim : ∀ v : irreducibleComponents (X₁.singularLocus L₁).blowup,
      topologicalKrullDim (X₁.blowupComponent v) = 1 := by
    intro v
    apply le_antisymm (X₁.topologicalKrullDim_blowupComponent_le_one v)
    let I₁ := X₁.singularLocus L₁
    let π₁ := I₁.blowupToBase
    let U₁ := (X₁ ↘ Spec (.of L₁)).smoothLocus
    have hE : (I₁.comap π₁).IsEffectiveCartier := I₁.isEffectiveCartier_comap_blowupToBase
    have : IsSchemeTheoreticallyDominant (Scheme.Opens.ι (I₁.comap π₁).support.compl) :=
      hE.isSchemeTheoreticallyDominant_support_compl_ι
    have hdense : Dense ((I₁.comap π₁).support.compl : Set I₁.blowup) := by
      have hdr : DenseRange (Scheme.Opens.ι (I₁.comap π₁).support.compl) :=
        IsDominant.denseRange
      simpa only [DenseRange, Scheme.Opens.range_ι] using hdr
    obtain ⟨b, hbV, hbE⟩ := hdense.inter_open_nonempty _ (X₁.blowupComponent v).isOpen
      ((X₁.coe_blowupComponent v).symm ▸ v.property.1.nonempty)
    have hbU : π₁ b ∈ U₁ := by
      have hnot : b ∉ (I₁.comap π₁).support := hbE
      rw [Scheme.IdealSheafData.support_comap] at hnot
      have hnot' : π₁ b ∉ I₁.support := hnot
      simpa only [I₁, U₁, X₁.mem_support_singularLocus_iff_notMem_smoothLocus, not_not] using hnot'
    let W : (X₁.blowupComponent v).toScheme.Opens := (X₁.blowupComponent v).ι ⁻¹ᵁ (π₁ ⁻¹ᵁ U₁)
    have hWne : Nonempty W.toScheme := ⟨⟨⟨b, hbV⟩, hbU⟩⟩
    have hWsub : Set.range (W.ι ≫ (X₁.blowupComponent v).ι) ⊆ Set.range (π₁ ⁻¹ᵁ U₁).ι := by
      rintro _ ⟨⟨⟨x, hxV⟩, hxU⟩, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hxU
    let liftW : W.toScheme ⟶ (π₁ ⁻¹ᵁ U₁).toScheme :=
      IsOpenImmersion.lift (π₁ ⁻¹ᵁ U₁).ι (W.ι ≫ (X₁.blowupComponent v).ι) hWsub
    have : IsOpenImmersion (liftW ≫ (π₁ ⁻¹ᵁ U₁).ι) := by
      rw [IsOpenImmersion.lift_fac]; infer_instance
    have : IsOpenImmersion liftW := IsOpenImmersion.of_comp liftW (π₁ ⁻¹ᵁ U₁).ι
    have : IsIso (π₁ ∣_ U₁) := X₁.isIso_blowupToBase_singularLocus_restrict_smoothLocus
    have : SmoothOfRelativeDimension 1 (U₁.ι ≫ (X₁ ↘ Spec (.of L₁))) := inferInstance
    have : SmoothOfRelativeDimension 0 (liftW ≫ (π₁ ∣_ U₁)) := inferInstance
    have hWcomp : (liftW ≫ (π₁ ∣_ U₁)) ≫ (U₁.ι ≫ (X₁ ↘ Spec (.of L₁))) =
        W.ι ≫ ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁)) := by
      rw [Category.assoc, morphismRestrict_ι_assoc, ← Category.assoc liftW,
        IsOpenImmersion.lift_fac, Category.assoc, Scheme.blowupComponent_over]
    have hWsm : SmoothOfRelativeDimension 1
        (W.ι ≫ ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁))) := by
      rw [← hWcomp]
      have : SmoothOfRelativeDimension (0 + 1)
          ((liftW ≫ (π₁ ∣_ U₁)) ≫ (U₁.ι ≫ (X₁ ↘ Spec (.of L₁)))) := inferInstance
      simpa only [zero_add] using this
    have hWdim : topologicalKrullDim W.toScheme = 1 :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (W.ι ≫ ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁))) (n := 1)
    rw [← hWdim]
    exact W.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have hcomp_smooth : ∀ v : irreducibleComponents (X₁.singularLocus L₁).blowup,
      SmoothOfRelativeDimension 1 ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁)) := by
    intro v
    have : ∀ x : (X₁.blowupComponent v).toScheme,
        IsRegularLocalRing ((X₁.blowupComponent v).toScheme.presheaf.stalk x) := fun x =>
      (isRegularLocalRing_stalk_iff_of_isOpenImmersion (X₁.blowupComponent v).ι x).mp inferInstance
    have : Smooth ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁)) :=
      ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁)).smooth_of_isRegularLocalRing_stalk
    exact smoothOfRelativeDimension_of_topologicalKrullDim_eq _ (hcomp_dim v)
  have hcomp_geomInt : ∀ v : irreducibleComponents (X₁.singularLocus L₁).blowup,
      GeometricallyIntegral ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁)) := by
    intro v
    have := hcomp_smooth v
    have : Smooth ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁)) :=
      SmoothOfRelativeDimension.smooth 1 _
    have : GeometricallyIrreducible ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁)) := by
      constructor
      intro M _ s Z fst snd hZ
      let φM : L₁ →+* M := ((Scheme.ΓSpecIso (.of L₁)).inv ≫ s.appTop ≫
        (Scheme.ΓSpecIso (.of M)).hom).hom
      let : Algebra L₁ M := φM.toAlgebra
      have hs : s = Spec.algebraMap L₁ M := by
        calc s = (Spec (.of M)).isoSpec.hom ≫ Spec.map s.appTop ≫ (Spec (.of L₁)).isoSpec.inv := by
              rw [← Category.assoc, Scheme.isoSpec_hom_naturality s, Category.assoc,
                Iso.hom_inv_id, Category.comp_id]
          _ = Spec.map (Scheme.ΓSpecIso (.of M)).hom ≫ Spec.map s.appTop ≫
                Spec.map (Scheme.ΓSpecIso (.of L₁)).inv := by
              simp [Scheme.isoSpec_Spec_hom, Scheme.isoSpec_Spec_inv]
          _ = Spec.algebraMap L₁ M := by
              rw [← Spec.map_comp, ← Spec.map_comp]; rfl
      rw [hs] at hZ
      let YM := pullback ((X₁.singularLocus L₁).blowupToBase ≫ (X₁ ↘ Spec (.of L₁)))
        (Spec.algebraMap L₁ M)
      let hM : YM ⟶ (X₁.singularLocus L₁).blowup := pullback.fst _ _
      have hYM : IsPullback hM (pullback.snd _ _)
          ((X₁.singularLocus L₁).blowupToBase ≫ (X₁ ↘ Spec (.of L₁))) (Spec.algebraMap L₁ M) :=
        IsPullback.of_hasPullback _ _
      have hirr : hM ⁻¹' (v : Set _) ∈ irreducibleComponents YM :=
        (hbij₁ M hYM).mapsTo v.property
      have hopen : IsPullback (hM ∣_ X₁.blowupComponent v) (hM ⁻¹ᵁ X₁.blowupComponent v).ι
          (X₁.blowupComponent v).ι hM :=
        isPullback_morphismRestrict hM (X₁.blowupComponent v)
      have hpb_open : IsPullback (hM ∣_ X₁.blowupComponent v)
          ((hM ⁻¹ᵁ X₁.blowupComponent v).ι ≫ pullback.snd _ _)
          ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁)) (Spec.algebraMap L₁ M) := by
        simpa only [Scheme.blowupComponent_over] using hopen.paste_vert hYM
      let eZ : Z ≅ (hM ⁻¹ᵁ X₁.blowupComponent v).toScheme :=
        hZ.isoIsPullback _ _ hpb_open
      have hirr' : IsIrreducible (((hM ⁻¹ᵁ X₁.blowupComponent v : YM.Opens) : Set YM)) := by
        rw [Scheme.Hom.coe_preimage, Scheme.coe_blowupComponent]
        exact hirr.1
      have : IrreducibleSpace (hM ⁻¹ᵁ X₁.blowupComponent v).toScheme :=
        Subtype.irreducibleSpace hirr'
      exact (Scheme.homeoOfIso eZ).irreducibleSpace_iff.mpr inferInstance
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  -- Genus zero on every component via `Ω := AlgebraicClosure L₁`.
  let Ω := AlgebraicClosure L₁
  have hcomp_genus : ∀ v : irreducibleComponents (X₁.singularLocus L₁).blowup,
      Module.finrank L₁ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (X₁.blowupComponent v).toScheme).obj 1) = 0 := by
    let XΩ : Scheme.{u} := pullback P.toBase (Spec.algebraMap K Ω)
    let : XΩ.Over (Spec (.of Ω)) := ⟨pullback.snd P.toBase (Spec.algebraMap K Ω)⟩
    have : PrestableFamily (XΩ ↘ Spec (.of Ω)) :=
      inferInstanceAs (PrestableFamily (pullback.snd P.toBase (Spec.algebraMap K Ω)))
    have hnodalΩ : AtWorstNodalOfRelativeDimensionOne (XΩ ↘ Spec (.of Ω)) :=
      PrestableFamily.atWorstNodalOfRelativeDimensionOne
    have : IsReduced XΩ := hnodalΩ.isReduced
    let IΩ := XΩ.singularLocus Ω
    let πΩ := IΩ.blowupToBase
    have : IsFinite πΩ := XΩ.isFinite_blowupToBase_singularLocus hnodalΩ
    have : Surjective πΩ := XΩ.surjective_blowupToBase_singularLocus hnodalΩ
    have : IsRegular IΩ.blowup := XΩ.isRegular_blowup_singularLocus_of_prestableFamily
    have : IsSchemeTheoreticallyDominant πΩ := IsSchemeTheoreticallyDominant.of_isDominant πΩ
    have : IsNoetherian XΩ := isNoetherian_of_finiteType (XΩ ↘ Spec (.of Ω))
    have hdimΩ : topologicalKrullDim XΩ ≤ 1 :=
      ((familyOfCurves_iff_of_field (XΩ ↘ Spec (.of Ω))).mp inferInstance).2
    have hintΩ : interior (IΩ.support : Set XΩ) = ∅ := by
      have hE : (IΩ.comap πΩ).IsEffectiveCartier := IΩ.isEffectiveCartier_comap_blowupToBase
      have : IsSchemeTheoreticallyDominant (Scheme.Opens.ι (IΩ.comap πΩ).support.compl) :=
        hE.isSchemeTheoreticallyDominant_support_compl_ι
      have hdense : Dense ((IΩ.comap πΩ).support.compl : Set IΩ.blowup) := by
        have hdr : DenseRange (Scheme.Opens.ι (IΩ.comap πΩ).support.compl) :=
          IsDominant.denseRange
        simpa only [DenseRange, Scheme.Opens.range_ι] using hdr
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨b, hb⟩ := πΩ.surjective x
      have hopen : IsOpen (πΩ ⁻¹' interior (IΩ.support : Set XΩ)) :=
        isOpen_interior.preimage πΩ.continuous
      obtain ⟨b', hb'1, hb'2⟩ := hdense.inter_open_nonempty _ hopen ⟨b, by simpa [hb] using hx⟩
      have hmem : πΩ b' ∈ IΩ.support := interior_subset hb'1
      have hnot : b' ∉ (IΩ.comap πΩ).support := hb'2
      rw [Scheme.IdealSheafData.support_comap] at hnot
      exact hnot hmem
    have : IsModification πΩ :=
      IΩ.isModification_blowupToBase (fun U => by
        have := IsLocallyNoetherian.component_noetherian U
        exact IsNoetherian.noetherian _) hintΩ
    have hsubXΩ : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit XΩ.ringCatSheaf) 1) :=
      hP Ω (Spec.algebraMap K Ω)
    have hsurjΩ := πΩ.cohomologyMap_unitToPushforwardObjUnit_one_surjective hdimΩ
    have hsubPush : Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward πΩ).obj (SheafOfModules.unit IΩ.blowup.ringCatSheaf)) 1) :=
      hsurjΩ.subsingleton
    let : IΩ.blowup.Over (Spec (.of Ω)) := ⟨πΩ ≫ (XΩ ↘ Spec (.of Ω))⟩
    have : πΩ.IsOver (Spec (.of Ω)) := ⟨rfl⟩
    have hsubBlowup : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit IΩ.blowup.ringCatSheaf) 1) :=
      (πΩ.cohomologyPushforwardBaseLinearEquivOfIsAffineHom Ω
        (SheafOfModules.unit IΩ.blowup.ringCatSheaf) 1).toEquiv.subsingleton_congr.mp hsubPush
    -- Decompose `IΩ.blowup` into its clopen irreducible components.
    have hfinΩ : (irreducibleComponents IΩ.blowup).Finite := by
      have : CompactSpace IΩ.blowup :=
        (quasiCompact_iff_compactSpace (πΩ ≫ XΩ ↘ Spec (.of Ω))).mp inferInstance
      have : IsNoetherian IΩ.blowup := {}
      exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    let : Fintype (irreducibleComponents IΩ.blowup) := hfinΩ.fintype
    have hcoverΩ : ⨆ w : irreducibleComponents IΩ.blowup, XΩ.blowupComponent w = ⊤ := by
      apply top_unique
      intro b _
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨TauCeti.irreducibleComponentOf b, ?_⟩
      change b ∈ (XΩ.blowupComponent (TauCeti.irreducibleComponentOf b) : Set IΩ.blowup)
      rw [Scheme.coe_blowupComponent]
      exact TauCeti.mem_irreducibleComponentOf b
    have hdisjΩ : Pairwise (Function.onFun Disjoint (XΩ.blowupComponent (K := Ω))) := by
      intro w₁ w₂ hne
      rw [Function.onFun, disjoint_iff]
      apply TopologicalSpace.Opens.ext
      rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
        Scheme.coe_blowupComponent, Scheme.coe_blowupComponent]
      refine Set.eq_empty_iff_forall_notMem.mpr fun b hb => ?_
      exact hne ((irreducibleComponentOf_eq_iff.mpr hb.1).symm.trans
        (irreducibleComponentOf_eq_iff.mpr hb.2))
    have hsubAll := (Scheme.Modules.cohomologyClopenCoverLinearEquiv (XΩ.blowupComponent (K := Ω)) Ω
      hcoverΩ hdisjΩ (SheafOfModules.unit IΩ.blowup.ringCatSheaf) 1).toEquiv.subsingleton_congr.mp
        hsubBlowup
    -- Relate `X₁` to `XΩ` via pullback and use invariance of genus under base change.
    let gXΩK : XΩ ⟶ P.total := pullback.fst P.toBase (Spec.algebraMap K Ω)
    have hXΩK : IsPullback gXΩK (XΩ ↘ Spec (.of Ω)) P.toBase
        (Spec.algebraMap L₁ Ω ≫ Spec.algebraMap K L₁) := by
      rw [Spec.algebraMap_comp_algebraMap K L₁ Ω]
      exact IsPullback.of_hasPullback P.toBase (Spec.algebraMap K Ω)
    have hXΩ₁ := IsPullback.of_right' hXΩK hX₁K_base
    let bΩ := (X₁.singularLocus L₁).blowupMapOfEq (Scheme.singularLocus_eq_comap_of_isPullback hXΩ₁)
    have hBΩ := hXΩ₁.isPullback_blowupMapOfEq_singularLocus.flip.paste_vert hXΩ₁
    have hbijΩ := hbij₁ Ω hBΩ
    intro v
    let w : irreducibleComponents IΩ.blowup := ⟨bΩ ⁻¹' (v : Set _), hbijΩ.mapsTo v.property⟩
    have hsub_w : Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.restrictFunctor (XΩ.blowupComponent w).ι).obj
          (SheafOfModules.unit IΩ.blowup.ringCatSheaf)) 1) := by
      have := hsubAll
      refine ⟨fun a b => ?_⟩
      have := Subsingleton.elim (fun u : irreducibleComponents IΩ.blowup =>
        if h : u = w then h ▸ a else 0) (fun u : irreducibleComponents IΩ.blowup =>
        if h : u = w then h ▸ b else 0)
      simpa using congrFun this w
    have hunit_w : Subsingleton (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (XΩ.blowupComponent w).toScheme).obj 1) := by
      let e₁ := (Scheme.Modules.cohomologyFunctor (XΩ.blowupComponent w).toScheme 1).mapIso
        (InvertibleSheaf.trivialObjIsoUnit (XΩ.blowupComponent w).toScheme ≪≫
          (Scheme.Modules.restrictUnitIso (XΩ.blowupComponent w).ι).symm)
      exact e₁.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hsub_w
    have hgenus_w : (XΩ.blowupComponent w).toScheme.genus Ω = 0 := by
      have := hunit_w
      rw [Scheme.genus_def]
      exact Module.finrank_zero_of_subsingleton
    have heq : XΩ.blowupComponent w = bΩ ⁻¹ᵁ X₁.blowupComponent v := by
      ext1
      rw [Scheme.coe_blowupComponent, Scheme.Hom.coe_preimage, Scheme.coe_blowupComponent]
    have hopen := IsOpenImmersion.isPullback
      (bΩ.resLE (X₁.blowupComponent v) (XΩ.blowupComponent w) heq.le) _ _ _
      (Scheme.Hom.resLE_comp_ι bΩ heq.le).symm
      (by simpa only [Scheme.Opens.opensRange_ι] using heq.symm)
    have hpb_comp : IsPullback
        (bΩ.resLE (X₁.blowupComponent v) (XΩ.blowupComponent w) heq.le)
        ((XΩ.blowupComponent w).toScheme ↘ Spec (.of Ω))
        ((X₁.blowupComponent v).toScheme ↘ Spec (.of L₁))
        (Spec.algebraMap L₁ Ω) := by
      simpa only [Scheme.blowupComponent_over] using hopen.paste_vert hBΩ
    rw [← Scheme.genus_def, ← genus_eq_of_isPullback_of_isProper hpb_comp, hgenus_w]
  -- Step 3: Find a finite separable extension `K' / L₁` (hence `K' / K`) into which a point
  -- residue field of each component embeds, and package it as `E : FiniteDVRExtension R K`.
  have hfin_comp : (irreducibleComponents (X₁.singularLocus L₁).blowup).Finite := by
    have : CompactSpace (X₁.singularLocus L₁).blowup :=
      (quasiCompact_iff_compactSpace
        ((X₁.singularLocus L₁).blowupToBase ≫ X₁ ↘ Spec (.of L₁))).mp inferInstance
    have : IsNoetherian (X₁.singularLocus L₁).blowup := {}
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let : Fintype (irreducibleComponents (X₁.singularLocus L₁).blowup) := hfin_comp.fintype
  let m : ℕ := Fintype.card (irreducibleComponents (X₁.singularLocus L₁).blowup)
  let eV : Fin m ≃ irreducibleComponents (X₁.singularLocus L₁).blowup :=
    (Fintype.equivFin _).symm
  have hpts : ∀ i : Fin m, ∃ x : (X₁.blowupComponent (eV i)).toScheme,
      FiniteDimensional L₁ ((X₁.blowupComponent (eV i)).toScheme.residueField x) := by
    intro i
    have := hcomp_smooth (eV i)
    have := hcomp_geomInt (eV i)
    obtain ⟨x, hfin, -, -⟩ :=
      (X₁.blowupComponent (eV i)).toScheme.exists_finrank_residueField_le_two_and_isSeparable_of_genus_eq_zero
        (hcomp_genus (eV i))
    exact ⟨x, hfin⟩
  choose xpt hxfin using hpts
  let φ (i : Fin m) :
      (X₁.blowupComponent (eV i)).toScheme.residueField (xpt i) →ₐ[L₁] Ω :=
    have := hxfin i
    IsAlgClosed.lift
  let S : Set Ω := ⋃ i : Fin m,
    have := hxfin i
    Set.range (fun j => φ i (Module.finBasis L₁
      ((X₁.blowupComponent (eV i)).toScheme.residueField (xpt i)) j))
  have hSfin : S.Finite := Set.finite_iUnion fun i => Set.finite_range _
  let : Finite S := hSfin.to_subtype
  let K'₀ : IntermediateField L₁ Ω := IntermediateField.adjoin L₁ S
  have : FiniteDimensional L₁ K'₀ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let K' : IntermediateField K Ω := K'₀.restrictScalars K
  have : FiniteDimensional L₁ K' := inferInstanceAs (FiniteDimensional L₁ K'₀)
  have : FiniteDimensional K K' := Module.Finite.trans L₁ K'
  have : Algebra.IsAlgebraic K K' := Algebra.IsAlgebraic.of_finite K K'
  have : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let ψ (i : Fin m) :
      (X₁.blowupComponent (eV i)).toScheme.residueField (xpt i) →ₐ[L₁] K' :=
    { toRingHom := ((φ i).codRestrict K'₀.toSubalgebra fun z => by
        have := hxfin i
        let b := Module.finBasis L₁ ((X₁.blowupComponent (eV i)).toScheme.residueField (xpt i))
        rw [← b.sum_repr z, map_sum]
        refine Subalgebra.sum_mem K'₀.toSubalgebra fun j _ => ?_
        rw [AlgHom.map_smul_of_tower]
        refine Subalgebra.smul_mem K'₀.toSubalgebra ?_ _
        exact IntermediateField.subset_adjoin L₁ S (Set.mem_iUnion.mpr ⟨i, ⟨j, rfl⟩⟩)).toRingHom
      commutes' := fun a => Subtype.ext ((φ i).commutes a) }
  obtain ⟨E, ⟨eE⟩⟩ := TauCeti.FiniteDVRExtension.exists_algEquiv_extensionField R K K'
  -- Step 4: Construct `ν : Fin m → (projectiveLine E.extensionField ⟶ Q.total)` and verify (0)-(5).
  refine ⟨E, ?_⟩
  dsimp only
  set k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
  set Q := P.pullback k
  let : Q.total.Over (Spec (.of E.extensionField)) := ⟨Q.toBase⟩
  have : PrestableFamily (Q.total ↘ Spec (.of E.extensionField)) := Q.prestableFamily
  let : Algebra L₁ E.extensionField :=
    (eE.symm.toRingHom.comp (algebraMap L₁ K')).toAlgebra
  have : IsScalarTower K L₁ E.extensionField := .of_algebraMap_eq fun a => by
    change algebraMap K E.extensionField a = eE.symm (algebraMap L₁ K' (algebraMap K L₁ a))
    rw [← IsScalarTower.algebraMap_apply K L₁ K' a, eE.symm.commutes]
  let : Algebra L₀ E.extensionField :=
    ((algebraMap L₁ E.extensionField).comp (algebraMap L₀ L₁)).toAlgebra
  have : IsScalarTower L₀ L₁ E.extensionField := .of_algebraMap_eq' rfl
  have : IsScalarTower K L₀ E.extensionField := .of_algebraMap_eq fun a => by
    change algebraMap K E.extensionField a =
      algebraMap L₁ E.extensionField (algebraMap L₀ L₁ (algebraMap K L₀ a))
    rw [← IsScalarTower.algebraMap_apply K L₀ L₁ a,
      ← IsScalarTower.algebraMap_apply K L₁ E.extensionField a]
  -- Pullback square from `Q.total` to `X₁` and their blowups.
  let gQK : Q.total ⟶ P.total := pullback.fst P.toBase k
  have hQ_K : IsPullback gQK (Q.total ↘ Spec (.of E.extensionField)) P.toBase
      (Spec.algebraMap L₁ E.extensionField ≫ Spec.algebraMap K L₁) := by
    rw [Spec.algebraMap_comp_algebraMap K L₁ E.extensionField]
    exact IsPullback.of_hasPullback P.toBase k
  have hQX₁ := IsPullback.of_right' hQ_K hX₁K_base
  let bQ := (X₁.singularLocus L₁).blowupMapOfEq (Scheme.singularLocus_eq_comap_of_isPullback hQX₁)
  have hBQ_sq := hQX₁.isPullback_blowupMapOfEq_singularLocus
  have hBQ := hBQ_sq.flip.paste_vert hQX₁
  have hbijQ := hbij₁ E.extensionField hBQ
  have hwmem : ∀ i : Fin m, bQ ⁻¹' (eV i : Set _) ∈
      irreducibleComponents (Q.total.singularLocus E.extensionField).blowup :=
    fun i => hbijQ.mapsTo (eV i).property
  let w : Fin m → irreducibleComponents (Q.total.singularLocus E.extensionField).blowup :=
    fun i => ⟨bQ ⁻¹' (eV i : Set _), hwmem i⟩
  -- Each component `Q.total.blowupComponent (w i)` is isomorphic to `ℙ¹_{E.extensionField}`.
  have hiso : ∀ i : Fin m,
      ∃ e : (Q.total.blowupComponent (w i)).toScheme ≅ projectiveLine E.extensionField,
        e.hom.IsOver (Spec (.of E.extensionField)) := by
    intro i
    have := hcomp_smooth (eV i)
    have := hcomp_geomInt (eV i)
    have heq : Q.total.blowupComponent (w i) = bQ ⁻¹ᵁ X₁.blowupComponent (eV i) := by
      ext1
      rw [Scheme.coe_blowupComponent, Scheme.Hom.coe_preimage, Scheme.coe_blowupComponent]
    have hpb_comp : IsPullback
        (bQ.resLE (X₁.blowupComponent (eV i)) (Q.total.blowupComponent (w i)) heq.le)
        ((Q.total.blowupComponent (w i)).toScheme ↘ Spec (.of E.extensionField))
        ((X₁.blowupComponent (eV i)).toScheme ↘ Spec (.of L₁))
        (Spec.algebraMap L₁ E.extensionField) := by
      have hopen := IsOpenImmersion.isPullback
        (bQ.resLE (X₁.blowupComponent (eV i)) (Q.total.blowupComponent (w i)) heq.le) _ _ _
        (Scheme.Hom.resLE_comp_ι bQ heq.le).symm
        (by simpa only [Scheme.Opens.opensRange_ι] using heq.symm)
      simpa only [Scheme.blowupComponent_over] using hopen.paste_vert hBQ
    let ψE : (X₁.blowupComponent (eV i)).toScheme.residueField (xpt i) →ₐ[L₁] E.extensionField :=
      { toRingHom := eE.symm.toRingHom.comp (ψ i).toRingHom
        commutes' := fun a => by
          change eE.symm ((ψ i) (algebraMap L₁ _ a)) = eE.symm (algebraMap L₁ K' a)
          rw [(ψ i).commutes] }
    exact (X₁.blowupComponent (eV i)).toScheme.exists_iso_projectiveLine_of_isPullback_of_genus_eq_zero
      hpb_comp (hcomp_genus (eV i)) (xpt i) ψE
  choose iso hiso_over using hiso
  let π := (Q.total.singularLocus E.extensionField).blowupToBase
  have : IsFinite π :=
    Q.total.isFinite_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : Surjective π :=
    Q.total.surjective_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsRegular (Q.total.singularLocus E.extensionField).blowup :=
    Q.total.isRegular_blowup_singularLocus_of_prestableFamily
  let ν : Fin m → (projectiveLine E.extensionField ⟶ Q.total) :=
    fun i => (iso i).inv ≫ (Q.total.blowupComponent (w i)).ι ≫ π
  refine ⟨m, ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (0) Over `Spec E.extensionField`
    intro i
    have := hiso_over i
    calc ν i ≫ Q.toBase
        = (iso i).inv ≫ ((Q.total.blowupComponent (w i)).toScheme ↘ Spec (.of E.extensionField)) := by
          simp only [ν, π, Category.assoc, Scheme.blowupComponent_over]; rfl
      _ = projectiveLine E.extensionField ↘ Spec (.of E.extensionField) := by
          rw [← (hiso_over i).comp_over, Iso.inv_hom_id_assoc]
  · -- (1) Each `ν i` is finite
    intro i
    have : IsClosedImmersion (Q.total.blowupComponent (w i)).ι :=
      .of_isPreimmersion _ (by
        rw [Scheme.Opens.range_ι, Scheme.coe_blowupComponent]
        exact isClosed_of_mem_irreducibleComponents _ (w i).property)
    dsimp only [ν]
    infer_instance
  · -- (2) Jointly surjective
    intro x
    obtain ⟨b, rfl⟩ := π.surjective x
    let c := TauCeti.irreducibleComponentOf b
    obtain ⟨v, hv, hvc⟩ := hbijQ.surjOn c.property
    let i := eV.symm ⟨v, hv⟩
    have hwi : (w i).val = c.val := by
      simpa only [w, i, Equiv.apply_symm_apply] using hvc
    have hb : b ∈ Q.total.blowupComponent (w i) := by
      change b ∈ (Q.total.blowupComponent (w i) : Set _)
      rw [Scheme.coe_blowupComponent, hwi]
      exact TauCeti.mem_irreducibleComponentOf b
    refine ⟨i, (iso i).hom ⟨b, hb⟩, ?_⟩
    simp only [ν, Scheme.Hom.comp_apply]
    have hinv : (iso i).inv ((iso i).hom ⟨b, hb⟩) = ⟨b, hb⟩ := by
      change ((iso i).hom ≫ (iso i).inv) ⟨b, hb⟩ = ⟨b, hb⟩
      rw [Iso.hom_inv_id]; rfl
    rw [hinv]
    rfl
  · -- (3) Jointly injective on `Q.toBase.smoothLocus`
    intro i i' y y' heq hsm
    have hsm' : ν i y ∈ (Q.total ↘ Spec (.of E.extensionField)).smoothLocus := hsm
    have hb : (Q.total.blowupComponent (w i)).ι ((iso i).inv y) =
        (Q.total.blowupComponent (w i')).ι ((iso i').inv y') := by
      apply Q.total.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus
      · simpa only [ν, π, Scheme.Hom.comp_apply] using heq
      · simpa only [ν, π, Scheme.Hom.comp_apply] using hsm'
    have hwi : w i = w i' := by
      have hm1 : (Q.total.blowupComponent (w i)).ι ((iso i).inv y) ∈ (w i : Set _) := by
        rw [← Scheme.coe_blowupComponent]; exact ((iso i).inv y).property
      have hm2 : (Q.total.blowupComponent (w i)).ι ((iso i).inv y) ∈ (w i' : Set _) := by
        rw [hb, ← Scheme.coe_blowupComponent]; exact ((iso i').inv y').property
      exact (irreducibleComponentOf_eq_iff.mpr hm1).symm.trans
        (irreducibleComponentOf_eq_iff.mpr hm2)
    have hii' : i = i' := eV.injective (Subtype.ext (hbijQ.injOn (eV i).property (eV i').property
      (congrArg Subtype.val hwi)))
    subst hii'
    refine ⟨rfl, ?_⟩
    have hy' : (iso i).inv y = (iso i).inv y' := (Q.total.blowupComponent (w i)).ι.isOpenEmbedding.injective hb
    have h1 : (iso i).hom ((iso i).inv y) = y := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    have h2 : (iso i).hom ((iso i).inv y') = y' := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    rw [← h1, ← h2, hy']
  · -- (4) Each `ν i ∣_ Q.toBase.smoothLocus` is an open immersion
    intro i
    change IsOpenImmersion (ν i ∣_ (Q.total ↘ Spec (.of E.extensionField)).smoothLocus)
    have h1 : IsOpenImmersion (((iso i).inv ≫ (Q.total.blowupComponent (w i)).ι) ∣_
        (π ⁻¹ᵁ (Q.total ↘ Spec (.of E.extensionField)).smoothLocus)) := inferInstance
    have : IsIso (π ∣_ (Q.total ↘ Spec (.of E.extensionField)).smoothLocus) :=
      Q.total.isIso_blowupToBase_singularLocus_restrict_smoothLocus
    have h2 : IsOpenImmersion (π ∣_ (Q.total ↘ Spec (.of E.extensionField)).smoothLocus) :=
      inferInstance
    have hν : ν i = ((iso i).inv ≫ (Q.total.blowupComponent (w i)).ι) ≫ π := by
      simp only [ν, Category.assoc]
    rw [hν, morphismRestrict_comp]
    exact MorphismProperty.comp_mem @IsOpenImmersion _ _ h1 h2
  · -- (5) Every point over a non-smooth point is `E.extensionField`-rational
    intro i y hns
    have hns' : ν i y ∉ (Q.total ↘ Spec (.of E.extensionField)).smoothLocus := hns
    let b : (Q.total.singularLocus E.extensionField).blowup :=
      (Q.total.blowupComponent (w i)).ι ((iso i).inv y)
    have hmemS : π b ∈ (Q.total.singularLocus E.extensionField).support := by
      rw [Q.total.mem_support_singularLocus_iff_notMem_smoothLocus]
      simpa only [ν, π, b, Scheme.Hom.comp_apply] using hns'
    obtain ⟨s, hs⟩ := (Scheme.IdealSheafData.range_subschemeι _).ge hmemS
    obtain ⟨br, -, hbr⟩ := Scheme.exists_preimage_of_isPullback
      (Q.total.isPullback_branchScheme E.extensionField) s b hs
    have hQK_pb : IsPullback gQK
        (Q.total ↘ Spec (.of E.extensionField)) (X ↘ Spec (.of K))
        (Spec.algebraMap K E.extensionField) :=
      IsPullback.of_hasPullback P.toBase k
    obtain ⟨eS, eB, heS, heB⟩ := hsplit₀ E.extensionField Q.total inferInstance gQK hQK_pb
    let z : Spec (.of (Fin 2 → Fin nNodes → E.extensionField)) := eB.hom br
    -- Every prime ideal of a finite product of fields is the kernel of a coordinate projection.
    have hev : ∃ (a : Fin 2) (c : Fin nNodes),
        z = PrimeSpectrum.comap
          ((Pi.evalRingHom (fun _ : Fin nNodes => E.extensionField) c).comp
            (Pi.evalRingHom (fun _ : Fin 2 => Fin nNodes → E.extensionField) a))
          (IsLocalRing.closedPoint E.extensionField) := by
      let delta (a : Fin 2) (c : Fin nNodes) : Fin 2 → Fin nNodes → E.extensionField :=
        fun a' c' => if a' = a ∧ c' = c then 1 else 0
      have hsum : (∑ a : Fin 2, ∑ c : Fin nNodes, delta a c) = 1 := by
        ext a' c'
        simp only [Finset.sum_apply, Pi.one_apply, delta]
        rw [Finset.sum_eq_single a'
          (fun a _ ha => Finset.sum_eq_zero fun c _ => ite_eq_right (fun h => ha h.1.symm))
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single c'
          (fun c _ hc => ite_eq_right (fun h => hc h.2.symm))
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      have hex : ∃ a : Fin 2, ∃ c : Fin nNodes, delta a c ∉ z.asIdeal := by
        by_contra hall
        push Not at hall
        have h1 : (1 : Fin 2 → Fin nNodes → E.extensionField) ∈ z.asIdeal := by
          rw [← hsum]
          exact Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun c _ => hall a c
        exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      obtain ⟨a, c, hac⟩ := hex
      refine ⟨a, c, PrimeSpectrum.ext ?_⟩
      ext f
      simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.comp_apply,
        Pi.evalRingHom_apply]
      have h0 : (IsLocalRing.closedPoint E.extensionField).asIdeal = ⊥ :=
        Ideal.eq_bot_of_prime _
      rw [h0, Ideal.mem_bot]
      constructor
      · intro hf
        by_contra hne
        have hprod : delta a c = (fun a' c' => (f a c)⁻¹ * delta a c a' c') * f := by
          ext a' c'
          simp only [Pi.mul_apply, delta]
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩
            simp [inv_mul_cancel₀ hne]
          · simp
        exact hac (hprod ▸ z.asIdeal.mul_mem_left _ hf)
      · intro hf
        have hprod : delta a c * f = 0 := by
          ext a' c'
          simp only [Pi.mul_apply, Pi.zero_apply, delta]
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩
            simp [hf]
          · simp
        exact (z.isPrime.mem_or_mem (hprod ▸ z.asIdeal.zero_mem)).resolve_left hac
    obtain ⟨a, c, hz⟩ := hev
    let ev : (Fin 2 → Fin nNodes → E.extensionField) →+* E.extensionField :=
      (Pi.evalRingHom (fun _ : Fin nNodes => E.extensionField) c).comp
        (Pi.evalRingHom (fun _ : Fin 2 => Fin nNodes → E.extensionField) a)
    let q₀ : Spec (.of E.extensionField) ⟶
        Spec (.of (Fin 2 → Fin nNodes → E.extensionField)) :=
      Spec.map (CommRingCat.ofHom ev)
    let ptE : Spec (.of E.extensionField) := IsLocalRing.closedPoint E.extensionField
    have hq₀_pt : q₀ ptE = z := hz.symm
    have hq₀_comp : q₀ ≫ Spec.algebraMap (Fin nNodes → E.extensionField)
        (Fin 2 → Fin nNodes → E.extensionField) ≫
        Spec.algebraMap E.extensionField (Fin nNodes → E.extensionField) = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
      congr 1
    let q : Spec (.of E.extensionField) ⟶ (Q.total.singularLocus E.extensionField).blowup :=
      q₀ ≫ eB.inv ≫ Q.total.branchSchemeToBlowup E.extensionField
    have hq_pt : q ptE = b := by
      change Q.total.branchSchemeToBlowup E.extensionField (eB.inv (q₀ ptE)) = b
      rw [hq₀_pt]
      have hinv : eB.inv z = br := by
        change (eB.hom ≫ eB.inv) br = br
        rw [Iso.hom_inv_id]; rfl
      rw [hinv, hbr]
    have hq_range : Set.range q ⊆ Set.range (Q.total.blowupComponent (w i)).ι := by
      rintro _ ⟨u, rfl⟩
      have hu : u = ptE := Subsingleton.elim _ _
      rw [hu, hq_pt]
      exact ⟨(iso i).inv y, rfl⟩
    let q₁ : Spec (.of E.extensionField) ⟶ (Q.total.blowupComponent (w i)).toScheme :=
      IsOpenImmersion.lift (Q.total.blowupComponent (w i)).ι q hq_range
    let p : Spec (.of E.extensionField) ⟶ projectiveLine E.extensionField :=
      q₁ ≫ (iso i).hom
    have := hiso_over i
    refine ⟨p, ?_, ptE, ?_⟩
    · calc p ≫ (projectiveLine E.extensionField ↘ Spec (.of E.extensionField))
          = q₁ ≫ ((Q.total.blowupComponent (w i)).toScheme ↘ Spec (.of E.extensionField)) := by
            rw [Category.assoc, (hiso_over i).comp_over]
        _ = q ≫ π ≫ (Q.total ↘ Spec (.of E.extensionField)) := by
            rw [Scheme.blowupComponent_over, ← Category.assoc, IsOpenImmersion.lift_fac]
        _ = q₀ ≫ eB.inv ≫ Q.total.branchSchemeToSingularLocus E.extensionField ≫
              (Q.total.singularLocus E.extensionField).subschemeι ≫
              (Q.total ↘ Spec (.of E.extensionField)) := by
            simp only [q, π, Category.assoc]
            rw [← Q.total.branchSchemeToSingularLocus_subschemeι_assoc E.extensionField]
        _ = q₀ ≫ eB.inv ≫ (eB.hom ≫ Spec.algebraMap (Fin nNodes → E.extensionField)
              (Fin 2 → Fin nNodes → E.extensionField)) ≫
              Spec.algebraMap E.extensionField (Fin nNodes → E.extensionField) := by
            rw [← heS, ← Category.assoc (Q.total.branchSchemeToSingularLocus E.extensionField),
              ← heB]
        _ = 𝟙 _ := by
            rw [Category.assoc eB.hom, Iso.inv_hom_id_assoc]
            exact hq₀_comp
    · have hq₁_pt : q₁ ptE = (iso i).inv y := by
        apply (Q.total.blowupComponent (w i)).ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, hq_pt]
      change (iso i).hom (q₁ ptE) = y
      rw [hq₁_pt]
      change ((iso i).inv ≫ (iso i).hom) y = y
      rw [Iso.inv_hom_id]
      rfl

end HodgeAtoms.Stack
