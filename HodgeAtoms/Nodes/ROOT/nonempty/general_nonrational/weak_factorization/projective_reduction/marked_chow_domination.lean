module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.Defs
public import Hironaka.Scheme.Modules.IdealSheaf
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Basic.Complex.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import Hironaka.Scheme.ProjectiveBundle.BlowUp
import Hironaka.Scheme.IdealSheaf.Order.Semicontinuity
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChainDominating
import StacksFrontier.AlgebraicGeometry.CartierAffineLocalConverse.Basic
import StacksFrontier.AlgebraicGeometry.RestrictIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.birational_principal_divisor_pushforward.codimension_one_isomorphism.maximal_isomorphism_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.marked_chow_domination.projective_birational_ideal_presentation.proof

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction


/-- A proper birational map with a marked isomorphism locus admits an integral projective
refinement that is still an isomorphism on that locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.marked_chow_domination.marked_ideal_exists.marked_chow_projective_refinement"]
theorem marked_chow_projective_refinement
    (X T : Scheme)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sT : T ⟶ Spec (CommRingCat.of ℂ))
    (hXintegral : AlgebraicGeometry.IsIntegral X)
    (hXseparated : Scheme.IsSeparated X)
    (hXfinite : FiniteType sX)
    (hXsmooth : Smooth sX)
    (hTintegral : AlgebraicGeometry.IsIntegral T)
    (hTseparated : Scheme.IsSeparated T)
    (hTfinite : FiniteType sT)
    (p : T ⟶ X)
    (hp : sT = p ≫ sX)
    (hproper : IsProper p)
    (hbirational : ∃ f : T.PartialIso X, f.IsOver sT sX ∧
      p.toRationalMap = f.toRationalMap)
    (V : X.Opens)
    (hV : IsIso (p ∣_ V)) :
    ∃ (Y : Scheme) (sY : Y ⟶ Spec (CommRingCat.of ℂ))
      (a : Y ⟶ T) (r : Y ⟶ X),
      AlgebraicGeometry.IsIntegral Y ∧ Scheme.IsSeparated Y ∧ FiniteType sY ∧
      sY = r ≫ sX ∧ a ≫ p = r ∧
      IsGrothendieckProjective r ∧
      (∃ f : Y.PartialIso X, f.IsOver sY sX ∧
        r.toRationalMap = f.toRationalMap) ∧ IsIso (r ∣_ V) := by
  classical
  haveI := hXintegral
  haveI := hXseparated
  haveI := hXfinite
  haveI := hTintegral
  haveI := hTseparated
  haveI := hTfinite
  haveI := hproper
  haveI : IsLocallyNoetherian X := Scheme.Hom.isLocallyNoetherian_of_field sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : AlgebraicGeometry.IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  obtain ⟨f, hfOver, hfEq⟩ := hbirational
  -- `p` is an isomorphism over the target open of `f`: the two partial maps are
  -- equivalent, hence equal over the source of `f`, and the resulting inverse
  -- morphism is checked on the dense open where both maps land in `f.source`.
  have hpiso : IsIso (p ∣_ f.target) := by
    haveI : f.toPartialMap.IsOver sT sX := ⟨by
      simp only [Scheme.PartialIso.toPartialMap_hom, Scheme.PartialIso.toPartialMap_domain,
        Category.assoc]
      exact hfOver⟩
    have hequiv : f.toPartialMap.equiv p.toPartialMap :=
      Scheme.PartialMap.toRationalMap_eq_iff.mp hfEq.symm
    have hhom : f.toPartialMap.hom = f.toPartialMap.domain.ι ≫ p :=
      (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated sT sX hp.symm).mp hequiv
    simp only [Scheme.PartialIso.toPartialMap_hom] at hhom
    have hhom' : f.iso.hom ≫ f.target.ι = f.source.ι ≫ p := hhom
    have hmem : ∀ x : f.source, p x.1 ∈ f.target := by
      intro x
      have h : (f.source.ι ≫ p) x = (f.iso.hom ≫ f.target.ι) x := by rw [← hhom']
      change (f.source.ι ≫ p) x ∈ f.target
      rw [h]
      exact (f.iso.hom x).2
    have hrange : Set.range (f.iso.inv ≫ f.source.ι) ⊆ Set.range (p ⁻¹ᵁ f.target).ι := by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨(f.iso.inv w).1, hmem (f.iso.inv w)⟩, rfl⟩
    let q : f.target.toScheme ⟶ (p ⁻¹ᵁ f.target).toScheme :=
      IsOpenImmersion.lift (p ⁻¹ᵁ f.target).ι (f.iso.inv ≫ f.source.ι) hrange
    have hqι : q ≫ (p ⁻¹ᵁ f.target).ι = f.iso.inv ≫ f.source.ι :=
      IsOpenImmersion.lift_fac _ _ _
    have hinv_hom : q ≫ (p ∣_ f.target) = 𝟙 f.target.toScheme := by
      rw [← cancel_mono f.target.ι]
      calc (q ≫ (p ∣_ f.target)) ≫ f.target.ι
          = q ≫ ((p ∣_ f.target) ≫ f.target.ι) := Category.assoc _ _ _
        _ = q ≫ ((p ⁻¹ᵁ f.target).ι ≫ p) := by rw [morphismRestrict_ι]
        _ = (q ≫ (p ⁻¹ᵁ f.target).ι) ≫ p := (Category.assoc _ _ _).symm
        _ = (f.iso.inv ≫ f.source.ι) ≫ p := by rw [hqι]
        _ = f.iso.inv ≫ (f.source.ι ≫ p) := Category.assoc _ _ _
        _ = f.iso.inv ≫ (f.iso.hom ≫ f.target.ι) := by rw [← hhom']
        _ = (f.iso.inv ≫ f.iso.hom) ≫ f.target.ι := (Category.assoc _ _ _).symm
        _ = f.target.ι := by rw [f.iso.inv_hom_id, Category.id_comp]
        _ = (𝟙 f.target.toScheme) ≫ f.target.ι := (Category.id_comp _).symm
    have hom_inv : (p ∣_ f.target) ≫ q = 𝟙 (p ⁻¹ᵁ f.target).toScheme := by
      rw [← cancel_mono (p ⁻¹ᵁ f.target).ι]
      have hstep : ((p ∣_ f.target) ≫ q) ≫ (p ⁻¹ᵁ f.target).ι
          = (p ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι := by
        rw [Category.assoc, hqι]
      rw [hstep]
      set U' : (p ⁻¹ᵁ f.target).toScheme.Opens := (p ⁻¹ᵁ f.target).ι ⁻¹ᵁ f.source with hU'
      have hIrrT : IrreducibleSpace T := inferInstance
      have hηspec : IsGenericPoint (genericPoint T) (Set.univ : Set T) :=
        @genericPoint_spec T inferInstance inferInstance hIrrT
      have hη : genericPoint T ∈ f.source :=
        (hηspec.mem_open_set_iff f.source.isOpen).mpr (by simpa using f.dense_source.nonempty)
      have hU'ne : (U' : Set (p ⁻¹ᵁ f.target).toScheme).Nonempty :=
        ⟨⟨genericPoint T, hmem ⟨genericPoint T, hη⟩⟩, hη⟩
      haveI : Nonempty (p ⁻¹ᵁ f.target).toScheme :=
        ⟨⟨genericPoint T, hmem ⟨genericPoint T, hη⟩⟩⟩
      haveI : AlgebraicGeometry.IsIntegral (p ⁻¹ᵁ f.target).toScheme :=
        (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
          ⟨inferInstance, inferInstance⟩
      have hU'dense : Dense (U' : Set (p ⁻¹ᵁ f.target).toScheme) := U'.2.dense hU'ne
      haveI : IsDominant U'.ι := Opens.isDominant_ι hU'dense
      have hhomS : (f.source.ι ≫ p) ≫ sX = (f.iso.hom ≫ f.target.ι) ≫ sX := by
        rw [hhom']
      have hover : ((p ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι) ≫ sT
          = (p ⁻¹ᵁ f.target).ι ≫ sT := by
        simp only [Category.assoc, hp]
        rw [← Category.assoc f.source.ι p sX, ← hhom']
        simp only [Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι_assoc]
      have hU'eq : U'.ι ≫ ((p ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι)
          = U'.ι ≫ (p ⁻¹ᵁ f.target).ι := by
        have hrange' : Set.range (U'.ι ≫ (p ⁻¹ᵁ f.target).ι)
            ⊆ Set.range f.source.ι := by
          rintro _ ⟨u, rfl⟩
          exact ⟨⟨(U'.ι u).1, u.2⟩, rfl⟩
        let r : U'.toScheme ⟶ f.source.toScheme :=
          IsOpenImmersion.lift f.source.ι (U'.ι ≫ (p ⁻¹ᵁ f.target).ι) hrange'
        have hrι : r ≫ f.source.ι = U'.ι ≫ (p ⁻¹ᵁ f.target).ι :=
          IsOpenImmersion.lift_fac _ _ _
        have hφU : U'.ι ≫ (p ∣_ f.target) = r ≫ f.iso.hom := by
          rw [← cancel_mono f.target.ι]
          calc (U'.ι ≫ (p ∣_ f.target)) ≫ f.target.ι
              = U'.ι ≫ ((p ⁻¹ᵁ f.target).ι ≫ p) := by
                rw [Category.assoc, morphismRestrict_ι]
            _ = (U'.ι ≫ (p ⁻¹ᵁ f.target).ι) ≫ p := (Category.assoc _ _ _).symm
            _ = (r ≫ f.source.ι) ≫ p := by rw [hrι]
            _ = r ≫ (f.source.ι ≫ p) := Category.assoc _ _ _
            _ = r ≫ (f.iso.hom ≫ f.target.ι) := by rw [← hhom']
            _ = (r ≫ f.iso.hom) ≫ f.target.ι := (Category.assoc _ _ _).symm
        calc U'.ι ≫ ((p ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι)
            = (r ≫ f.iso.hom) ≫ f.iso.inv ≫ f.source.ι := by
              simp only [← Category.assoc, hφU]
          _ = r ≫ f.source.ι := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
          _ = U'.ι ≫ (p ⁻¹ᵁ f.target).ι := hrι
      have hOd : AlgebraicGeometry.IsReduced (p ⁻¹ᵁ f.target).toScheme := by infer_instance
      have hmain := ext_of_isDominant_of_isSeparated sT hover U'.ι hU'eq
      rw [hmain]
      simp
    exact ⟨q, hom_inv, hinv_hom⟩
  -- Restricting an isomorphism-over-`U` morphism to a smaller open `W ≤ U`.
  have hrestrict : ∀ {Y Z : Scheme} (f : Y ⟶ Z) {U W : Z.Opens}, W ≤ U →
      IsIso (f ∣_ U) → IsIso (f ∣_ W) := by
    intro Y Z f U W hWU hU
    haveI := hU
    let W' : U.toScheme.Opens := U.ι ⁻¹ᵁ W
    have himg : U.ι ''ᵁ W' = W := Stacks.RestrictIso.ι_image_ι_preimage_of_le hWU
    have h1 : IsIso (f ∣_ U ∣_ W') := inferInstance
    have h2 := morphismRestrictRestrict f U W'
    rw [himg] at h2
    haveI : IsIso h2.hom.left := by infer_instance
    haveI : IsIso h2.hom.right := by infer_instance
    have hw : h2.hom.left ≫ (f ∣_ W) = (f ∣_ U ∣_ W') ≫ h2.hom.right := h2.hom.w
    have h3 : (f ∣_ W) = inv h2.hom.left ≫ (f ∣_ U ∣_ W') ≫ h2.hom.right := by
      rw [← hw]
      simp [Category.assoc]
    rw [h3]
    infer_instance
  -- The maximal open over which `p` is an isomorphism is dense (it contains
  -- `f.target`) and contains `V`.
  set Umax : X.Opens := sSup {V : X.Opens | IsIso (p ∣_ V)} with hUmaxdef
  obtain ⟨-, hUmaxiso, hUmaxmax⟩ := HodgeAtoms.maximal_isomorphism_locus p
  haveI : IsIso (p ∣_ Umax) := hUmaxiso
  have hUmaxdense : Dense (Umax : Set X) :=
    f.dense_target.mono (fun x hx => hUmaxmax f.target hpiso hx)
  have hVle : V ≤ Umax := hUmaxmax V hV
  -- Stacks 081T: a `Umax`-admissible blowup `b` of `X` dominates `p`.
  obtain ⟨Y', b, ⟨I, _hIfp, hdisj, e, he⟩, g, hg⟩ :=
    Stacks.ResolutionOfSurfaces.exists_isAdmissibleBlowup_dominating_of_isNoetherian p Umax
  -- Transport the admissible blowup to Hironaka's blowup along `I`.
  have hinv : (I.comap I.blowUpπ).IsInvertible :=
    (Scheme.IdealSheafData.blowUp.isBlowUp I).admissible
  have hcartier : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap I.blowUpπ) :=
    (Stacks.CartierAffineLocalConverse.isEffectiveCartierDivisor_iff_nonZeroDivisor _).mpr hinv
  obtain ⟨j, hj⟩ :=
    Stacks.Blowup.exists_hom_blowUp_of_isEffectiveCartierDivisor_reesData I I.blowUpπ hcartier
  let a : I.blowUp ⟶ T := j ≫ e.inv ≫ g
  have ha : a ≫ p = I.blowUpπ := by
    show (j ≫ e.inv ≫ g) ≫ p = I.blowUpπ
    rw [Category.assoc, Category.assoc, hg, ← he, e.inv_hom_id_assoc, hj]
  haveI : IsProper I.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π I
  have hP : IsGrothendieckProjective I.blowUpπ :=
    Scheme.IdealSheafData.isProjective_blowUpπ I
  have hR : IsIso (I.blowUpπ ∣_ I.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  haveI := hR
  have hUle : Umax ≤ I.support.compl :=
    fun x hx => Set.disjoint_left.mp hdisj hx
  have hIrrX : IrreducibleSpace X := inferInstance
  have hηspecX : IsGenericPoint (genericPoint X) (Set.univ : Set X) :=
    @genericPoint_spec X inferInstance inferInstance hIrrX
  have hηU : genericPoint X ∈ Umax :=
    (hηspecX.mem_open_set_iff Umax.isOpen).mpr (by simpa using hUmaxdense.nonempty)
  have hηc : genericPoint X ∈ I.support.compl :=
    Set.disjoint_left.mp hdisj hηU
  have hnonempty : Nonempty I.blowUp :=
    ⟨((asIso (I.blowUpπ ∣_ I.support.compl)).inv ⟨genericPoint X, hηc⟩).1⟩
  have hInt : AlgebraicGeometry.IsIntegral I.blowUp := by
    rcases HodgeAtoms.hironakaIntegralSchemeBlowUpEmptyOrIntegral X I with hEmpty | hInt
    · exact (hEmpty.false hnonempty.some).elim
    · exact hInt
  haveI := hInt
  have hSep : Scheme.IsSeparated I.blowUp := by
    constructor
    rw [← Limits.terminal.comp_from (I.blowUpπ ≫ sX)]
    infer_instance
  have hFin : FiniteType (I.blowUpπ ≫ sX) := by infer_instance
  have hUd : Dense (I.support.compl : Set X) :=
    hUmaxdense.mono (fun x hx => hUle hx)
  have hVne : ((I.blowUpπ ⁻¹ᵁ I.support.compl) : Set I.blowUp).Nonempty :=
    ⟨((asIso (I.blowUpπ ∣_ I.support.compl)).inv ⟨genericPoint X, hηc⟩).1,
     ((asIso (I.blowUpπ ∣_ I.support.compl)).inv ⟨genericPoint X, hηc⟩).2⟩
  have hVd : Dense ((I.blowUpπ ⁻¹ᵁ I.support.compl) : Set I.blowUp) :=
    (I.blowUpπ ⁻¹ᵁ I.support.compl).2.dense hVne
  let ψ : I.blowUp.PartialIso X :=
    { source := I.blowUpπ ⁻¹ᵁ I.support.compl
      dense_source := hVd
      target := I.support.compl
      dense_target := hUd
      iso := asIso (I.blowUpπ ∣_ I.support.compl) }
  have hψ : ψ.IsOver (I.blowUpπ ≫ sX) sX := by
    show (I.blowUpπ ∣_ I.support.compl) ≫ (Scheme.Opens.ι I.support.compl) ≫ sX
        = (I.blowUpπ ⁻¹ᵁ I.support.compl).ι ≫ (I.blowUpπ ≫ sX)
    rw [morphismRestrict_ι_assoc]
  have hρeq : ψ.toRationalMap = I.blowUpπ.toRationalMap := by
    apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
    refine ⟨I.blowUpπ ⁻¹ᵁ I.support.compl, hVd, le_rfl, le_top, ?_⟩
    simp [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap, ψ,
      Scheme.Hom.toPartialMap, morphismRestrict_ι]
  have hIsoV : IsIso (I.blowUpπ ∣_ V) :=
    hrestrict I.blowUpπ (le_trans hVle hUle) hR
  exact ⟨I.blowUp, I.blowUpπ ≫ sX, a, I.blowUpπ, hInt, hSep, hFin, rfl, ha, hP,
    ⟨ψ, hψ, hρeq.symm⟩, hIsoV⟩

/-- Marked ideal presentation for an integral projective birational morphism. The ideal is
the unit ideal on the prescribed isomorphism locus, and its blow-up maps to the given source. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.marked_chow_domination.marked_ideal_exists.projective_birational_ideal_presentation"]
theorem projective_birational_ideal_presentation
    (X Y : Scheme)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sY : Y ⟶ Spec (CommRingCat.of ℂ))
    (hXintegral : AlgebraicGeometry.IsIntegral X)
    (hXseparated : Scheme.IsSeparated X)
    (hXfinite : FiniteType sX)
    (hYintegral : AlgebraicGeometry.IsIntegral Y)
    (hYseparated : Scheme.IsSeparated Y)
    (hYfinite : FiniteType sY)
    (r : Y ⟶ X)
    (hr : sY = r ≫ sX)
    (hprojective : IsGrothendieckProjective r)
    (hbirational : ∃ f : Y.PartialIso X, f.IsOver sY sX ∧
      r.toRationalMap = f.toRationalMap)
    (V : X.Opens)
    (hV : IsIso (r ∣_ V)) :
    ∃ I : X.IdealSheafData,
      I ≠ 0 ∧ SheafOfModules.IsFiniteType I.toModules ∧
      I.comap V.ι = ⊤ ∧ IsIso (I.blowUpπ ∣_ V) ∧
      ∃ q : I.blowUp ⟶ Y, q ≫ r = I.blowUpπ :=
  projective_birational_ideal_presentation_proof X Y sX sY hXintegral hXseparated
    hXfinite hYintegral hYseparated hYfinite r hr hprojective hbirational V hV

/-- For a proper birational morphism that is an isomorphism over `V`, a nonzero locally finitely
generated ideal on `X`, equal to the unit ideal on `V`, has blow-up dominating `T` over `X`; over
`V` the map `q` is the unique map to `p ⁻¹ᵁ V` induced by the two isomorphisms over `V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.marked_chow_domination"]
theorem marked_chow_domination
    (X T : Scheme)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sT : T ⟶ Spec (CommRingCat.of ℂ))
    (hXintegral : AlgebraicGeometry.IsIntegral X)
    (hXseparated : Scheme.IsSeparated X)
    (hXfinite : FiniteType sX)
    (hXsmooth : Smooth sX)
    (hTintegral : AlgebraicGeometry.IsIntegral T)
    (hTseparated : Scheme.IsSeparated T)
    (hTfinite : FiniteType sT)
    (p : T ⟶ X)
    (hp : sT = p ≫ sX)
    (hproper : IsProper p)
    (hbirational : ∃ f : T.PartialIso X, f.IsOver sT sX ∧
      p.toRationalMap = f.toRationalMap)
    (V : X.Opens)
    (hV : IsIso (p ∣_ V)) :
    ∃ I : X.IdealSheafData,
      I ≠ 0 ∧
      SheafOfModules.IsFiniteType I.toModules ∧
      I.comap V.ι = ⊤ ∧
      IsIso (I.blowUpπ ∣_ V) ∧
      ∃ q : I.blowUp ⟶ T,
        q ≫ p = I.blowUpπ ∧
        ∃! r : (I.blowUpπ ⁻¹ᵁ V).toScheme ⟶ (p ⁻¹ᵁ V).toScheme,
          r ≫ (p ⁻¹ᵁ V).ι = (I.blowUpπ ⁻¹ᵁ V).ι ≫ q ∧
          r = (I.blowUpπ ∣_ V) ≫ inv (p ∣_ V) := by
  obtain ⟨Y, sY, a, r, hYintegral, hYseparated, hYfinite, hYstructure,
      hr, hRprojective, hRbirational, hRV⟩ :=
    marked_chow_projective_refinement X T sX sT hXintegral hXseparated hXfinite
      hXsmooth hTintegral hTseparated hTfinite p hp hproper hbirational V hV
  obtain ⟨I, hI0, hIfin, hIV, hIiso, q, hqr⟩ :=
    projective_birational_ideal_presentation X Y sX sY hXintegral hXseparated
      hXfinite hYintegral hYseparated hYfinite r hYstructure hRprojective
      hRbirational V hRV
  have hq : (q ≫ a) ≫ p = I.blowUpπ := by
    calc
      (q ≫ a) ≫ p = q ≫ (a ≫ p) := Category.assoc _ _ _
      _ = q ≫ r := by rw [hr]
      _ = I.blowUpπ := hqr
  have hle : I.blowUpπ ⁻¹ᵁ V ≤ (q ≫ a) ⁻¹ᵁ (p ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, hq]
  refine ⟨I, hI0, hIfin, hIV, hIiso, q ≫ a, hq,
    (q ≫ a).resLE (p ⁻¹ᵁ V) (I.blowUpπ ⁻¹ᵁ V) hle,
    ⟨Scheme.Hom.resLE_comp_ι _ _, ?_⟩, ?_⟩
  · rw [IsIso.eq_comp_inv, ← cancel_mono V.ι, Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hq]
  · rintro r ⟨hr, -⟩
    rw [← cancel_mono (p ⁻¹ᵁ V).ι, hr, Scheme.Hom.resLE_comp_ι]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction
