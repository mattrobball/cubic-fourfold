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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal
import Hironaka.Scheme.Snc.SpreadSnc
import Hironaka.Resolution.Algebraic.Hir64.OpenPieceTransport
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction

/-- Proof of `projective_birational_ideal_presentation`: a projective birational morphism
is dominated by a blow-up along a nonzero finite-type ideal that is the unit ideal on the
prescribed isomorphism locus. This is Stacks Project Lemma 38.31.4 (Tag 081T) applied to
the maximal isomorphism locus, transported to Hironaka's blow-up. -/
theorem projective_birational_ideal_presentation_proof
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
      ∃ q : I.blowUp ⟶ Y, q ≫ r = I.blowUpπ := by
  classical
  haveI := hXintegral
  haveI := hXseparated
  haveI := hXfinite
  haveI := hYintegral
  haveI := hYseparated
  haveI := hYfinite
  haveI : IsLocallyNoetherian X := Scheme.Hom.isLocallyNoetherian_of_field sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : AlgebraicGeometry.IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  haveI : IsGrothendieckProjective r := hprojective
  haveI : IsProper r := AlgebraicGeometry.IsGrothendieckProjective.isProper r
  obtain ⟨f, hfOver, hfEq⟩ := hbirational
  -- `r` is an isomorphism over the target open of `f`.
  have hpiso : IsIso (r ∣_ f.target) := by
    haveI : f.toPartialMap.IsOver sY sX := ⟨by
      simp only [Scheme.PartialIso.toPartialMap_hom, Scheme.PartialIso.toPartialMap_domain,
        Category.assoc]
      exact hfOver⟩
    have hequiv : f.toPartialMap.equiv r.toPartialMap :=
      Scheme.PartialMap.toRationalMap_eq_iff.mp hfEq.symm
    have hhom : f.toPartialMap.hom = f.toPartialMap.domain.ι ≫ r :=
      (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated sY sX hr.symm).mp hequiv
    simp only [Scheme.PartialIso.toPartialMap_hom] at hhom
    have hhom' : f.iso.hom ≫ f.target.ι = f.source.ι ≫ r := hhom
    have hmem : ∀ x : f.source, r x.1 ∈ f.target := by
      intro x
      have h : (f.source.ι ≫ r) x = (f.iso.hom ≫ f.target.ι) x := by rw [← hhom']
      change (f.source.ι ≫ r) x ∈ f.target
      rw [h]
      exact (f.iso.hom x).2
    have hrange : Set.range (f.iso.inv ≫ f.source.ι) ⊆ Set.range (r ⁻¹ᵁ f.target).ι := by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨(f.iso.inv w).1, hmem (f.iso.inv w)⟩, rfl⟩
    let q : f.target.toScheme ⟶ (r ⁻¹ᵁ f.target).toScheme :=
      IsOpenImmersion.lift (r ⁻¹ᵁ f.target).ι (f.iso.inv ≫ f.source.ι) hrange
    have hqι : q ≫ (r ⁻¹ᵁ f.target).ι = f.iso.inv ≫ f.source.ι :=
      IsOpenImmersion.lift_fac _ _ _
    have hinv_hom : q ≫ (r ∣_ f.target) = 𝟙 f.target.toScheme := by
      rw [← cancel_mono f.target.ι]
      calc (q ≫ (r ∣_ f.target)) ≫ f.target.ι
          = q ≫ ((r ∣_ f.target) ≫ f.target.ι) := Category.assoc _ _ _
        _ = q ≫ ((r ⁻¹ᵁ f.target).ι ≫ r) := by rw [morphismRestrict_ι]
        _ = (q ≫ (r ⁻¹ᵁ f.target).ι) ≫ r := (Category.assoc _ _ _).symm
        _ = (f.iso.inv ≫ f.source.ι) ≫ r := by rw [hqι]
        _ = f.iso.inv ≫ (f.source.ι ≫ r) := Category.assoc _ _ _
        _ = f.iso.inv ≫ (f.iso.hom ≫ f.target.ι) := by rw [← hhom']
        _ = (f.iso.inv ≫ f.iso.hom) ≫ f.target.ι := (Category.assoc _ _ _).symm
        _ = f.target.ι := by rw [f.iso.inv_hom_id, Category.id_comp]
        _ = (𝟙 f.target.toScheme) ≫ f.target.ι := (Category.id_comp _).symm
    have hom_inv : (r ∣_ f.target) ≫ q = 𝟙 (r ⁻¹ᵁ f.target).toScheme := by
      rw [← cancel_mono (r ⁻¹ᵁ f.target).ι]
      have hstep : ((r ∣_ f.target) ≫ q) ≫ (r ⁻¹ᵁ f.target).ι
          = (r ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι := by
        rw [Category.assoc, hqι]
      rw [hstep]
      set U' : (r ⁻¹ᵁ f.target).toScheme.Opens := (r ⁻¹ᵁ f.target).ι ⁻¹ᵁ f.source with hU'
      have hIrrY : IrreducibleSpace Y := inferInstance
      have hηspec : IsGenericPoint (genericPoint Y) (Set.univ : Set Y) :=
        @genericPoint_spec Y inferInstance inferInstance hIrrY
      have hη : genericPoint Y ∈ f.source :=
        (hηspec.mem_open_set_iff f.source.isOpen).mpr (by simpa using f.dense_source.nonempty)
      have hU'ne : (U' : Set (r ⁻¹ᵁ f.target).toScheme).Nonempty :=
        ⟨⟨genericPoint Y, hmem ⟨genericPoint Y, hη⟩⟩, hη⟩
      haveI : Nonempty (r ⁻¹ᵁ f.target).toScheme :=
        ⟨⟨genericPoint Y, hmem ⟨genericPoint Y, hη⟩⟩⟩
      haveI : AlgebraicGeometry.IsIntegral (r ⁻¹ᵁ f.target).toScheme :=
        (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
          ⟨inferInstance, inferInstance⟩
      have hU'dense : Dense (U' : Set (r ⁻¹ᵁ f.target).toScheme) := U'.2.dense hU'ne
      haveI : IsDominant U'.ι := Opens.isDominant_ι hU'dense
      have hhomS : (f.source.ι ≫ r) ≫ sX = (f.iso.hom ≫ f.target.ι) ≫ sX := by
        rw [hhom']
      have hover : ((r ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι) ≫ sY
          = (r ⁻¹ᵁ f.target).ι ≫ sY := by
        simp only [Category.assoc, hr]
        rw [← Category.assoc f.source.ι r sX, ← hhom']
        simp only [Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι_assoc]
      have hU'eq : U'.ι ≫ ((r ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι)
          = U'.ι ≫ (r ⁻¹ᵁ f.target).ι := by
        have hrange' : Set.range (U'.ι ≫ (r ⁻¹ᵁ f.target).ι)
            ⊆ Set.range f.source.ι := by
          rintro _ ⟨u, rfl⟩
          exact ⟨⟨(U'.ι u).1, u.2⟩, rfl⟩
        let r' : U'.toScheme ⟶ f.source.toScheme :=
          IsOpenImmersion.lift f.source.ι (U'.ι ≫ (r ⁻¹ᵁ f.target).ι) hrange'
        have hrι : r' ≫ f.source.ι = U'.ι ≫ (r ⁻¹ᵁ f.target).ι :=
          IsOpenImmersion.lift_fac _ _ _
        have hφU : U'.ι ≫ (r ∣_ f.target) = r' ≫ f.iso.hom := by
          rw [← cancel_mono f.target.ι]
          calc (U'.ι ≫ (r ∣_ f.target)) ≫ f.target.ι
              = U'.ι ≫ ((r ⁻¹ᵁ f.target).ι ≫ r) := by
                rw [Category.assoc, morphismRestrict_ι]
            _ = (U'.ι ≫ (r ⁻¹ᵁ f.target).ι) ≫ r := (Category.assoc _ _ _).symm
            _ = (r' ≫ f.source.ι) ≫ r := by rw [hrι]
            _ = r' ≫ (f.source.ι ≫ r) := Category.assoc _ _ _
            _ = r' ≫ (f.iso.hom ≫ f.target.ι) := by rw [← hhom']
            _ = (r' ≫ f.iso.hom) ≫ f.target.ι := (Category.assoc _ _ _).symm
        calc U'.ι ≫ ((r ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι)
            = (r' ≫ f.iso.hom) ≫ f.iso.inv ≫ f.source.ι := by
              simp only [← Category.assoc, hφU]
          _ = r' ≫ f.source.ι := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
          _ = U'.ι ≫ (r ⁻¹ᵁ f.target).ι := hrι
      have hOd : AlgebraicGeometry.IsReduced (r ⁻¹ᵁ f.target).toScheme := by infer_instance
      have hmain := ext_of_isDominant_of_isSeparated sY hover U'.ι hU'eq
      rw [hmain]
      simp
    exact ⟨q, hom_inv, hinv_hom⟩
  -- The maximal open over which `r` is an isomorphism is dense and contains `V`.
  set Umax : X.Opens := sSup {V : X.Opens | IsIso (r ∣_ V)} with hUmaxdef
  obtain ⟨-, hUmaxiso, hUmaxmax⟩ := HodgeAtoms.maximal_isomorphism_locus r
  haveI : IsIso (r ∣_ Umax) := hUmaxiso
  have hUmaxdense : Dense (Umax : Set X) :=
    f.dense_target.mono (fun x hx => hUmaxmax f.target hpiso hx)
  have hVle : V ≤ Umax := hUmaxmax V hV
  -- Stacks 081T: a `Umax`-admissible blowup dominates `r`.
  obtain ⟨X', b, ⟨I, _hIfp, hdisj, e, he⟩, h, hh⟩ :=
    Stacks.ResolutionOfSurfaces.exists_isAdmissibleBlowup_dominating_of_isNoetherian r Umax
  -- Transport the admissible blowup to Hironaka's blowup along `I`.
  have hinv : (I.comap I.blowUpπ).IsInvertible :=
    (Scheme.IdealSheafData.blowUp.isBlowUp I).admissible
  have hcartier : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap I.blowUpπ) :=
    (Stacks.CartierAffineLocalConverse.isEffectiveCartierDivisor_iff_nonZeroDivisor _).mpr hinv
  obtain ⟨j, hj⟩ :=
    Stacks.Blowup.exists_hom_blowUp_of_isEffectiveCartierDivisor_reesData I I.blowUpπ hcartier
  have hq : (j ≫ e.inv ≫ h) ≫ r = I.blowUpπ := by
    show (j ≫ e.inv ≫ h) ≫ r = I.blowUpπ
    rw [Category.assoc, Category.assoc, hh, ← he, e.inv_hom_id_assoc, hj]
  have hdisjV : Disjoint (V : Set X) (I.support : Set X) :=
    Disjoint.mono_left (fun x hx => hVle hx) hdisj
  have hcomapV : I.comap V.ι = ⊤ := AlgebraicGeometry.comap_eq_top_of_disjoint I V hdisjV
  have hisoV : IsIso (I.blowUpπ ∣_ V) :=
    Hironaka.Sequence.isIso_blowUpπ_restrict_of_comap_eq_top I V hcomapV
  have hfin : SheafOfModules.IsFiniteType I.toModules := (finite_type_ideal I).2.1
  have hI0 : I ≠ 0 := by
    intro h0
    have hIrrX : IrreducibleSpace X := inferInstance
    have hηspecX : IsGenericPoint (genericPoint X) (Set.univ : Set X) :=
      @genericPoint_spec X inferInstance inferInstance hIrrX
    have hηU : genericPoint X ∈ Umax :=
      (hηspecX.mem_open_set_iff Umax.isOpen).mpr (by simpa using hUmaxdense.nonempty)
    have hηsupp : genericPoint X ∈ (I.support : Set X) := by
      have hsupp : I.support = ⊤ :=
        Scheme.IdealSheafData.support_eq_top_iff.mpr h0
      rw [hsupp]
      exact Set.mem_univ _
    exact Set.disjoint_left.mp hdisj hηU hηsupp
  exact ⟨I, hI0, hfin, hcomapV, hisoV, j ≫ e.inv ≫ h, hq⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction
