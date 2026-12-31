module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.Defs
public import Hironaka.Scheme.BlowUp.ProductCenter
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Basic.Complex.Basic

/-!
Transport of the four canonical blow-up properties to any blow-up with the same centre.
The projectivity predicate is Hironaka's actual finite-type quasi-coherent projective-bundle
factorization. The birational witness uses Mathlib's partial isomorphisms, including its
inverse, over the specified complex structure maps and on the exact centre complement.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_inherits"]
theorem blowup_inherits
    {Y W : Scheme} [Y.Over (Spec (CommRingCat.of ℂ))]
    [W.Over (Spec (CommRingCat.of ℂ))]
    [AlgebraicGeometry.IsIntegral Y]
    [IsProper (Y ↘ Spec (CommRingCat.of ℂ))]
    [Smooth (Y ↘ Spec (CommRingCat.of ℂ))]
    (Z : Y.IdealSheafData) [Smooth (Z.subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ))]
    (hZ : Z ≠ ⊥) (f : W ⟶ Y) [f.IsOver (Spec (CommRingCat.of ℂ))]
    (hf : IsBlowUp Z f)
    (hcanonical :
      AlgebraicGeometry.IsIntegral Z.blowUp ∧
      IsSeparated (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      FiniteType (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      IsProper (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      Smooth (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      IsGrothendieckProjective Z.blowUpπ ∧
      IsIso (Z.blowUpπ ∣_ Z.support.compl) ∧
      ∃ ψ : Z.blowUp.PartialIso Y,
        ψ.IsOver (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ))
          (Y ↘ Spec (CommRingCat.of ℂ)) ∧
        ψ.toRationalMap = Z.blowUpπ.toRationalMap ∧
        Z.blowUpπ ⁻¹ᵁ Z.support.compl ≤ ψ.source ∧
        ψ.target.ι ''ᵁ (ψ.iso.hom ''ᵁ
          (ψ.source.ι ⁻¹ᵁ (Z.blowUpπ ⁻¹ᵁ Z.support.compl))) = Z.support.compl ∧
        Z.support.compl ≤ ψ.symm.source ∧
        ψ.symm.IsOver (Y ↘ Spec (CommRingCat.of ℂ))
          (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ))) :
    AlgebraicGeometry.IsIntegral W ∧ W.IsSeparated ∧ IsSeparated (W ↘ Spec (CommRingCat.of ℂ)) ∧
    FiniteType (W ↘ Spec (CommRingCat.of ℂ)) ∧
    IsProper (W ↘ Spec (CommRingCat.of ℂ)) ∧ Smooth (W ↘ Spec (CommRingCat.of ℂ)) ∧
    IsGrothendieckProjective f ∧ IsIso (f ∣_ Z.support.compl) ∧
    f.toRationalMap.IsOver (W ↘ Spec (CommRingCat.of ℂ)) (Y ↘ Spec (CommRingCat.of ℂ)) ∧
    ∃ ρ : W.PartialIso Y,
      ρ.IsOver (W ↘ Spec (CommRingCat.of ℂ)) (Y ↘ Spec (CommRingCat.of ℂ)) ∧
      ρ.toRationalMap = f.toRationalMap ∧
      ρ.source = f ⁻¹ᵁ Z.support.compl ∧ ρ.target = Z.support.compl ∧
      ρ.target.ι ''ᵁ (ρ.iso.hom ''ᵁ (ρ.source.ι ⁻¹ᵁ (f ⁻¹ᵁ Z.support.compl))) =
        Z.support.compl ∧
      ρ.symm.IsOver (Y ↘ Spec (CommRingCat.of ℂ)) (W ↘ Spec (CommRingCat.of ℂ)) ∧
      ρ.symm.toRationalMap.IsOver (Y ↘ Spec (CommRingCat.of ℂ)) (W ↘ Spec (CommRingCat.of ℂ)) ∧
      ρ.symm.source = Z.support.compl ∧ ρ.symm.target = f ⁻¹ᵁ Z.support.compl := by
  classical
  obtain ⟨hBI, hBS, hBFT, hBP, hBSm, _hP, hR, _hBir⟩ := hcanonical
  let := hBI
  let := hBS
  let := hBFT
  let := hBP
  let := hBSm
  have : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (CommRingCat.of ℂ))
  have hP : IsGrothendieckProjective Z.blowUpπ :=
    Scheme.IdealSheafData.isProjective_blowUpπ Z
  let := hP
  let := hR
  have hnative : IsBlowUp Z Z.blowUpπ :=
    Scheme.IdealSheafData.blowUp.isBlowUp Z
  obtain ⟨e, he, _⟩ := hf.exists_iso hnative
  have hWI : AlgebraicGeometry.IsIntegral W := IsIntegral.of_isIso e.inv
  let := hWI
  have hs : e.hom ≫ (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) =
      W ↘ Spec (CommRingCat.of ℂ) := by
    rw [← Category.assoc, he]
    exact HomIsOver.comp_over (f := f)
  have hWS : IsSeparated (W ↘ Spec (CommRingCat.of ℂ)) := by
    rw [← hs]
    infer_instance
  have hWsep : W.IsSeparated := by
    let := hWS
    constructor
    rw [← Limits.terminal.comp_from (W ↘ Spec (CommRingCat.of ℂ))]
    infer_instance
  have hWFT : FiniteType (W ↘ Spec (CommRingCat.of ℂ)) := by
    rw [← hs]
    exact { toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  have hWP : IsProper (W ↘ Spec (CommRingCat.of ℂ)) := by
    rw [← hs]
    infer_instance
  have hWSm : Smooth (W ↘ Spec (CommRingCat.of ℂ)) := by
    rw [← hs]
    infer_instance
  have hFP : IsGrothendieckProjective f := by
    rw [← he]
    exact IsGrothendieckProjective.isIso_comp e.hom Z.blowUpπ
  have hFR : IsIso (f ∣_ Z.support.compl) := by
    have hER : IsIso (e.hom ∣_ (Z.blowUpπ ⁻¹ᵁ Z.support.compl)) := inferInstance
    rw [← he, morphismRestrict_comp]
    exact IsIso.comp_isIso' hER hR
  let := hFR
  have hU : (Z.support.compl : Set Y).Nonempty := by
    by_contra h
    have htop : Z.support = ⊤ := by
      simpa using (Set.not_nonempty_iff_eq_empty.mp h)
    exact hZ (Scheme.IdealSheafData.support_eq_top_iff.mp htop)
  have hUd : Dense (Z.support.compl : Set Y) := Z.support.compl.2.dense hU
  have hVd : Dense ((f ⁻¹ᵁ Z.support.compl) : Set W) := by
    have hVne : ((f ⁻¹ᵁ Z.support.compl) : Set W).Nonempty := by
      obtain ⟨y, hy⟩ := hU
      obtain ⟨x, _⟩ := (f ∣_ Z.support.compl).surjective ⟨y, hy⟩
      exact ⟨x.1, x.2⟩
    exact (f ⁻¹ᵁ Z.support.compl).2.dense hVne
  let ρ : W.PartialIso Y :=
    { source := f ⁻¹ᵁ Z.support.compl
      dense_source := hVd
      target := Z.support.compl
      dense_target := hUd
      iso := asIso (f ∣_ Z.support.compl) }
  have hρ : ρ.IsOver (W ↘ Spec (CommRingCat.of ℂ))
      (Y ↘ Spec (CommRingCat.of ℂ)) := by
    change (f ∣_ Z.support.compl) ≫ (Scheme.Opens.ι Z.support.compl) ≫
      (Y ↘ Spec (CommRingCat.of ℂ)) = _
    rw [morphismRestrict_ι_assoc, HomIsOver.comp_over]
  have hρeq : ρ.toRationalMap = f.toRationalMap := by
    apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
    refine ⟨f ⁻¹ᵁ Z.support.compl, hVd, le_rfl, le_top, ?_⟩
    simp [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap, ρ,
      Scheme.Hom.toPartialMap, morphismRestrict_ι]
  have hρinv : ρ.symm.IsOver (Y ↘ Spec (CommRingCat.of ℂ))
      (W ↘ Spec (CommRingCat.of ℂ)) := hρ.symm
  let : f.toPartialMap.IsOver (W ↘ Spec (CommRingCat.of ℂ)) (Y ↘ Spec (CommRingCat.of ℂ)) :=
    f.isOver_toPartialMap (HomIsOver.comp_over (f := f))
  let : ρ.symm.toPartialMap.IsOver (Y ↘ Spec (CommRingCat.of ℂ)) (W ↘ Spec (CommRingCat.of ℂ)) := ⟨hρinv⟩
  refine ⟨hWI, hWsep, hWS, hWFT, hWP, hWSm, hFP, hFR, inferInstance, ρ, hρ, hρeq,
    rfl, rfl, ?_, hρinv, inferInstance, rfl, rfl⟩
  change (Scheme.Opens.ι Z.support.compl) ''ᵁ ((f ∣_ Z.support.compl) ''ᵁ
    ((f ⁻¹ᵁ Z.support.compl).ι ⁻¹ᵁ (f ⁻¹ᵁ Z.support.compl))) = Z.support.compl
  simp [Scheme.Hom.opensRange_of_isIso]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps
