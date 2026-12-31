module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.FiniteType
public import Mathlib.AlgebraicGeometry.Birational.Birational

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import Hironaka.Resolution.Algebraic.Kol07.IsoRestrict

public section

open AlgebraicGeometry CategoryTheory

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.chain_geometry"]
theorem chain_geometry
    (X Xprime : Scheme)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sXprime : Xprime ⟶ Spec (CommRingCat.of ℂ))
    (hXintegral : IsIntegral X)
    (hXseparated : Scheme.IsSeparated X)
    (hXfinite : FiniteType sX)
    (hXsmooth : Smooth sX)
    (hXproper : IsProper sX)
    (hXprimeintegral : IsIntegral Xprime)
    (hXprimeseparated : Scheme.IsSeparated Xprime)
    (hXprimefinite : FiniteType sXprime)
    (hXprimesmooth : Smooth sXprime)
    (g : Xprime ⟶ X)
    (hg : sXprime = g ≫ sX)
    (V : X.Opens)
    (c : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
      X Xprime sX sXprime hXintegral hXseparated hXfinite hXsmooth
      hXprimeintegral hXprimeseparated hXprimefinite hXprimesmooth g hg V) :
    IsProper sXprime ∧
      (∀ j : Fin (c.length + 1),
        IsProper (c.structureMap j) ∧
          IsGrothendieckProjective (c.composite j) ∧
          ∃ ρ : (c.vertex j).PartialIso X,
            ρ.IsOver (c.structureMap j) sX ∧
              ρ.toRationalMap = (c.composite j).toRationalMap ∧
              (c.composite j) ⁻¹ᵁ V ≤ ρ.source ∧
              (V : Set X) ≤ ρ.target ∧
              (∀ (h_source : (c.composite j ⁻¹ᵁ V) ≤ ρ.source),
                (c.composite j ⁻¹ᵁ V).ι ≫ c.composite j =
                  (c.vertex j).homOfLE h_source ≫ ρ.iso.hom ≫ ρ.target.ι) ∧
              IsIso (c.composite j ∣_ V)) ∧
      IsGrothendieckProjective g ∧
      ∃ ρ : Xprime.PartialIso X,
        ρ.IsOver sXprime sX ∧
          ρ.toRationalMap = g.toRationalMap ∧
          g ⁻¹ᵁ V ≤ ρ.source ∧
          (V : Set X) ≤ ρ.target ∧
          (∀ (h_source : (g ⁻¹ᵁ V) ≤ ρ.source),
            (g ⁻¹ᵁ V).ι ≫ g = Xprime.homOfLE h_source ≫ ρ.iso.hom ≫ ρ.target.ι) ∧
          IsIso (g ∣_ V) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have : IsNoetherian X := ⟨⟩
  have over (j : Fin (c.length + 1)) : c.composite j ≫ sX = c.structureMap j := by
    induction j using Fin.induction with
    | zero =>
      have atStart {Y : Scheme} (e : Y = X) (sY : Y ⟶ Spec (CommRingCat.of ℂ))
          (hs : e ▸ sY = sX) : (e.symm ▸ 𝟙 X : Y ⟶ X) ≫ sX = sY := by
        cases e
        simpa using hs.symm
      rw [c.composite_start]
      exact atStart c.start _ c.start_structure
    | succ j ih => rw [c.composite_step, c.step_over, Category.assoc, ih]
  -- Keep agreement on the entire source of each partial isomorphism during induction.
  let Geometry (Y : Scheme) (s : Y ⟶ Spec (CommRingCat.of ℂ)) (p : Y ⟶ X) : Prop :=
    IsProper s ∧ IsGrothendieckProjective p ∧
      ∃ ρ : Y.PartialIso X,
        ρ.iso.hom ≫ ρ.target.ι = ρ.source.ι ≫ p ∧
          p ⁻¹ᵁ V ≤ ρ.source ∧ V ≤ ρ.target ∧ IsIso (p ∣_ V)
  have geometry (j : Fin (c.length + 1)) :
      Geometry (c.vertex j) (c.structureMap j) (c.composite j) := by
    induction j using Fin.induction with
    | zero =>
      have atStart {Y : Scheme} (e : Y = X) (sY : Y ⟶ Spec (CommRingCat.of ℂ))
          (hs : e ▸ sY = sX) : Geometry Y sY (e.symm ▸ 𝟙 X) := by
        cases e
        change sY = sX at hs
        change Geometry X sY (𝟙 X)
        subst sY
        refine ⟨hXproper, «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».1
          (Iso.refl X), Scheme.PartialIso.refl X, ?_, le_top, le_top, ?_⟩
        · change 𝟙 _ ≫ (⊤ : X.Opens).ι = (⊤ : X.Opens).ι ≫ 𝟙 X
          simp only [Category.id_comp, Category.comp_id]
        · rw [morphismRestrict_id]
          exact (Iso.refl _).isIso_hom
      rw [c.composite_start]
      exact atStart c.start _ c.start_structure
    | succ j ih =>
      let a := c.step j
      let p := c.composite j.castSucc
      let I := c.center j
      let sY := c.structureMap j.castSucc
      let sZ := c.structureMap j.succ
      obtain ⟨hProper, hProjective, ρ, hρ, hSource, hTarget, hRestrict⟩ := ih
      let : (c.vertex j.castSucc).Over (Spec (CommRingCat.of ℂ)) := ⟨sY⟩
      let : (c.vertex j.succ).Over (Spec (CommRingCat.of ℂ)) := ⟨sZ⟩
      let : a.IsOver (Spec (CommRingCat.of ℂ)) := ⟨(c.step_over j).symm⟩
      have := c.vertex_integral j.castSucc
      have := c.vertex_integral j.succ
      have : IsProper (c.vertex j.castSucc ↘ Spec (CommRingCat.of ℂ)) := hProper
      have : Smooth (c.vertex j.castSucc ↘ Spec (CommRingCat.of ℂ)) :=
        c.vertex_smooth j.castSucc
      have : Smooth (I.subschemeι ≫ c.vertex j.castSucc ↘ Spec (CommRingCat.of ℂ)) :=
        c.center_smooth j
      obtain ⟨e, he⟩ := c.blowup_iso j
      have hBlowup : IsBlowUp I a := by
        have hCanonical := Scheme.IdealSheafData.blowUp.isBlowUp I
        change e.hom ≫ I.blowUpπ = a at he
        rw [← he]
        refine ⟨?_, ?_⟩
        · rw [Scheme.IdealSheafData.comap_comp]
          exact Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion e.hom
            hCanonical.admissible
        · intro T f hf
          obtain ⟨l, hl, hUnique⟩ := hCanonical.existsUnique_lift f hf
          refine ⟨l ≫ e.inv, by simpa using hl, fun l' hl' => ?_⟩
          have heq := hUnique (l' ≫ e.hom) (by simpa [Category.assoc] using hl')
          simpa using congrArg (fun m => m ≫ e.inv) heq
      obtain ⟨_, _, _, _, hProperZ, _, hProjectiveA, hComplIso, _, τ, hτOver, hτRat,
        hτSource, hτTarget, _⟩ := (blowup_steps (c.vertex j.castSucc) I (c.center_nonzero j)).1
          a hBlowup
      have hτ : τ.iso.hom ≫ τ.target.ι = τ.source.ι ≫ a := by
        let : τ.toPartialMap.IsOver sZ sY := ⟨hτOver⟩
        exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated sZ sY
          (c.step_over j).symm).mp (Scheme.PartialMap.toRationalMap_eq_iff.mp hτRat)
      have hAvoid : p ⁻¹ᵁ V ≤ I.support.compl := by
        have hDisjoint := c.centers_avoid_open j
        change Disjoint (Set.range I.subschemeι) (p ⁻¹ᵁ V : Set (c.vertex j.castSucc))
          at hDisjoint
        rw [Scheme.IdealSheafData.range_subschemeι] at hDisjoint
        exact fun _ hx hCenter => Set.disjoint_left.mp hDisjoint hCenter hx
      have hStepRestrict : IsIso (a ∣_ p ⁻¹ᵁ V) :=
        Hironaka.Sequence.isIso_restrict_of_le a hAvoid
      let σ := τ.trans ρ
      have hτOverMaps : τ.IsOver (a ≫ p) p := by
        rw [Scheme.PartialIso.IsOver, ← Category.assoc, hτ, Category.assoc]
      have hρOverMaps : ρ.IsOver p (𝟙 X) := by
        simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using hρ
      have hσ : σ.iso.hom ≫ σ.target.ι = σ.source.ι ≫ (a ≫ p) := by
        simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using hτOverMaps.trans hρOverMaps
      have hσSource : (a ≫ p) ⁻¹ᵁ V ≤ σ.source := by
        change a ⁻¹ᵁ (p ⁻¹ᵁ V) ≤ τ.source.ι ''ᵁ
          (τ.iso.inv ''ᵁ (τ.target.ι ⁻¹ᵁ (τ.target ⊓ ρ.source)))
        rw [Scheme.Hom.inv_image, ← Scheme.Hom.comp_preimage τ.iso.hom τ.target.ι, hτ,
          Scheme.Hom.comp_preimage τ.source.ι a,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        refine le_inf ?_ (a.preimage_mono (le_inf ?_ hSource))
        · rw [hτSource]
          exact a.preimage_mono hAvoid
        · exact hAvoid.trans_eq hτTarget.symm
      have hσTarget : V ≤ σ.target := by
        change V ≤ ρ.target.ι ''ᵁ (ρ.iso.hom ''ᵁ (ρ.source.ι ⁻¹ᵁ (τ.target ⊓ ρ.source)))
        have hImage : ρ.target.ι ''ᵁ (ρ.iso.hom ''ᵁ (ρ.source.ι ⁻¹ᵁ (p ⁻¹ᵁ V))) = V := by
          rw [← Scheme.Hom.comp_image, ← Scheme.Hom.comp_preimage, ← hρ,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_comp_of_isIso,
            Scheme.Opens.opensRange_ι, inf_eq_right.mpr hTarget]
        exact hImage.ge.trans (ρ.target.ι.image_mono (ρ.iso.hom.image_mono
          (ρ.source.ι.preimage_mono (le_inf (hAvoid.trans_eq hτTarget.symm) hSource))))
      rw [c.composite_step]
      refine ⟨hProperZ, ?_, σ, hσ, hσSource, hσTarget, ?_⟩
      · exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 a p
      · rw [morphismRestrict_comp]
        exact IsIso.comp_isIso' hStepRestrict hRestrict
  let Conclusion (Y : Scheme) (s : Y ⟶ Spec (CommRingCat.of ℂ)) (p : Y ⟶ X) : Prop :=
    IsProper s ∧ IsGrothendieckProjective p ∧
      ∃ ρ : Y.PartialIso X, ρ.IsOver s sX ∧ ρ.toRationalMap = p.toRationalMap ∧
        p ⁻¹ᵁ V ≤ ρ.source ∧ (V : Set X) ≤ ρ.target ∧
        (∀ (h_source : p ⁻¹ᵁ V ≤ ρ.source),
          (p ⁻¹ᵁ V).ι ≫ p = Y.homOfLE h_source ≫ ρ.iso.hom ≫ ρ.target.ι) ∧
        IsIso (p ∣_ V)
  have vertices (j : Fin (c.length + 1)) :
      Conclusion (c.vertex j) (c.structureMap j) (c.composite j) := by
    obtain ⟨hp, hproj, ρ, hρ, hSource, hTarget, hIso⟩ := geometry j
    refine ⟨hp, hproj, ρ, ?_, ?_, hSource, hTarget, ?_, hIso⟩
    · rw [Scheme.PartialIso.IsOver, ← Category.assoc, hρ, Category.assoc, over j]
    · apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
      refine ⟨ρ.source, ρ.dense_source, le_rfl, le_top, ?_⟩
      simpa [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap,
        Scheme.Hom.toPartialMap] using hρ
    · intro h_source
      rw [hρ, Scheme.homOfLE_ι_assoc]
  have transport {A B : Scheme} (e : A = B) (s : A ⟶ Spec (CommRingCat.of ℂ)) (p : A ⟶ X) :
      Conclusion A s p → Conclusion B (e ▸ s) (e ▸ p) := by
    cases e
    exact id
  have last := transport c.finish _ _ (vertices (Fin.last c.length))
  rw [c.finish_structure, c.composite_finish] at last
  exact ⟨last.1, vertices, last.2⟩

end
