module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Hironaka.Scheme.FiniteType
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.elimination_of_indeterminacy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.chain_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_of_composite
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Birational.RationalMap.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction"]
theorem projective_reduction
    (X₁ X₂ : Scheme)
    (s₁ : X₁ ⟶ Spec (CommRingCat.of ℂ))
    (s₂ : X₂ ⟶ Spec (CommRingCat.of ℂ))
    (h₁integral : IsIntegral X₁)
    (h₁separated : Scheme.IsSeparated X₁)
    (h₁finite : FiniteType s₁)
    (h₁smooth : Smooth s₁)
    (h₁proper : IsProper s₁)
    (h₂integral : IsIntegral X₂)
    (h₂separated : Scheme.IsSeparated X₂)
    (h₂finite : FiniteType s₂)
    (h₂smooth : Smooth s₂)
    (h₂proper : IsProper s₂)
    (f : X₁.PartialIso X₂)
    (hf : f.IsOver s₁ s₂)
    (U : X₁.Opens)
    (hU : U ≤ f.source) :
    let V : X₂.Opens :=
      f.target.ι ''ᵁ f.iso.hom ''ᵁ f.source.ι ⁻¹ᵁ U
    ∃ (X₁' X₂' : Scheme)
      (s₁' : X₁' ⟶ Spec (CommRingCat.of ℂ))
      (s₂' : X₂' ⟶ Spec (CommRingCat.of ℂ))
      (h₁'integral : IsIntegral X₁')
      (h₁'separated : Scheme.IsSeparated X₁')
      (h₁'finite : FiniteType s₁')
      (h₁'smooth : Smooth s₁')
      (h₁'proper : IsProper s₁')
      (h₂'integral : IsIntegral X₂')
      (h₂'separated : Scheme.IsSeparated X₂')
      (h₂'finite : FiniteType s₂')
      (h₂'smooth : Smooth s₂')
      (h₂'proper : IsProper s₂')
      (g₁ : X₁' ⟶ X₁) (g₂ : X₂' ⟶ X₂)
      (hg₁ : s₁' = g₁ ≫ s₁) (hg₂ : s₂' = g₂ ≫ s₂),
      Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
        X₁ X₁' s₁ s₁' h₁integral h₁separated h₁finite h₁smooth
        h₁'integral h₁'separated h₁'finite h₁'smooth g₁ hg₁ U) ∧
      Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
        X₂ X₂' s₂ s₂' h₂integral h₂separated h₂finite h₂smooth
        h₂'integral h₂'separated h₂'finite h₂'smooth g₂ hg₂ V) ∧
      ∃ (φ' : X₁' ⟶ X₂'),
        s₁' = φ' ≫ s₂' ∧
        IsGrothendieckProjective φ' ∧
        ∃ (ψ : X₁'.PartialIso X₂'),
          ψ.IsOver s₁' s₂' ∧ ψ.toRationalMap = φ'.toRationalMap ∧
          ∃ (hdom₁ : g₁.toRationalMap.IsDominant)
            (hdomφ : φ'.toRationalMap.IsDominant),
            @Scheme.RationalMap.comp X₁' X₂' X₂
                (@AlgebraicGeometry.irreducibleSpace_of_isIntegral X₁'
                  h₁'integral).toPreirreducibleSpace h₂'integral.nonempty
                φ'.toRationalMap hdomφ g₂.toRationalMap =
              @Scheme.RationalMap.comp X₁' X₁ X₂
                (@AlgebraicGeometry.irreducibleSpace_of_isIntegral X₁'
                  h₁'integral).toPreirreducibleSpace h₁integral.nonempty
                g₁.toRationalMap hdom₁ f.toRationalMap ∧
            ∃ hpreimage : φ' ⁻¹ᵁ (g₂ ⁻¹ᵁ V) = g₁ ⁻¹ᵁ U,
              IsIso (φ'.resLE (g₂ ⁻¹ᵁ V) (g₁ ⁻¹ᵁ U) hpreimage.ge) := by
  classical
  let V := f.target.ι ''ᵁ f.iso.hom ''ᵁ f.source.ι ⁻¹ᵁ U
  have hV : V ≤ f.target := f.target.ι_image_le _
  have hUimage : U = f.symm.target.ι ''ᵁ f.symm.iso.hom ''ᵁ f.symm.source.ι ⁻¹ᵁ V := by
    change U = f.source.ι ''ᵁ f.iso.inv ''ᵁ f.target.ι ⁻¹ᵁ
      (f.target.ι ''ᵁ f.iso.hom ''ᵁ f.source.ι ⁻¹ᵁ U)
    rw [Scheme.Hom.preimage_image_eq, Scheme.Hom.inv_image, Scheme.Hom.preimage_image_eq,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hU]
  -- First resolve the inverse of the given map.
  obtain ⟨X₂', s₂', h₂'int, h₂'sep, h₂'ft, h₂'sm, g₂, hg₂, h,
      h₂'pr, chain₂, hh, hproper, hdom₂, heq₂, F, hFover, hFrat,
      htarget, hsource, _, hpre₂, _, _⟩ :=
    projective_reduction.elimination_of_indeterminacy X₂ X₁ s₂ s₁
      h₂integral h₂separated h₂finite h₂smooth h₂proper
      h₁integral h₁separated h₁finite h₁smooth h₁proper f.symm hf.symm V hV U hUimage
  have : F.toPartialMap.IsOver s₂' s₁ :=
    ⟨(Category.assoc F.iso.hom F.target.ι s₁).trans hFover⟩
  have hFs : F.iso.hom ≫ F.target.ι = F.source.ι ≫ h :=
    (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated s₂' s₁
      (f := F.toPartialMap) hh.symm).1 (Scheme.PartialMap.toRationalMap_eq_iff.1 hFrat)
  have hmarked : g₂ ⁻¹ᵁ V = F.symm.target.ι ''ᵁ F.symm.iso.hom ''ᵁ F.symm.source.ι ⁻¹ᵁ U := by
    change g₂ ⁻¹ᵁ V = F.source.ι ''ᵁ F.iso.inv ''ᵁ F.target.ι ⁻¹ᵁ U
    rw [Scheme.Hom.inv_image, ← Scheme.Hom.comp_preimage, hFs, Scheme.Hom.comp_preimage,
      hpre₂, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hsource]
  -- Resolve the inverse of h, using its actual marked open on X₂'.
  obtain ⟨X₁', s₁', h₁'int, h₁'sep, h₁'ft, h₁'sm, g₁, hg₁, p,
      h₁'pr, ⟨chain₁⟩, hp, _, hdom₁, heq₁, ψ, hψover, hψrat,
      _, _, _, hpre₁, hiso, _⟩ :=
    projective_reduction.elimination_of_indeterminacy X₁ X₂' s₁ s₂'
      h₁integral h₁separated h₁finite h₁smooth h₁proper
      h₂'int h₂'sep h₂'ft h₂'sm h₂'pr F.symm hFover.symm U htarget (g₂ ⁻¹ᵁ V) hmarked
  have hdomP : p.toRationalMap.IsDominant := hψrat ▸ inferInstanceAs ψ.toRationalMap.IsDominant
  have hcancel : p.toRationalMap.comp F.toRationalMap = g₁.toRationalMap := by
    calc
      _ = (g₁.toRationalMap.comp F.symm.toRationalMap).comp F.toRationalMap := by
        congr 1
        exact heq₁.symm
      _ = _ := by rw [Scheme.RationalMap.comp_assoc, F.toRationalMap_symm_comp,
                         Scheme.RationalMap.comp_id]
  have hequalRat : (p ≫ h).toRationalMap = g₁.toRationalMap := by
    calc
      _ = p.toRationalMap.comp h.toRationalMap := by rw [Scheme.RationalMap.comp_toRationalMap]; rfl
      _ = p.toRationalMap.comp F.toRationalMap := by rw [hFrat]
      _ = _ := hcancel
  have hcomm : p ≫ h = g₁ := by
    calc
      _ = (p ≫ h).toRationalMap.toHom (p ≫ h).domain_toRationalMap :=
        (Scheme.Hom.toHom_toRationalMap _).symm
      _ = g₁.toRationalMap.toHom g₁.domain_toRationalMap := by
        congr 1
      _ = _ := Scheme.Hom.toHom_toRationalMap _
  obtain ⟨_, _, hg₁proj, _⟩ :=
    chain_geometry X₁ X₁' s₁ s₁' h₁integral h₁separated h₁finite h₁smooth h₁proper
      h₁'int h₁'sep h₁'ft h₁'sm g₁ hg₁ U chain₁
  have : IsGrothendieckProjective (p ≫ h) := hcomm.symm ▸ hg₁proj
  have hinverse : F.toRationalMap.comp f.toRationalMap = g₂.toRationalMap := by
    calc
      _ = (g₂.toRationalMap.comp f.symm.toRationalMap).comp f.toRationalMap := by
        congr 1
        exact hFrat.trans heq₂.symm
      _ = _ := by rw [Scheme.RationalMap.comp_assoc, f.toRationalMap_symm_comp,
                         Scheme.RationalMap.comp_id]
  refine ⟨X₁', X₂', s₁', s₂', h₁'int, h₁'sep, h₁'ft, h₁'sm, h₁'pr,
    h₂'int, h₂'sep, h₂'ft, h₂'sm, h₂'pr, g₁, g₂, hg₁, hg₂, ⟨chain₁⟩, chain₂,
    p, hp, (projective_of_composite p h).1, ψ, hψover, hψrat, hdom₁, hdomP,
    ?_, hpre₁, hiso⟩
  calc
    _ = p.toRationalMap.comp (F.toRationalMap.comp f.toRationalMap) := by rw [hinverse]
    _ = (p.toRationalMap.comp F.toRationalMap).comp f.toRationalMap :=
      (Scheme.RationalMap.comp_assoc _ _ _).symm
    _ = _ := by congr 1

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization
