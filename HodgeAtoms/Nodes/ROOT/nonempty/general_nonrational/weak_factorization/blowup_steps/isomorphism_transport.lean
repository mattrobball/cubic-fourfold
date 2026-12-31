module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.BlowUp.InvertibleSheaf
public import Hironaka.Scheme.BlowUp.ProductCenter
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory

/-- Isomorphisms of the base and source transport a blow-up along its closed center.
The transported center is the inverse-image ideal along the inverse base isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.isomorphism_transport"]
theorem HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.isomorphism_transport
    {Y Z W Y' W' : Scheme}
    (sY : Y ⟶ Spec (CommRingCat.of ℂ))
    [Smooth sY] [IsSeparated sY] [LocallyOfFiniteType sY] [QuasiCompact sY]
    [ConnectedSpace Y]
    (i : Z ⟶ Y) [IsClosedImmersion i] [Smooth (i ≫ sY)]
    (_hcenter : ¬ IsIso i)
    (sY' : Y' ⟶ Spec (CommRingCat.of ℂ))
    (α : Y ≅ Y') (_hα : α.hom ≫ sY' = sY)
    (sW : W ⟶ Spec (CommRingCat.of ℂ))
    (f : W ⟶ Y) (_hfC : f ≫ sY = sW)
    (hf : ∃ e : W ≅ i.ker.blowUp, e.hom ≫ i.ker.blowUpπ = f)
    (sW' : W' ⟶ Spec (CommRingCat.of ℂ))
    (β : W' ≅ W) (_hβ : β.hom ≫ sW = sW') :
    ∃ e : W' ≅ (i.ker.comap α.inv).blowUp,
      e.hom ≫ (i.ker.comap α.inv).blowUpπ = β.hom ≫ f ≫ α.hom := by
  let I' : Y'.IdealSheafData := i.ker.comap α.inv
  obtain ⟨γ, hγ⟩ := hf
  have hcanonical := Scheme.IdealSheafData.blowUp.isBlowUp i.ker
  have hsource : IsBlowUp i.ker f := by
    refine ⟨?_, ?_⟩
    · rw [← hγ, Scheme.IdealSheafData.comap_comp]
      exact @AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion
        _ _ γ.hom (IsOpenImmersion.of_isIso γ.hom)
        (i.ker.comap i.ker.blowUpπ) hcanonical.admissible
    · intro X g hg
      obtain ⟨δ, hδ, hδuniq⟩ := hcanonical.existsUnique_lift g hg
      refine ⟨δ ≫ γ.inv, ?_, ?_⟩
      · calc
          δ ≫ γ.inv ≫ f = δ ≫ γ.inv ≫ γ.hom ≫ i.ker.blowUpπ := by rw [hγ]
          _ = δ ≫ i.ker.blowUpπ := by simp
          _ = g := hδ
      · intro δ' hδ'
        have hδ'π : (δ' ≫ γ.hom) ≫ i.ker.blowUpπ = g := by
          calc
            (δ' ≫ γ.hom) ≫ i.ker.blowUpπ = δ' ≫ f := by
              calc
                (δ' ≫ γ.hom) ≫ i.ker.blowUpπ = δ' ≫ (γ.hom ≫ i.ker.blowUpπ) := Category.assoc _ _ _
                _ = δ' ≫ f := by rw [hγ]
            _ = g := hδ'
        have heq : δ' ≫ γ.hom = δ := hδuniq _ hδ'π
        calc
          δ' = δ' ≫ γ.hom ≫ γ.inv := by simp
          _ = δ ≫ γ.inv := congrArg (fun φ => φ ≫ γ.inv) heq
  have htransport : IsBlowUp I' (f ≫ α.hom) := by
    simpa [I'] using IsBlowUp.comp_iso hsource α
  have hcanonicalTarget := Scheme.IdealSheafData.blowUp.isBlowUp I'
  obtain ⟨e, he, _⟩ := IsBlowUp.exists_iso htransport hcanonicalTarget
  refine ⟨β.trans e, ?_⟩
  change β.hom ≫ (e.hom ≫ I'.blowUpπ) = β.hom ≫ (f ≫ α.hom)
  exact congrArg (fun g => β.hom ≫ g) he
