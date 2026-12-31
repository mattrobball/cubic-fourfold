module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.product_transfer

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A Cartesian map of associated families induces a Cartesian map on their
fibre powers, compatible with every evaluation projection, even for zero markings. -/
theorem exists_fibrePower_graph {B C : Over S} (j : B ⟶ C) (n : ℕ)
    (Y : Over B.left) (Z : Over C.left)
    (f : (Over.map B.hom).obj Y ⟶ (Over.map C.hom).obj Z)
    (h : IsPullback f (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)
      (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C) j) :
    let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y)
    let Q := (Over.map C.hom).obj (∏ᶜ fun _ : Fin n => Z)
    ∃ g : P ⟶ Q,
      IsPullback g (Over.homMk (∏ᶜ fun _ : Fin n => Y).hom rfl : P ⟶ B)
        (Over.homMk (∏ᶜ fun _ : Fin n => Z).hom rfl : Q ⟶ C) j ∧
      ∀ k : Fin n, g ≫ (Over.map C.hom).map (Pi.π (fun _ : Fin n => Z) k) =
        (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) k) ≫ f := by
  intro P Q
  have h₁ : IsPullback (𝟙 Y.left) Y.hom Y.hom (𝟙 B.left) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have h₂ : IsPullback f.left Y.hom Z.hom j.left := h.map (Over.forget S)
  let ψ := h₁.isoPullback.symm ≪≫ h₂.isoPullback
  have hw : ψ.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
    change (h₁.isoPullback.inv ≫ h₂.isoPullback.hom) ≫ pullback.snd _ _ = _
    rw [Category.assoc, h₂.isoPullback_hom_snd, h₁.isoPullback_inv_snd]
  obtain ⟨R,p,q,l,sq,sq',hk⟩ := exists_fibrePower_roof_of_iso (𝟙 B) j n Y Z ψ hw
  let a := (Over.homMk (∏ᶜ fun _ : Fin n => Y).hom rfl : P ⟶ B)
  have : IsIso p := sq.isIso_fst_of_isIso
  have hl : inv p ≫ l = a := by
    have w : p ≫ a = l := sq.w.trans (Category.comp_id _)
    rw [← w, IsIso.inv_hom_id_assoc]
  refine ⟨inv p ≫ q, ?_, fun k => ?_⟩
  · have small : IsPullback (inv p) a l (𝟙 B) :=
      IsPullback.of_horiz_isIso ⟨hl.trans (Category.comp_id _).symm⟩
    simpa only [Category.id_comp] using small.paste_horiz sq'
  · let v := p.left ≫ (Pi.π (fun _ : Fin n => Y) k).left
    have hv : v ≫ Y.hom = l.left := by
      dsimp only [v]
      rw [Category.assoc, Over.w]
      exact congrArg CommaMorphism.left (sq.w.trans (Category.comp_id _))
    have hh := hk k (v ≫ h₁.isoPullback.hom)
      (by change (v ≫ h₁.isoPullback.hom) ≫ pullback.fst Y.hom (𝟙 B.left) = v
          rw [Category.assoc, h₁.isoPullback_hom_fst, Category.comp_id])
      (by change (v ≫ h₁.isoPullback.hom) ≫ pullback.snd Y.hom (𝟙 B.left) = l.left
          rw [Category.assoc, h₁.isoPullback_hom_snd, hv])
    change (v ≫ h₁.isoPullback.hom) ≫ (h₁.isoPullback.inv ≫ h₂.isoPullback.hom) ≫
      pullback.fst _ _ = _ at hh
    rw [Category.assoc v, Category.assoc h₁.isoPullback.inv h₂.isoPullback.hom,
      h₂.isoPullback_hom_fst, Iso.hom_inv_id_assoc] at hh
    apply (cancel_epi p).mp
    rw [← Category.assoc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    ext1
    exact hh.symm.trans (Category.assoc _ _ _)

end HodgeAtoms.Stack
