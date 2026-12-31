module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.overlap
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

open CategoryTheory Bicategory
namespace HodgeAtoms.Stack

/-- The prescribed overlap gives the cube identity for the two factorizations
through the vertical and horizontal faces of the square. -/
public theorem pushoutOverlap_paste {B : Type*} [Bicategory B] {X Z Y P S : B}
    {f : X ⟶ Z} {i : X ⟶ Y} {b : Z ⟶ P} {a : Y ⟶ P}
    (h : f ≫ b = i ≫ a) {q : P ⟶ S} {z : Z ⟶ S} {y : Y ⟶ S}
    (e : b ≫ q ≅ z) (d : a ≫ q ≅ y) (γ : f ≫ z ≅ i ≫ y)
    (hγ : pushoutOverlap h e d = γ) :
    whiskerRightIso (ρ_ f ≪≫ (λ_ f).symm) z ≪≫
      (α_ (𝟙 X) f z ≪≫ whiskerLeftIso (𝟙 X) (ρ_ (f ≫ z)).symm ≪≫
        (α_ (𝟙 X) (f ≫ z) (𝟙 S)).symm ≪≫
        whiskerRightIso (λ_ (f ≫ z) ≪≫ γ) (𝟙 S) ≪≫ α_ i y (𝟙 S)) =
    (α_ f (𝟙 Z) z ≪≫ whiskerLeftIso f (λ_ z ≪≫ e.symm) ≪≫
        (α_ f b q).symm ≪≫ whiskerRightIso (eqToIso h) q ≪≫ α_ i a q) ≪≫
      whiskerLeftIso i (d ≪≫ (ρ_ y).symm) := by
  have H := (pushoutOverlap_iff h e d γ).mp hγ
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv] at H ⊢
  calc
    _ = (ρ_ f).hom ▷ z ≫ γ.hom ≫ i ◁ (ρ_ y).inv := by bicategory
    _ = (ρ_ f).hom ▷ z ≫ (γ.hom ≫ i ◁ d.inv) ≫ i ◁ d.hom ≫ i ◁ (ρ_ y).inv := by
      simp
    _ = _ := by rw [← H]; bicategory

end HodgeAtoms.Stack
