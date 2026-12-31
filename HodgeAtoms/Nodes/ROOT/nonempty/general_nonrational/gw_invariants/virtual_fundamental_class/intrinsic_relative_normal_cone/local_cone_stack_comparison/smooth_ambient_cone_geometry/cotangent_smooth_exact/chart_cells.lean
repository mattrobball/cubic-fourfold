module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_restrict

public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

variable {𝓑 : Type*} [Bicategory 𝓑]

/-- The cell of a chart restricted along `j` is the restricted cell. -/
@[blueprint "cotangent_smooth_exact_chart_cell_whisker"]
theorem chartCell_whisker {S P V T Q Q' : 𝓑} {p : P ⟶ S} {v : V ⟶ S} {f : T ⟶ P} {g : T ⟶ V}
    (I : f ≫ p ≅ g ≫ v) {x : Q ⟶ T} {u : Q ⟶ P} {t₀ : Q ⟶ V} (er : x ≫ f ≅ u) (es : x ≫ g ≅ t₀)
    {j : Q' ⟶ Q} {r' : Q' ⟶ P} {t : Q' ⟶ V} (ρ : r' ≅ j ≫ u) (κ : t ≅ j ≫ t₀)
    (c₀ : u ≫ p ≅ t₀ ≫ v)
    (h₀ : whiskerRightIso er.symm p ≪≫ α_ x f p ≪≫ whiskerLeftIso x I ≪≫
      (α_ x g v).symm ≪≫ whiskerRightIso es v = c₀) :
    whiskerRightIso (α_ j x f ≪≫ whiskerLeftIso j er ≪≫ ρ.symm).symm p ≪≫ α_ (j ≫ x) f p ≪≫
      whiskerLeftIso (j ≫ x) I ≪≫ (α_ (j ≫ x) g v).symm ≪≫
      whiskerRightIso (α_ j x g ≪≫ whiskerLeftIso j es ≪≫ κ.symm) v =
    whiskerRightIso ρ p ≪≫ α_ j u p ≪≫ whiskerLeftIso j c₀ ≪≫ (α_ j t₀ v).symm ≪≫
      whiskerRightIso κ.symm v := by
  subst h₀
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_inv, whiskerLeftIso_inv, comp_whiskerRight, comp_whiskerLeft,
    whiskerLeft_comp, whisker_assoc, Category.assoc]
  simp

/-- If the cell of a chart is the pasted cell of a square, then the cell of its restriction along `j`
is the pasted cell of the restricted square. -/
@[blueprint "cotangent_smooth_exact_chart_cell_restrict"]
theorem chartCell_restrict {S P P' V Q Q₀ Q' T : 𝓑}
    {p : P ⟶ S} {p' : P' ⟶ S} {q : P' ⟶ P} {r : Q ⟶ P} {u : Q₀ ⟶ P'} {z : Q₀ ⟶ Q} {j : Q' ⟶ Q₀}
    {r' : Q' ⟶ P'} {w : Q' ⟶ Q} {s : Q ⟶ V} {v : V ⟶ S} {t₀ : Q₀ ⟶ V} {t : Q' ⟶ V}
    {f : T ⟶ P'} {g : T ⟶ V} (I : f ≫ p' ≅ g ≫ v) {x : Q₀ ⟶ T} (er : x ≫ f ≅ u) (es : x ≫ g ≅ t₀)
    (η : p' ≅ q ≫ p) (c : r ≫ p ≅ s ≫ v)
    (ω₀ : u ≫ q ≅ z ≫ r) (τ₀ : t₀ ≅ z ≫ s) (ω : r' ≫ q ≅ w ≫ r) (τ : t ≅ w ≫ s)
    (ρ : r' ≅ j ≫ u) (σ : w ≅ j ≫ z) (κ : t ≅ j ≫ t₀)
    (hω : ω.hom ≫ σ.hom ▷ r = ρ.hom ▷ q ≫ (α_ j u q).hom ≫ j ◁ ω₀.hom ≫ (α_ j z r).inv)
    (hτ : τ.hom ≫ σ.hom ▷ s = κ.hom ≫ j ◁ τ₀.hom ≫ (α_ j z s).inv)
    (h₀ : whiskerRightIso er.symm p' ≪≫ α_ x f p' ≪≫ whiskerLeftIso x I ≪≫
      (α_ x g v).symm ≪≫ whiskerRightIso es v =
      whiskerLeftIso u η ≪≫ (α_ u q p).symm ≪≫ whiskerRightIso ω₀ p ≪≫
      α_ z r p ≪≫ whiskerLeftIso z c ≪≫ (α_ z s v).symm ≪≫ whiskerRightIso τ₀.symm v) :
    whiskerRightIso (α_ j x f ≪≫ whiskerLeftIso j er ≪≫ ρ.symm).symm p' ≪≫ α_ (j ≫ x) f p' ≪≫
      whiskerLeftIso (j ≫ x) I ≪≫ (α_ (j ≫ x) g v).symm ≪≫
      whiskerRightIso (α_ j x g ≪≫ whiskerLeftIso j es ≪≫ κ.symm) v =
      whiskerLeftIso r' η ≪≫ (α_ r' q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ w r p ≪≫ whiskerLeftIso w c ≪≫ (α_ w s v).symm ≪≫ whiskerRightIso τ.symm v := by
  rw [chartCell_whisker I er es ρ κ _ h₀]
  apply Iso.ext
  rw [← cancel_mono (κ.hom ▷ v), pastedCell_restrict η c ω₀ τ₀ ω τ ρ σ κ hω hτ]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    inv_hom_whiskerRight, Category.comp_id]

end HodgeAtoms.Stack
