module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.EqToHom
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

/-- The two pastings around the square of a chart lift along a smooth map agree. -/
@[blueprint "cotangent_smooth_exact_cells_lift"]
theorem chartLiftPaste_compat {𝓑 : Type*} [Bicategory 𝓑] {S X X₁ Q Q' V : 𝓑}
    {p : X ⟶ S} {p' : X₁ ⟶ S} {q : X₁ ⟶ X} {r : Q ⟶ X} {r' : Q' ⟶ X₁} {w : Q' ⟶ Q}
    {s : Q ⟶ V} {v : V ⟶ S} {t : Q' ⟶ V}
    (o : q ≫ p ≅ p') (c : r ≫ p ≅ s ≫ v) (ω : r' ≫ q ≅ w ≫ r) (τ : t ≅ w ≫ s)
    (c' : r' ≫ p' ≅ t ≫ v)
    (hc : c' = whiskerLeftIso r' o.symm ≪≫ (α_ r' q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ w r p ≪≫ whiskerLeftIso w c ≪≫ (α_ w s v).symm ≪≫ whiskerRightIso τ.symm v) :
    whiskerRightIso ω p ≪≫
        (α_ w r p ≪≫ whiskerLeftIso w c ≪≫ (α_ w s v).symm ≪≫
          whiskerRightIso (τ.symm ≪≫ (ρ_ t).symm) v ≪≫ α_ t (𝟙 V) v) =
      (α_ r' q p ≪≫ whiskerLeftIso r' (o ≪≫ (ρ_ p').symm) ≪≫ (α_ r' p' (𝟙 S)).symm ≪≫
          whiskerRightIso c' (𝟙 S) ≪≫ α_ t v (𝟙 S)) ≪≫
        whiskerLeftIso t (ρ_ v ≪≫ (λ_ v).symm) := by
  subst hc
  apply Iso.ext
  have h : whiskerLeft r' o.hom ≫ whiskerLeft r' (ρ_ p').inv ≫ (α_ r' p' (𝟙 S)).inv ≫
        whiskerRight (whiskerLeft r' o.inv) (𝟙 S) =
      whiskerLeft r' (ρ_ (q ≫ p)).inv ≫ (α_ r' (q ≫ p) (𝟙 S)).inv := by
    rw [← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      Category.assoc, ← rightUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h]
  bicategory

/-- The two pastings around the square comparing the two relative differentials of a chart
lift agree. -/
@[blueprint "cotangent_smooth_exact_cells_change"]
theorem chartChangePaste_compat {𝓑 : Type*} [Bicategory 𝓑] {S X X₁ Q Q' V : 𝓑}
    {p : X ⟶ S} {p' : X₁ ⟶ S} {q : X₁ ⟶ X} {r : Q ⟶ X} {r' : Q' ⟶ X₁} {w : Q' ⟶ Q}
    {s : Q ⟶ V} {v : V ⟶ S} {t : Q' ⟶ V} {i : X₁ ⟶ X₁} {j : Q' ⟶ Q'}
    (o : q ≫ p ≅ p') (c : r ≫ p ≅ s ≫ v) (ω : r' ≫ q ≅ w ≫ r) (τ : t ≅ w ≫ s)
    (ι : i ≅ 𝟙 X₁) (hj : j = 𝟙 Q')
    (c' : r' ≫ p' ≅ t ≫ v)
    (hc : c' = whiskerLeftIso r' o.symm ≪≫ (α_ r' q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ w r p ≪≫ whiskerLeftIso w c ≪≫ (α_ w s v).symm ≪≫ whiskerRightIso τ.symm v) :
    whiskerRightIso (whiskerLeftIso r' ι ≪≫ ρ_ r' ≪≫ (λ_ r').symm ≪≫
          whiskerRightIso (eqToIso hj).symm r') p' ≪≫
        (α_ j r' p' ≪≫ whiskerLeftIso j c' ≪≫ (α_ j t v).symm ≪≫
          whiskerRightIso (whiskerRightIso (eqToIso hj) t ≪≫ λ_ t ≪≫ τ) v ≪≫ α_ w s v) =
      (α_ r' i p' ≪≫ whiskerLeftIso r' (whiskerRightIso ι p' ≪≫ λ_ p' ≪≫ o.symm) ≪≫
          (α_ r' q p).symm ≪≫ whiskerRightIso ω p ≪≫ α_ w r p) ≪≫
        whiskerLeftIso w c := by
  subst hc hj
  apply Iso.ext
  have h1 : (α_ r' i p').hom ≫ whiskerLeft r' (whiskerRight ι.hom p') ≫
        whiskerLeft r' (λ_ p').hom =
      whiskerRight (whiskerLeft r' ι.hom) p' ≫ whiskerRight (ρ_ r').hom p' := by
    rw [← associator_naturality_middle_assoc, triangle]
  have h2 : whiskerRight (λ_ r').inv p' ≫ (α_ (𝟙 Q') r' p').hom ≫ (λ_ (r' ≫ p')).hom =
      𝟙 _ := by bicategory
  have h3 : (λ_ (t ≫ v)).inv ≫ (α_ (𝟙 Q') t v).inv ≫ whiskerRight (λ_ t).hom v = 𝟙 _ := by
    bicategory
  simp only [eqToIso_refl, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_symm,
    whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
    id_whiskerRight, id_whiskerLeft, Category.id_comp, Category.comp_id, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
  simp only [Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc τ.inv τ.hom, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
