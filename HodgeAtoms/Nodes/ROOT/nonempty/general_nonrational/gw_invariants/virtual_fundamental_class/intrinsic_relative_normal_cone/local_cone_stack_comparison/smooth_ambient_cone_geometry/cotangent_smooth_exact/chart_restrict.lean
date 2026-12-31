module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
namespace HodgeAtoms.Stack

/-- the chart cell of a lift is the cell it was lifted from -/
@[blueprint "cotangent_smooth_exact_lift_chart_cell"]
theorem liftChartCell_eq {𝓑 : Type*} [Bicategory 𝓑] {S P V T Q : 𝓑} {p : P ⟶ S} {v : V ⟶ S}
    {f : T ⟶ P} {g : T ⟶ V} (I : f ≫ p ≅ g ≫ v) {x : Q ⟶ T} {r : Q ⟶ P} {s : Q ⟶ V}
    (er : x ≫ f ≅ r) (es : x ≫ g ≅ s) (c : r ≫ p ≅ s ≫ v)
    (h : x ◁ I.hom = (α_ x f p).inv ≫ er.hom ▷ p ≫ c.hom ≫ es.inv ▷ v ≫ (α_ x g v).hom) :
    whiskerRightIso er.symm p ≪≫ α_ x f p ≪≫ whiskerLeftIso x I ≪≫ (α_ x g v).symm ≪≫
      whiskerRightIso es v = c := by
  apply Iso.ext
  simp [h]

/-- restricting the pasted cell along `j` -/
@[blueprint "cotangent_smooth_exact_pasted_cell_restrict"]
theorem pastedCell_restrict {𝓑 : Type*} [Bicategory 𝓑] {S P P' Q Q₀ Q' V : 𝓑}
    {p : P ⟶ S} {p' : P' ⟶ S} {q : P' ⟶ P} {r : Q ⟶ P} {u : Q₀ ⟶ P'} {z : Q₀ ⟶ Q} {j : Q' ⟶ Q₀}
    {r' : Q' ⟶ P'} {w : Q' ⟶ Q} {s : Q ⟶ V} {v : V ⟶ S} {t₀ : Q₀ ⟶ V} {t : Q' ⟶ V}
    (η : p' ≅ q ≫ p) (c : r ≫ p ≅ s ≫ v)
    (ω₀ : u ≫ q ≅ z ≫ r) (τ₀ : t₀ ≅ z ≫ s) (ω : r' ≫ q ≅ w ≫ r) (τ : t ≅ w ≫ s)
    (ρ : r' ≅ j ≫ u) (σ : w ≅ j ≫ z) (κ : t ≅ j ≫ t₀)
    (hω : ω.hom ≫ σ.hom ▷ r = ρ.hom ▷ q ≫ (α_ j u q).hom ≫ j ◁ ω₀.hom ≫ (α_ j z r).inv)
    (hτ : τ.hom ≫ σ.hom ▷ s = κ.hom ≫ j ◁ τ₀.hom ≫ (α_ j z s).inv) :
    (whiskerLeftIso r' η ≪≫ (α_ r' q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ w r p ≪≫ whiskerLeftIso w c ≪≫ (α_ w s v).symm ≪≫ whiskerRightIso τ.symm v).hom ≫
        κ.hom ▷ v =
      ρ.hom ▷ p' ≫ (α_ j u p').hom ≫ j ◁ (whiskerLeftIso u η ≪≫ (α_ u q p).symm ≪≫
        whiskerRightIso ω₀ p ≪≫ α_ z r p ≪≫ whiskerLeftIso z c ≪≫ (α_ z s v).symm ≪≫
        whiskerRightIso τ₀.symm v).hom ≫ (α_ j t₀ v).inv := by
  have hω' : ω.hom = ρ.hom ▷ q ≫ (α_ j u q).hom ≫ j ◁ ω₀.hom ≫ (α_ j z r).inv ≫ σ.inv ▷ r := by
    rw [← cancel_mono (σ.hom ▷ r), hω]; simp
  have hτ' : τ.inv ≫ κ.hom = σ.hom ▷ s ≫ (α_ j z s).hom ≫ j ◁ τ₀.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hτ]; simp
  have e1 : σ.inv ▷ (r ≫ p) ≫ w ◁ c.hom ≫ σ.hom ▷ (s ≫ v) = (j ≫ z) ◁ c.hom := by
    rw [whisker_exchange, inv_hom_whiskerRight_assoc]
  have e2 : r' ◁ η.hom ≫ ρ.hom ▷ (q ≫ p) = ρ.hom ▷ p' ≫ (j ≫ u) ◁ η.hom := whisker_exchange _ _
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    ← comp_whiskerRight, hτ']
  rw [hω']
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, reassoc_of% e2, associator_naturality_left_assoc,
    ← associator_inv_naturality_left_assoc, reassoc_of% e1]
  simp

end HodgeAtoms.Stack
