module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

section Abstract
variable {𝓑 : Type*} [Bicategory 𝓑]

/-- Abstract bicategory coherence for `RelativeConeLiftProjectionAgrees` when the refinement lift
has the identity chart map and canonical left-unitor identification. -/
@[blueprint "HodgeAtoms.Stack.refinement_lift_agrees_abstract"]
theorem refinement_lift_agrees_abstract {U' U X : 𝓑}
    {f : U' ⟶ U'} {g fg : U' ⟶ U} {u : U ⟶ X} {t' : U' ⟶ X}
    (eId : f ≅ 𝟙 U') (comp : fg ≅ f ≫ g) (eqG : fg ≅ g) (orig : g ≫ u ≅ t')
    (hfg : comp ≪≫ whiskerRightIso eId g ≪≫ λ_ g = eqG) :
    whiskerRightIso comp u ≪≫ α_ f g u ≪≫ whiskerLeftIso f orig ≪≫
      (whiskerRightIso eId t' ≪≫ λ_ t') =
    whiskerRightIso eqG u ≪≫ orig := by
  subst hfg
  apply Iso.ext
  have h1 : f ◁ orig.hom ≫ eId.hom ▷ t' = eId.hom ▷ (g ≫ u) ≫ 𝟙 U' ◁ orig.hom :=
    whisker_exchange eId.hom orig.hom
  have h2 : (α_ f g u).hom ≫ eId.hom ▷ (g ≫ u) = (eId.hom ▷ g) ▷ u ≫ (α_ (𝟙 U') g u).hom :=
    (associator_naturality_left eId.hom g u).symm
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    Category.assoc]
  rw [reassoc_of% h1, leftUnitor_naturality, reassoc_of% h2]
  simp

/-- Abstract bicategory 2-cell transport across a 2-fibre product lift: if two 1-cells into the
2-fibre product are isomorphic via `ψ` and the projection identifications match up to `ψ`, then
the whiskered commutation 2-cell agrees with the whiskered lifted 2-cell. -/
@[blueprint "HodgeAtoms.Stack.whisker_two_fiber_cell_abstract"]
theorem whisker_two_fiber_cell_abstract {S P₀ P₁ Z E T T' : 𝓑}
    {p₀ : P₀ ⟶ S} {p₁ : P₁ ⟶ S} {fst : Z ⟶ P₀} {snd : Z ⟶ P₁}
    (I : fst ≫ p₀ ≅ snd ≫ p₁)
    {gE : E ⟶ Z} {e₀ : E ⟶ P₀} {e₁ : E ⟶ P₁}
    (hη₀ : gE ≫ fst ≅ e₀) (hη₁ : gE ≫ snd ≅ e₁)
    (γ : e₀ ≫ p₀ ≅ e₁ ≫ p₁)
    (hγ : γ = whiskerRightIso hη₀.symm p₀ ≪≫ α_ gE fst p₀ ≪≫ whiskerLeftIso gE I ≪≫
      (α_ gE snd p₁).symm ≪≫ whiskerRightIso hη₁ p₁)
    {lift : T ⟶ Z} {f₀ : T ⟶ P₀} {f₁ : T ⟶ P₁}
    (lF : lift ≫ fst ≅ f₀) (lS : lift ≫ snd ≅ f₁)
    (ζ : f₀ ≫ p₀ ≅ f₁ ≫ p₁)
    (hζ : lift ◁ I.hom = (α_ lift fst p₀).inv ≫ lF.hom ▷ p₀ ≫ ζ.hom ≫
      lS.inv ▷ p₁ ≫ (α_ lift snd p₁).hom)
    {r : T' ⟶ E} {q : T' ⟶ T} (ψ : r ≫ gE ≅ q ≫ lift)
    (μ₀ : r ≫ e₀ ≅ q ≫ f₀) (μ₁ : r ≫ e₁ ≅ q ≫ f₁)
    (hμ₀ : μ₀ = whiskerLeftIso r hη₀.symm ≪≫ (α_ r gE fst).symm ≪≫
      whiskerRightIso ψ fst ≪≫ α_ q lift fst ≪≫ whiskerLeftIso q lF)
    (hμ₁ : μ₁ = whiskerLeftIso r hη₁.symm ≪≫ (α_ r gE snd).symm ≪≫
      whiskerRightIso ψ snd ≪≫ α_ q lift snd ≪≫ whiskerLeftIso q lS) :
    (α_ r e₀ p₀).symm ≪≫ whiskerRightIso μ₀ p₀ ≪≫ α_ q f₀ p₀ ≪≫ whiskerLeftIso q ζ ≪≫
      (α_ q f₁ p₁).symm ≪≫ whiskerRightIso μ₁.symm p₁ ≪≫ α_ r e₁ p₁ =
    whiskerLeftIso r γ := by
  have hζ_iso : ζ = whiskerRightIso lF.symm p₀ ≪≫ α_ lift fst p₀ ≪≫ whiskerLeftIso lift I ≪≫
      (α_ lift snd p₁).symm ≪≫ whiskerRightIso lS p₁ := by
    apply Iso.ext
    simp [hζ]
  subst hγ hμ₀ hμ₁ hζ_iso
  apply Iso.ext
  have hq : (α_ q lift fst).hom ▷ p₀ ≫ (q ◁ lF.hom) ▷ p₀ ≫ (α_ q f₀ p₀).hom ≫
      q ◁ lF.inv ▷ p₀ ≫ q ◁ (α_ lift fst p₀).hom ≫ q ◁ lift ◁ I.hom ≫
      q ◁ (α_ lift snd p₁).inv ≫ q ◁ lS.hom ▷ p₁ ≫ (α_ q f₁ p₁).inv ≫
      (q ◁ lS.inv) ▷ p₁ ≫ (α_ q lift snd).inv ▷ p₁ =
      (α_ (q ≫ lift) fst p₀).hom ≫ (q ≫ lift) ◁ I.hom ≫ (α_ (q ≫ lift) snd p₁).inv := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hom_inv_whiskerRight,
      whiskerLeft_id, Category.id_comp]
    rw [← associator_inv_naturality_middle_assoc]
    have hS : q ◁ lS.hom ▷ p₁ ≫ q ◁ lS.inv ▷ p₁ = 𝟙 _ := by
      rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
    rw [reassoc_of% hS]
    have hL : (α_ q lift fst).hom ▷ p₀ ≫ (α_ q (lift ≫ fst) p₀).hom ≫ q ◁ (α_ lift fst p₀).hom =
        (α_ (q ≫ lift) fst p₀).hom ≫ (α_ q lift (fst ≫ p₀)).hom :=
      pentagon q lift fst p₀
    have hR : q ◁ (α_ lift snd p₁).inv ≫ (α_ q (lift ≫ snd) p₁).inv ≫
        (α_ q lift snd).inv ▷ p₁ =
        (α_ q lift (snd ≫ p₁)).inv ≫ (α_ (q ≫ lift) snd p₁).inv := by
      simp
    rw [reassoc_of% hL, comp_whiskerLeft]
    simp [Category.assoc, hR]
  have hψ : ψ.hom ▷ fst ▷ p₀ ≫ (α_ (q ≫ lift) fst p₀).hom ≫ (q ≫ lift) ◁ I.hom ≫
      (α_ (q ≫ lift) snd p₁).inv ≫ ψ.inv ▷ snd ▷ p₁ =
      (α_ (r ≫ gE) fst p₀).hom ≫ (r ≫ gE) ◁ I.hom ≫ (α_ (r ≫ gE) snd p₁).inv := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc ψ.hom I.hom,
      associator_inv_naturality_left_assoc]
    simp
  have hr : (α_ r gE fst).inv ▷ p₀ ≫ (α_ (r ≫ gE) fst p₀).hom ≫ (r ≫ gE) ◁ I.hom ≫
      (α_ (r ≫ gE) snd p₁).inv ≫ (α_ r gE snd).hom ▷ p₁ =
      (α_ r (gE ≫ fst) p₀).hom ≫ r ◁ (α_ gE fst p₀).hom ≫ r ◁ gE ◁ I.hom ≫
      r ◁ (α_ gE snd p₁).inv ≫ (α_ r (gE ≫ snd) p₁).inv := by
    rw [comp_whiskerLeft]
    simp only [Category.assoc]
    have hL : (α_ r gE fst).inv ▷ p₀ ≫ (α_ (r ≫ gE) fst p₀).hom ≫ (α_ r gE (fst ≫ p₀)).hom =
        (α_ r (gE ≫ fst) p₀).hom ≫ r ◁ (α_ gE fst p₀).hom := by
      rw [← pentagon]; simp
    have hR : (α_ r gE (snd ≫ p₁)).inv ≫ (α_ (r ≫ gE) snd p₁).inv ≫ (α_ r gE snd).hom ▷ p₁ =
        r ◁ (α_ gE snd p₁).inv ≫ (α_ r (gE ≫ snd) p₁).inv := by
      rw [← cancel_mono ((α_ r gE snd).inv ▷ p₁)]
      simp
    rw [reassoc_of% hL, hR]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hq, reassoc_of% hψ, reassoc_of% hr]
  rw [← associator_inv_naturality_middle_assoc, ← associator_inv_naturality_middle_assoc]
  simp

/-- Rewrite the tail of `NormalSheafChartChange.coherent` for a restricted lift in terms of
the whiskered target-over-base cell `toTP`. -/
@[blueprint "HodgeAtoms.Stack.chart_change_rhs_eq_whiskered_toTP"]
theorem chart_change_rhs_eq_whiskered_toTP {U' V U P T X S : 𝓑}
    {i' : U' ⟶ V} {a : V ⟶ P} {r_ix : U' ⟶ T} {b_map : T ⟶ U} {rb_map : U' ⟶ U}
    {i : U ⟶ P} {f : T ⟶ P} {pT : P ⟶ S} {toS : U ⟶ X} {t : T ⟶ X} {p : X ⟶ S}
    (overT : i ≫ pT ≅ toS ≫ p) (overS : b_map ≫ toS ≅ t)
    (comp_rb : rb_map ≅ r_ix ≫ b_map) (comp_bi : f ≅ b_map ≫ i)
    (sq : i' ≫ a ≅ rb_map ≫ i) (ν : i' ≫ a ≅ r_ix ≫ f)
    (hν : ν ≪≫ whiskerLeftIso r_ix comp_bi ≪≫ (α_ r_ix b_map i).symm =
      sq ≪≫ whiskerRightIso comp_rb i) :
    (α_ i' a pT).symm ≪≫ whiskerRightIso sq pT ≪≫ α_ rb_map i pT ≪≫
      whiskerLeftIso rb_map overT ≪≫ (α_ rb_map toS p).symm ≪≫
      whiskerRightIso (whiskerRightIso comp_rb toS ≪≫ α_ r_ix b_map toS ≪≫
        whiskerLeftIso r_ix overS) p =
    (α_ i' a pT).symm ≪≫ whiskerRightIso ν pT ≪≫ α_ r_ix f pT ≪≫
      whiskerLeftIso r_ix (whiskerRightIso comp_bi pT ≪≫ α_ b_map i pT ≪≫
        whiskerLeftIso b_map overT ≪≫ (α_ b_map toS p).symm ≪≫
        whiskerRightIso overS p) ≪≫ (α_ r_ix t p).symm := by
  have hsq : sq = ν ≪≫ whiskerLeftIso r_ix comp_bi ≪≫ (α_ r_ix b_map i).symm ≪≫
      whiskerRightIso comp_rb.symm i := by
    apply Iso.ext
    have h := congrArg Iso.hom hν
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h ⊢
    rw [← cancel_mono (comp_rb.hom ▷ i)]
    simpa [Category.assoc] using h.symm
  subst hsq
  apply Iso.ext
  have hrb : comp_rb.inv ▷ i ▷ pT ≫ (α_ rb_map i pT).hom ≫ rb_map ◁ overT.hom ≫
      (α_ rb_map toS p).inv ≫ comp_rb.hom ▷ toS ▷ p =
      (α_ (r_ix ≫ b_map) i pT).hom ≫ (r_ix ≫ b_map) ◁ overT.hom ≫ (α_ (r_ix ≫ b_map) toS p).inv := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc comp_rb.inv overT.hom,
      associator_inv_naturality_left_assoc]
    simp
  have hmid : (α_ r_ix b_map i).inv ▷ pT ≫ (α_ (r_ix ≫ b_map) i pT).hom ≫
      (r_ix ≫ b_map) ◁ overT.hom ≫ (α_ (r_ix ≫ b_map) toS p).inv ≫ (α_ r_ix b_map toS).hom ▷ p =
      (α_ r_ix (b_map ≫ i) pT).hom ≫ r_ix ◁ (α_ b_map i pT).hom ≫
      r_ix ◁ b_map ◁ overT.hom ≫ r_ix ◁ (α_ b_map toS p).inv ≫
      (α_ r_ix (b_map ≫ toS) p).inv := by
    rw [comp_whiskerLeft]
    simp only [Category.assoc]
    have hL : (α_ r_ix b_map i).inv ▷ pT ≫ (α_ (r_ix ≫ b_map) i pT).hom ≫
        (α_ r_ix b_map (i ≫ pT)).hom =
        (α_ r_ix (b_map ≫ i) pT).hom ≫ r_ix ◁ (α_ b_map i pT).hom := by
      rw [← pentagon]; simp
    have hR : (α_ r_ix b_map (toS ≫ p)).inv ≫ (α_ (r_ix ≫ b_map) toS p).inv ≫
        (α_ r_ix b_map toS).hom ▷ p =
        r_ix ◁ (α_ b_map toS p).inv ≫ (α_ r_ix (b_map ≫ toS) p).inv := by
      rw [← cancel_mono ((α_ r_ix b_map toS).inv ▷ p)]
      simp
    rw [reassoc_of% hL, hR]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hrb, reassoc_of% hmid, associator_naturality_middle_assoc,
    ← associator_inv_naturality_middle]

/-- Abstract bicategory coherence for the second projection chart change: given the Step C
2-cell equation linking `γ` and `toTP₀ ≪≫ toTP₁.symm`, the two target-over-base composites
agree via the whiskered `γ`. -/
@[blueprint "HodgeAtoms.Stack.projection1_coherent_abstract"]
theorem projection1_coherent_abstract {U' V E P₀ P₁ T' T X S : 𝓑}
    {i' : U' ⟶ V} {vE : V ⟶ E} {e₀ : E ⟶ P₀} {e₁ : E ⟶ P₁}
    {a₀ : V ⟶ P₀} {a₁ : V ⟶ P₁}
    {uT' : U' ⟶ T'} {r : T' ⟶ E} {q : T' ⟶ T} {r_ix : U' ⟶ T}
    {f₀ : T ⟶ P₀} {f₁ : T ⟶ P₁} {p₀ : P₀ ⟶ S} {p₁ : P₁ ⟶ S}
    {t : T ⟶ X} {p : X ⟶ S}
    (toTP₀ : f₀ ≫ p₀ ≅ t ≫ p) (toTP₁ : f₁ ≫ p₁ ≅ t ≫ p)
    (γ : e₀ ≫ p₀ ≅ e₁ ≫ p₁)
    (μ₀ : r ≫ e₀ ≅ q ≫ f₀) (μ₁ : r ≫ e₁ ≅ q ≫ f₁)
    (hγ_eq : (α_ r e₀ p₀).symm ≪≫ whiskerRightIso μ₀ p₀ ≪≫ α_ q f₀ p₀ ≪≫
      whiskerLeftIso q (toTP₀ ≪≫ toTP₁.symm) ≪≫ (α_ q f₁ p₁).symm ≪≫
      whiskerRightIso μ₁.symm p₁ ≪≫ α_ r e₁ p₁ = whiskerLeftIso r γ)
    (comp_a₀ : a₀ ≅ vE ≫ e₀) (comp_a₁ : a₁ ≅ vE ≫ e₁)
    (comp_ivE : i' ≫ vE ≅ uT' ≫ r) (comp_r_ix : r_ix ≅ uT' ≫ q)
    (ν₀ : i' ≫ a₀ ≅ r_ix ≫ f₀) (ν₁ : i' ≫ a₁ ≅ r_ix ≫ f₁)
    (hν₀ : whiskerLeftIso i' comp_a₀ ≪≫ (α_ i' vE e₀).symm ≪≫
      whiskerRightIso comp_ivE e₀ ≪≫ α_ uT' r e₀ ≪≫ whiskerLeftIso uT' μ₀ ≪≫
      (α_ uT' q f₀).symm = ν₀ ≪≫ whiskerRightIso comp_r_ix f₀)
    (hν₁ : whiskerLeftIso i' comp_a₁ ≪≫ (α_ i' vE e₁).symm ≪≫
      whiskerRightIso comp_ivE e₁ ≪≫ α_ uT' r e₁ ≪≫ whiskerLeftIso uT' μ₁ ≪≫
      (α_ uT' q f₁).symm = ν₁ ≪≫ whiskerRightIso comp_r_ix f₁) :
    (α_ i' a₀ p₀).symm ≪≫ whiskerRightIso ν₀ p₀ ≪≫ α_ r_ix f₀ p₀ ≪≫
      whiskerLeftIso r_ix toTP₀ ≪≫ (α_ r_ix t p).symm =
    whiskerLeftIso i' (whiskerRightIso comp_a₁ p₁ ≪≫ α_ vE e₁ p₁ ≪≫
      whiskerLeftIso vE γ.symm ≪≫ (α_ vE e₀ p₀).symm ≪≫
      whiskerRightIso comp_a₀.symm p₀).symm ≪≫
      (α_ i' a₁ p₁).symm ≪≫ whiskerRightIso ν₁ p₁ ≪≫ α_ r_ix f₁ p₁ ≪≫
      whiskerLeftIso r_ix toTP₁ ≪≫ (α_ r_ix t p).symm := by
  have hν₀' : ν₀ = whiskerLeftIso i' comp_a₀ ≪≫ (α_ i' vE e₀).symm ≪≫
      whiskerRightIso comp_ivE e₀ ≪≫ α_ uT' r e₀ ≪≫ whiskerLeftIso uT' μ₀ ≪≫
      (α_ uT' q f₀).symm ≪≫ whiskerRightIso comp_r_ix.symm f₀ := by
    apply Iso.ext
    have h := congrArg Iso.hom hν₀
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h ⊢
    rw [← cancel_mono (comp_r_ix.hom ▷ f₀)]
    simpa [Category.assoc] using h.symm
  have hν₁' : ν₁ = whiskerLeftIso i' comp_a₁ ≪≫ (α_ i' vE e₁).symm ≪≫
      whiskerRightIso comp_ivE e₁ ≪≫ α_ uT' r e₁ ≪≫ whiskerLeftIso uT' μ₁ ≪≫
      (α_ uT' q f₁).symm ≪≫ whiskerRightIso comp_r_ix.symm f₁ := by
    apply Iso.ext
    have h := congrArg Iso.hom hν₁
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h ⊢
    rw [← cancel_mono (comp_r_ix.hom ▷ f₁)]
    simpa [Category.assoc] using h.symm
  subst hν₀' hν₁'
  apply Iso.ext
  have hγ_tail : r ◁ γ.hom ≫ (α_ r e₁ p₁).inv ≫ μ₁.hom ▷ p₁ ≫ (α_ q f₁ p₁).hom ≫
      q ◁ toTP₁.hom =
      (α_ r e₀ p₀).inv ≫ μ₀.hom ▷ p₀ ≫ (α_ q f₀ p₀).hom ≫ q ◁ toTP₀.hom := by
    have h := congrArg Iso.hom hγ_eq
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      whiskerLeft_comp, Category.assoc] at h
    rw [← h]
    simp
  have hr_move : ∀ {P : 𝓑} {f : T ⟶ P} {pP : P ⟶ S} (toTP : f ≫ pP ≅ t ≫ p),
      (α_ uT' q f).inv ▷ pP ≫ comp_r_ix.inv ▷ f ▷ pP ≫ (α_ r_ix f pP).hom ≫
        r_ix ◁ toTP.hom ≫ (α_ r_ix t p).inv =
      (α_ uT' (q ≫ f) pP).hom ≫ uT' ◁ (α_ q f pP).hom ≫ uT' ◁ q ◁ toTP.hom ≫
        (α_ uT' q (t ≫ p)).inv ≫ (α_ (uT' ≫ q) t p).inv ≫ comp_r_ix.inv ▷ t ▷ p := by
    intro P f pP toTP
    have h1 : comp_r_ix.inv ▷ f ▷ pP ≫ (α_ r_ix f pP).hom ≫ r_ix ◁ toTP.hom ≫
        (α_ r_ix t p).inv =
        (α_ (uT' ≫ q) f pP).hom ≫ (uT' ≫ q) ◁ toTP.hom ≫ (α_ (uT' ≫ q) t p).inv ≫
        comp_r_ix.inv ▷ t ▷ p := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc comp_r_ix.inv toTP.hom,
        associator_inv_naturality_left]
    rw [h1, comp_whiskerLeft]
    simp only [Category.assoc]
    have hL : (α_ uT' q f).inv ▷ pP ≫ (α_ (uT' ≫ q) f pP).hom ≫ (α_ uT' q (f ≫ pP)).hom =
        (α_ uT' (q ≫ f) pP).hom ≫ uT' ◁ (α_ q f pP).hom := by
      rw [← pentagon]; simp
    rw [reassoc_of% hL]
  have hpush : ∀ {P : 𝓑} {a : V ⟶ P} {e : E ⟶ P} {f : T ⟶ P} {pP : P ⟶ S}
      (comp_a : a ≅ vE ≫ e) (μ : r ≫ e ≅ q ≫ f) (toTP : f ≫ pP ≅ t ≫ p),
      (α_ i' a pP).inv ≫ (i' ◁ comp_a.hom) ▷ pP ≫ (α_ i' vE e).inv ▷ pP ≫
        comp_ivE.hom ▷ e ▷ pP ≫ (α_ uT' r e).hom ▷ pP ≫ (uT' ◁ μ.hom) ▷ pP ≫
        (α_ uT' q f).inv ▷ pP ≫ comp_r_ix.inv ▷ f ▷ pP ≫ (α_ r_ix f pP).hom ≫
        r_ix ◁ toTP.hom ≫ (α_ r_ix t p).inv =
      i' ◁ comp_a.hom ▷ pP ≫ i' ◁ (α_ vE e pP).hom ≫ (α_ i' vE (e ≫ pP)).inv ≫
        comp_ivE.hom ▷ (e ≫ pP) ≫ (α_ uT' r (e ≫ pP)).hom ≫
        uT' ◁ ((α_ r e pP).inv ≫ μ.hom ▷ pP ≫ (α_ q f pP).hom ≫ q ◁ toTP.hom) ≫
        (α_ uT' q (t ≫ p)).inv ≫ (α_ (uT' ≫ q) t p).inv ≫ comp_r_ix.inv ▷ t ▷ p := by
    intro P a e f pP comp_a μ toTP
    rw [hr_move toTP]
    rw [associator_naturality_middle_assoc, ← associator_inv_naturality_middle_assoc]
    have hA : (α_ i' (vE ≫ e) pP).inv ≫ (α_ i' vE e).inv ▷ pP =
        i' ◁ (α_ vE e pP).hom ≫ (α_ i' vE (e ≫ pP)).inv ≫ (α_ (i' ≫ vE) e pP).inv := by
      rw [← cancel_epi (i' ◁ (α_ vE e pP).inv)]
      simp
    have hB : (α_ (i' ≫ vE) e pP).inv ≫ comp_ivE.hom ▷ e ▷ pP =
        comp_ivE.hom ▷ (e ≫ pP) ≫ (α_ (uT' ≫ r) e pP).inv :=
      (associator_inv_naturality_left comp_ivE.hom e pP).symm
    have hC : (α_ (uT' ≫ r) e pP).inv ≫ (α_ uT' r e).hom ▷ pP ≫ (α_ uT' (r ≫ e) pP).hom =
        (α_ uT' r (e ≫ pP)).hom ≫ uT' ◁ (α_ r e pP).inv := by
      rw [← cancel_epi (α_ (uT' ≫ r) e pP).hom, ← cancel_mono (uT' ◁ (α_ r e pP).hom)]
      simp
    rw [reassoc_of% hA, reassoc_of% hB, reassoc_of% hC]
    simp only [whiskerLeft_comp, Category.assoc]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [hpush comp_a₀ μ₀ toTP₀, hpush comp_a₁ μ₁ toTP₁]
  have hγ_uT' : uT' ◁ r ◁ γ.hom ≫
      uT' ◁ ((α_ r e₁ p₁).inv ≫ μ₁.hom ▷ p₁ ≫ (α_ q f₁ p₁).hom ≫ q ◁ toTP₁.hom) =
      uT' ◁ ((α_ r e₀ p₀).inv ≫ μ₀.hom ▷ p₀ ≫ (α_ q f₀ p₀).hom ≫ q ◁ toTP₀.hom) := by
    rw [← whiskerLeft_comp, hγ_tail]
  have hex_ivE : (i' ≫ vE) ◁ γ.hom ≫ comp_ivE.hom ▷ (e₁ ≫ p₁) =
      comp_ivE.hom ▷ (e₀ ≫ p₀) ≫ (uT' ≫ r) ◁ γ.hom :=
    whisker_exchange comp_ivE.hom γ.hom
  have hcancel : i' ◁ comp_a₁.inv ▷ p₁ ≫ i' ◁ comp_a₁.hom ▷ p₁ = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
  have hcancel2 : i' ◁ (α_ vE e₁ p₁).inv ≫ i' ◁ (α_ vE e₁ p₁).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  rw [reassoc_of% hcancel, reassoc_of% hcancel2]
  have h0 : i' ◁ vE ◁ γ.hom ≫ (α_ i' vE (e₁ ≫ p₁)).inv =
      (α_ i' vE (e₀ ≫ p₀)).inv ≫ (i' ≫ vE) ◁ γ.hom := by
    rw [comp_whiskerLeft]; simp
  have hleft : i' ◁ vE ◁ γ.hom ≫ (α_ i' vE (e₁ ≫ p₁)).inv ≫ comp_ivE.hom ▷ (e₁ ≫ p₁) ≫
      (α_ uT' r (e₁ ≫ p₁)).hom =
      (α_ i' vE (e₀ ≫ p₀)).inv ≫ comp_ivE.hom ▷ (e₀ ≫ p₀) ≫ (α_ uT' r (e₀ ≫ p₀)).hom ≫
      uT' ◁ r ◁ γ.hom := by
    rw [reassoc_of% h0, reassoc_of% hex_ivE, comp_whiskerLeft]
    simp [Category.assoc]
  rw [reassoc_of% hleft, reassoc_of% hγ_uT']

end Abstract

end HodgeAtoms.Stack
