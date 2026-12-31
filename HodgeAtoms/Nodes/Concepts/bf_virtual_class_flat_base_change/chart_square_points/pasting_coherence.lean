module

public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

set_option autoImplicit false

open CategoryTheory Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- Abstract bicategory coherence for the pasting condition of a `RelativeChartSquare` obtained
from a 2-cell into a 2-fibre product `F` (such as `X ×_S S'`). Given the two lift 2-cells
`hL` (for `X' ⟶ F`) and `hφ` (for `U_B ⟶ F`), a 2-isomorphism `cV : toX' ≫ L ≅ hV ≫ φUB`,
and a cube coherence `hcube` among the scheme-level comparison 2-isomorphisms, the `e`-side
pasting composite equals the chart-square-side pasting composite. -/
theorem chartSquare_pasting_bicategory {B : Type*} [Bicategory B]
    {U' P' V UB P₁ U P X' X S' S F : B}
    {p : X ⟶ S} {p' : X' ⟶ S'} {g : X' ⟶ X} {i : S' ⟶ S}
    {fst : F ⟶ X} {snd : F ⟶ S'} {L : X' ⟶ F} {φUB : UB ⟶ F}
    {src : U ⟶ X} {tgt : P ⟶ S} {emb : U ⟶ P}
    {tgt₁ : P₁ ⟶ S'} {r₁ : P₁ ⟶ P}
    {uP : UB ⟶ P₁} {uU : UB ⟶ U}
    {toX' : V ⟶ X'} {hV : V ⟶ UB}
    {a : U' ⟶ V} {emb' : U' ⟶ P'} {r' : P' ⟶ P₁}
    {arr : U' ⟶ U} {arr' : P' ⟶ P}
    (e : g ≫ p ≅ p' ≫ i)
    (isoF : fst ≫ p ≅ snd ≫ i)
    (liftFst : L ≫ fst ≅ g) (liftSnd : L ≫ snd ≅ p')
    (overW : emb ≫ tgt ≅ src ≫ p)
    (c₂Base : tgt₁ ≫ i ≅ r₁ ≫ tgt)
    (hcompUB : uP ≫ r₁ ≅ uU ≫ emb)
    (φFst : φUB ≫ fst ≅ uU ≫ src) (φSnd : φUB ≫ snd ≅ uP ≫ tgt₁)
    (cV : toX' ≫ L ≅ hV ≫ φUB)
    (hcomp' : emb' ≫ r' ≅ a ≫ (hV ≫ uP))
    (hH : a ≫ (hV ≫ uU) ≅ arr)
    (hR : r' ≫ r₁ ≅ arr')
    (hcomp : emb' ≫ arr' ≅ arr ≫ emb)
    (hL : L ◁ isoF.hom =
      (α_ L fst p).inv ≫ liftFst.hom ▷ p ≫ e.hom ≫ liftSnd.inv ▷ i ≫ (α_ L snd i).hom)
    (hφ : φUB ◁ isoF.hom =
      (α_ φUB fst p).inv ≫ φFst.hom ▷ p ≫
        (α_ uU src p ≪≫
          Bicategory.whiskerLeftIso uU overW.symm ≪≫
          (α_ uU emb tgt).symm ≪≫
          Bicategory.whiskerRightIso hcompUB.symm tgt ≪≫
          α_ uP r₁ tgt ≪≫
          Bicategory.whiskerLeftIso uP c₂Base.symm ≪≫
          (α_ uP tgt₁ i).symm).hom ≫
        φSnd.inv ▷ i ≫ (α_ φUB snd i).hom)
    (hcube :
      Bicategory.whiskerLeftIso emb' hR.symm ≪≫
        (α_ emb' r' r₁).symm ≪≫
        Bicategory.whiskerRightIso hcomp' r₁ ≪≫
        α_ a (hV ≫ uP) r₁ ≪≫
        Bicategory.whiskerLeftIso a
          (α_ hV uP r₁ ≪≫ Bicategory.whiskerLeftIso hV hcompUB ≪≫ (α_ hV uU emb).symm) ≪≫
        (α_ a (hV ≫ uU) emb).symm ≪≫
        Bicategory.whiskerRightIso hH emb = hcomp) :
    let c₁V : toX' ≫ g ≅ hV ≫ (uU ≫ src) :=
      Bicategory.whiskerLeftIso toX' liftFst.symm ≪≫
        (α_ toX' L fst).symm ≪≫
        Bicategory.whiskerRightIso cV fst ≪≫
        α_ hV φUB fst ≪≫
        Bicategory.whiskerLeftIso hV φFst
    let overV : hV ≫ (uP ≫ tgt₁) ≅ toX' ≫ p' :=
      Bicategory.whiskerLeftIso hV φSnd.symm ≪≫
        (α_ hV φUB snd).symm ≪≫
        Bicategory.whiskerRightIso cV.symm snd ≪≫
        α_ toX' L snd ≪≫
        Bicategory.whiskerLeftIso toX' liftSnd
    let overW' : emb' ≫ (r' ≫ tgt₁) ≅ (a ≫ toX') ≫ p' :=
      (α_ emb' r' tgt₁).symm ≪≫
        Bicategory.whiskerRightIso hcomp' tgt₁ ≪≫
        α_ a (hV ≫ uP) tgt₁ ≪≫
        Bicategory.whiskerLeftIso a (α_ hV uP tgt₁ ≪≫ overV) ≪≫
        (α_ a toX' p').symm
    let c₁ : (a ≫ toX') ≫ g ≅ arr ≫ src :=
      α_ a toX' g ≪≫
        Bicategory.whiskerLeftIso a (c₁V ≪≫ (α_ hV uU src).symm) ≪≫
        (α_ a (hV ≫ uU) src).symm ≪≫
        Bicategory.whiskerRightIso hH src
    let c₂ : (r' ≫ tgt₁) ≫ i ≅ arr' ≫ tgt :=
      α_ r' tgt₁ i ≪≫
        Bicategory.whiskerLeftIso r' c₂Base ≪≫
        (α_ r' r₁ tgt).symm ≪≫
        Bicategory.whiskerRightIso hR tgt
    (Bicategory.whiskerRightIso overW' i ≪≫
      α_ (a ≫ toX') p' i ≪≫
      Bicategory.whiskerLeftIso (a ≫ toX') e.symm ≪≫
      (α_ (a ≫ toX') g p).symm)
    =
    (α_ emb' (r' ≫ tgt₁) i ≪≫
      Bicategory.whiskerLeftIso emb' c₂ ≪≫
      (α_ emb' arr' tgt).symm ≪≫
      Bicategory.whiskerRightIso hcomp tgt ≪≫
      α_ arr emb tgt ≪≫
      Bicategory.whiskerLeftIso arr overW ≪≫
      (α_ arr src p).symm ≪≫
      Bicategory.whiskerRightIso c₁.symm p) := by
  intro c₁V overV overW' c₁ c₂
  let ψUB : (uU ≫ src) ≫ p ≅ (uP ≫ tgt₁) ≫ i :=
    α_ uU src p ≪≫
      Bicategory.whiskerLeftIso uU overW.symm ≪≫
      (α_ uU emb tgt).symm ≪≫
      Bicategory.whiskerRightIso hcompUB.symm tgt ≪≫
      α_ uP r₁ tgt ≪≫
      Bicategory.whiskerLeftIso uP c₂Base.symm ≪≫
      (α_ uP tgt₁ i).symm
  -- Step 1: Interchange law for `cV` and `isoF` relates `e` and `ψUB` via `c₁V` and `overV`.
  have hcore_fwd :
      (c₁V.hom ▷ p) ≫ (α_ hV (uU ≫ src) p).hom ≫ (hV ◁ ψUB.hom) ≫ (α_ hV (uP ≫ tgt₁) i).inv =
      (α_ toX' g p).hom ≫ (toX' ◁ e.hom) ≫ (α_ toX' p' i).inv ≫ (overV.inv ▷ i) := by
    have hφ' : φFst.hom ▷ p ≫ ψUB.hom =
        (α_ φUB fst p).hom ≫ (φUB ◁ isoF.hom) ≫ (α_ φUB snd i).inv ≫ φSnd.hom ▷ i := by
      rw [hφ]
      simp [ψUB, Category.assoc]
    have hex : (cV.hom ▷ (fst ≫ p)) ≫ ((hV ≫ φUB) ◁ isoF.hom) =
        ((toX' ≫ L) ◁ isoF.hom) ≫ (cV.hom ▷ (snd ≫ i)) :=
      (Bicategory.whisker_exchange cV.hom isoF.hom).symm
    dsimp only [c₁V, overV]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Bicategory.comp_whiskerRight, Category.assoc]
    have hstep1 :
        ((hV ◁ φFst.hom) ▷ p) ≫ (α_ hV (uU ≫ src) p).hom ≫ (hV ◁ ψUB.hom) ≫
          (α_ hV (uP ≫ tgt₁) i).inv =
        (α_ hV (φUB ≫ fst) p).hom ≫
          (hV ◁ (α_ φUB fst p).hom) ≫
          (hV ◁ (φUB ◁ isoF.hom)) ≫
          (hV ◁ (α_ φUB snd i).inv) ≫
          (hV ◁ (φSnd.hom ▷ i)) ≫
          (α_ hV (uP ≫ tgt₁) i).inv := by
      calc ((hV ◁ φFst.hom) ▷ p) ≫ (α_ hV (uU ≫ src) p).hom ≫ (hV ◁ ψUB.hom) ≫
              (α_ hV (uP ≫ tgt₁) i).inv
          = ((α_ hV (φUB ≫ fst) p).hom ≫ (hV ◁ (φFst.hom ▷ p))) ≫ (hV ◁ ψUB.hom) ≫
              (α_ hV (uP ≫ tgt₁) i).inv := by
            rw [← Category.assoc ((hV ◁ φFst.hom) ▷ p)]
            congr 1
            bicategory
        _ = (α_ hV (φUB ≫ fst) p).hom ≫ (hV ◁ (φFst.hom ▷ p ≫ ψUB.hom)) ≫
              (α_ hV (uP ≫ tgt₁) i).inv := by
            simp only [Category.assoc, Bicategory.whiskerLeft_comp]
        _ = _ := by
            rw [hφ']
            simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    rw [hstep1]
    have hstep2 : ∀ {Z : V ⟶ S} (rest : hV ≫ (φUB ≫ (snd ≫ i)) ⟶ Z),
        ((cV.hom ▷ fst) ▷ p) ≫ ((α_ hV φUB fst).hom ▷ p) ≫ (α_ hV (φUB ≫ fst) p).hom ≫
          (hV ◁ (α_ φUB fst p).hom) ≫ (hV ◁ (φUB ◁ isoF.hom)) ≫ rest =
        (α_ (toX' ≫ L) fst p).hom ≫
          ((toX' ≫ L) ◁ isoF.hom) ≫
          (cV.hom ▷ (snd ≫ i)) ≫
          (α_ hV φUB (snd ≫ i)).hom ≫ rest := by
      intro Z rest
      have ha1 : ((cV.hom ▷ fst) ▷ p) ≫ ((α_ hV φUB fst).hom ▷ p) ≫ (α_ hV (φUB ≫ fst) p).hom ≫
            (hV ◁ (α_ φUB fst p).hom) =
          (α_ (toX' ≫ L) fst p).hom ≫ (cV.hom ▷ (fst ≫ p)) ≫ (α_ hV φUB (fst ≫ p)).hom := by
        bicategory
      have ha2 : (α_ hV φUB (fst ≫ p)).hom ≫ (hV ◁ (φUB ◁ isoF.hom)) =
          ((hV ≫ φUB) ◁ isoF.hom) ≫ (α_ hV φUB (snd ≫ i)).hom := by
        rw [Bicategory.comp_whiskerLeft]
        simp [Category.assoc]
      calc ((cV.hom ▷ fst) ▷ p) ≫ ((α_ hV φUB fst).hom ▷ p) ≫ (α_ hV (φUB ≫ fst) p).hom ≫
              (hV ◁ (α_ φUB fst p).hom) ≫ (hV ◁ (φUB ◁ isoF.hom)) ≫ rest
          = (((cV.hom ▷ fst) ▷ p) ≫ ((α_ hV φUB fst).hom ▷ p) ≫ (α_ hV (φUB ≫ fst) p).hom ≫
              (hV ◁ (α_ φUB fst p).hom)) ≫ (hV ◁ (φUB ◁ isoF.hom)) ≫ rest := by
            simp only [Category.assoc]
        _ = (α_ (toX' ≫ L) fst p).hom ≫ (cV.hom ▷ (fst ≫ p)) ≫
              ((α_ hV φUB (fst ≫ p)).hom ≫ (hV ◁ (φUB ◁ isoF.hom))) ≫ rest := by
            rw [ha1]
            simp only [Category.assoc]
        _ = (α_ (toX' ≫ L) fst p).hom ≫
              ((cV.hom ▷ (fst ≫ p)) ≫ ((hV ≫ φUB) ◁ isoF.hom)) ≫
              (α_ hV φUB (snd ≫ i)).hom ≫ rest := by
            rw [ha2]
            simp only [Category.assoc]
        _ = _ := by
            rw [hex]
            simp only [Category.assoc]
    rw [hstep2]
    rw [Bicategory.comp_whiskerLeft, hL]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    have hcancel : ∀ {Z : V ⟶ S} (rest : toX' ≫ (g ≫ p) ⟶ Z),
        ((toX' ◁ liftFst.inv) ▷ p) ≫ ((α_ toX' L fst).inv ▷ p) ≫ (α_ (toX' ≫ L) fst p).hom ≫
          (α_ toX' L (fst ≫ p)).hom ≫ (toX' ◁ (α_ L fst p).inv) ≫ (toX' ◁ (liftFst.hom ▷ p)) ≫
          rest =
        (α_ toX' g p).hom ≫ rest := by
      intro Z rest
      have hp : ((toX' ◁ liftFst.inv) ▷ p) ≫ ((α_ toX' L fst).inv ▷ p) ≫
            (α_ (toX' ≫ L) fst p).hom ≫ (α_ toX' L (fst ≫ p)).hom ≫
            (toX' ◁ (α_ L fst p).inv) =
          (α_ toX' g p).hom ≫ (toX' ◁ (liftFst.inv ▷ p)) := by
        bicategory
      calc ((toX' ◁ liftFst.inv) ▷ p) ≫ ((α_ toX' L fst).inv ▷ p) ≫ (α_ (toX' ≫ L) fst p).hom ≫
              (α_ toX' L (fst ≫ p)).hom ≫ (toX' ◁ (α_ L fst p).inv) ≫
              (toX' ◁ (liftFst.hom ▷ p)) ≫ rest
          = (((toX' ◁ liftFst.inv) ▷ p) ≫ ((α_ toX' L fst).inv ▷ p) ≫
              (α_ (toX' ≫ L) fst p).hom ≫ (α_ toX' L (fst ≫ p)).hom ≫
              (toX' ◁ (α_ L fst p).inv)) ≫ (toX' ◁ (liftFst.hom ▷ p)) ≫ rest := by
            simp only [Category.assoc]
        _ = (α_ toX' g p).hom ≫
              ((toX' ◁ (liftFst.inv ▷ p)) ≫ (toX' ◁ (liftFst.hom ▷ p))) ≫ rest := by
            rw [hp]
            simp only [Category.assoc]
        _ = (α_ toX' g p).hom ≫ rest := by
            rw [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight,
              Iso.inv_hom_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
              Category.id_comp]
    rw [hcancel]
    bicategory
  -- Step 2: Invert `hcore_fwd` into the exact direction needed by `sideA = sideB`.
  have hcore :
      (overV.hom ▷ i) ≫ (α_ toX' p' i).hom ≫ (toX' ◁ e.inv) ≫ (α_ toX' g p).inv =
      (α_ hV (uP ≫ tgt₁) i).hom ≫ (hV ◁ ψUB.inv) ≫ (α_ hV (uU ≫ src) p).inv ≫ (c₁V.inv ▷ p) := by
    rw [← cancel_epi (overV.inv ▷ i), ← cancel_mono (c₁V.hom ▷ p)]
    simp only [Category.assoc, Bicategory.inv_hom_whiskerRight_assoc,
      Bicategory.inv_hom_whiskerRight, Category.comp_id]
    rw [← cancel_epi ((α_ toX' g p).hom ≫ (toX' ◁ e.hom) ≫ (α_ toX' p' i).inv)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
      Category.id_comp]
    have hback :
        ((α_ toX' g p).hom ≫ (toX' ◁ e.hom) ≫ (α_ toX' p' i).inv ≫ (overV.inv ▷ i)) ≫
          (α_ hV (uP ≫ tgt₁) i).hom ≫ (hV ◁ ψUB.inv) ≫ (α_ hV (uU ≫ src) p).inv =
        c₁V.hom ▷ p := by
      rw [← hcore_fwd]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
        ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
        Category.id_comp]
    simpa only [Category.assoc] using hback.symm
  -- Step 3: Assemble `sideA = sideB` from `hcore` and `hcube`, abstracting `c₁V` and `overV`.
  have hstep3 : ∀ (c₁V' : toX' ≫ g ≅ hV ≫ (uU ≫ src)) (overV' : hV ≫ (uP ≫ tgt₁) ≅ toX' ≫ p'),
      ((overV'.hom ▷ i) ≫ (α_ toX' p' i).hom ≫ (toX' ◁ e.inv) ≫ (α_ toX' g p).inv =
        (α_ hV (uP ≫ tgt₁) i).hom ≫ (hV ◁ ψUB.inv) ≫ (α_ hV (uU ≫ src) p).inv ≫
          (c₁V'.inv ▷ p)) →
      (Bicategory.whiskerRightIso
          ((α_ emb' r' tgt₁).symm ≪≫ Bicategory.whiskerRightIso hcomp' tgt₁ ≪≫
            α_ a (hV ≫ uP) tgt₁ ≪≫ Bicategory.whiskerLeftIso a (α_ hV uP tgt₁ ≪≫ overV') ≪≫
            (α_ a toX' p').symm) i ≪≫
        α_ (a ≫ toX') p' i ≪≫
        Bicategory.whiskerLeftIso (a ≫ toX') e.symm ≪≫
        (α_ (a ≫ toX') g p).symm)
      =
      (α_ emb' (r' ≫ tgt₁) i ≪≫
        Bicategory.whiskerLeftIso emb' c₂ ≪≫
        (α_ emb' arr' tgt).symm ≪≫
        Bicategory.whiskerRightIso hcomp tgt ≪≫
        α_ arr emb tgt ≪≫
        Bicategory.whiskerLeftIso arr overW ≪≫
        (α_ arr src p).symm ≪≫
        Bicategory.whiskerRightIso
          (α_ a toX' g ≪≫ Bicategory.whiskerLeftIso a (c₁V' ≪≫ (α_ hV uU src).symm) ≪≫
            (α_ a (hV ≫ uU) src).symm ≪≫ Bicategory.whiskerRightIso hH src).symm p) := by
    intro c₁V' overV' hcore'
    apply Iso.ext
    have hcube_hom : hcomp.hom =
        (emb' ◁ hR.inv) ≫ (α_ emb' r' r₁).inv ≫ (hcomp'.hom ▷ r₁) ≫
          (α_ a (hV ≫ uP) r₁).hom ≫
          (a ◁ ((α_ hV uP r₁).hom ≫ (hV ◁ hcompUB.hom) ≫ (α_ hV uU emb).inv)) ≫
          (α_ a (hV ≫ uU) emb).inv ≫ (hH.hom ▷ emb) := by
      rw [← hcube]
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom]
    dsimp only [c₂]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [hcube_hom]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    -- Rewrite LHS tail using `hcore'`.
    have ha_core :
        ((a ◁ overV'.hom) ▷ i) ≫ ((α_ a toX' p').inv ▷ i) ≫ (α_ (a ≫ toX') p' i).hom ≫
          ((a ≫ toX') ◁ e.inv) ≫ (α_ (a ≫ toX') g p).inv =
        (α_ a (hV ≫ (uP ≫ tgt₁)) i).hom ≫
          (a ◁ ((α_ hV (uP ≫ tgt₁) i).hom ≫ (hV ◁ ψUB.inv) ≫ (α_ hV (uU ≫ src) p).inv ≫
            (c₁V'.inv ▷ p))) ≫
          (α_ a (toX' ≫ g) p).inv ≫ ((α_ a toX' g).inv ▷ p) := by
      rw [← hcore']
      simp only [Bicategory.whiskerLeft_comp, Category.assoc]
      bicategory
    rw [ha_core]
    -- Cancel `hR.hom` with `hR.inv` on the RHS.
    have hR_cancel : ∀ {Z : U' ⟶ S} (rest : ((emb' ≫ r') ≫ r₁) ≫ tgt ⟶ Z),
        (emb' ◁ (hR.hom ▷ tgt)) ≫ (α_ emb' arr' tgt).inv ≫ ((emb' ◁ hR.inv) ▷ tgt) ≫
          ((α_ emb' r' r₁).inv ▷ tgt) ≫ rest =
        (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((α_ emb' r' r₁).inv ▷ tgt) ≫ rest := by
      intro Z rest
      have hr : (emb' ◁ (hR.hom ▷ tgt)) ≫ (α_ emb' arr' tgt).inv ≫ ((emb' ◁ hR.inv) ▷ tgt) =
          (α_ emb' (r' ≫ r₁) tgt).inv := by
        have h1 : (emb' ◁ (hR.hom ▷ tgt)) ≫ (α_ emb' arr' tgt).inv =
            (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((emb' ◁ hR.hom) ▷ tgt) := by bicategory
        rw [← Category.assoc, h1, Category.assoc, ← Bicategory.comp_whiskerRight,
          ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
          Bicategory.id_whiskerRight, Category.comp_id]
      calc (emb' ◁ (hR.hom ▷ tgt)) ≫ (α_ emb' arr' tgt).inv ≫ ((emb' ◁ hR.inv) ▷ tgt) ≫
              ((α_ emb' r' r₁).inv ▷ tgt) ≫ rest
          = ((emb' ◁ (hR.hom ▷ tgt)) ≫ (α_ emb' arr' tgt).inv ≫ ((emb' ◁ hR.inv) ▷ tgt)) ≫
              ((α_ emb' r' r₁).inv ▷ tgt) ≫ rest := by simp only [Category.assoc]
        _ = _ := by rw [hr]
    rw [hR_cancel]
    -- Slide `hH.hom` past `overW.hom` and cancel with `hH.inv` on the RHS.
    have hH_cancel : ∀ {Z : U' ⟶ S} (rest : ((a ≫ (hV ≫ uU)) ≫ src) ≫ p ⟶ Z),
        ((hH.hom ▷ emb) ▷ tgt) ≫ (α_ arr emb tgt).hom ≫ (arr ◁ overW.hom) ≫
          (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p) ≫ rest =
        (α_ (a ≫ (hV ≫ uU)) emb tgt).hom ≫ ((a ≫ (hV ≫ uU)) ◁ overW.hom) ≫
          (α_ (a ≫ (hV ≫ uU)) src p).inv ≫ rest := by
      intro Z rest
      have hh : ((hH.hom ▷ emb) ▷ tgt) ≫ (α_ arr emb tgt).hom ≫ (arr ◁ overW.hom) ≫
            (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p) =
          (α_ (a ≫ (hV ≫ uU)) emb tgt).hom ≫ ((a ≫ (hV ≫ uU)) ◁ overW.hom) ≫
            (α_ (a ≫ (hV ≫ uU)) src p).inv := by
        have h1 : ((hH.hom ▷ emb) ▷ tgt) ≫ (α_ arr emb tgt).hom =
            (α_ (a ≫ (hV ≫ uU)) emb tgt).hom ≫ (hH.hom ▷ (emb ≫ tgt)) := by bicategory
        have h2 : (hH.hom ▷ (emb ≫ tgt)) ≫ (arr ◁ overW.hom) =
            ((a ≫ (hV ≫ uU)) ◁ overW.hom) ≫ (hH.hom ▷ (src ≫ p)) :=
          (Bicategory.whisker_exchange hH.hom overW.hom).symm
        have h3 : (hH.hom ▷ (src ≫ p)) ≫ (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p) =
            (α_ (a ≫ (hV ≫ uU)) src p).inv := by
          have h3a : (hH.hom ▷ (src ≫ p)) ≫ (α_ arr src p).inv =
              (α_ (a ≫ (hV ≫ uU)) src p).inv ≫ ((hH.hom ▷ src) ▷ p) := by bicategory
          rw [← Category.assoc, h3a, Category.assoc, ← Bicategory.comp_whiskerRight,
            ← Bicategory.comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight,
            Bicategory.id_whiskerRight, Category.comp_id]
        calc ((hH.hom ▷ emb) ▷ tgt) ≫ (α_ arr emb tgt).hom ≫ (arr ◁ overW.hom) ≫
                (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p)
            = (((hH.hom ▷ emb) ▷ tgt) ≫ (α_ arr emb tgt).hom) ≫ (arr ◁ overW.hom) ≫
                (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p) := by simp only [Category.assoc]
          _ = (α_ (a ≫ (hV ≫ uU)) emb tgt).hom ≫
                ((hH.hom ▷ (emb ≫ tgt)) ≫ (arr ◁ overW.hom)) ≫
                (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p) := by
              rw [h1]; simp only [Category.assoc]
          _ = (α_ (a ≫ (hV ≫ uU)) emb tgt).hom ≫ ((a ≫ (hV ≫ uU)) ◁ overW.hom) ≫
                ((hH.hom ▷ (src ≫ p)) ≫ (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p)) := by
              rw [h2]; simp only [Category.assoc]
          _ = _ := by rw [h3]
      calc ((hH.hom ▷ emb) ▷ tgt) ≫ (α_ arr emb tgt).hom ≫ (arr ◁ overW.hom) ≫
              (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p) ≫ rest
          = (((hH.hom ▷ emb) ▷ tgt) ≫ (α_ arr emb tgt).hom ≫ (arr ◁ overW.hom) ≫
              (α_ arr src p).inv ≫ ((hH.inv ▷ src) ▷ p)) ≫ rest := by simp only [Category.assoc]
        _ = _ := by rw [hh]; simp only [Category.assoc]
    rw [hH_cancel]
    -- Also slide `c₂Base.hom` past `hcomp'.hom` on the RHS so both sides have the exact same order.
    have hslide : ∀ {Z : U' ⟶ S} (rest : ((a ≫ (hV ≫ uP)) ≫ r₁) ≫ tgt ⟶ Z),
        (α_ emb' (r' ≫ tgt₁) i).hom ≫ (emb' ◁ (α_ r' tgt₁ i).hom) ≫
          (emb' ◁ (r' ◁ c₂Base.hom)) ≫ (emb' ◁ (α_ r' r₁ tgt).inv) ≫
          (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((α_ emb' r' r₁).inv ▷ tgt) ≫
          ((hcomp'.hom ▷ r₁) ▷ tgt) ≫ rest =
        ((α_ emb' r' tgt₁).inv ▷ i) ≫ ((hcomp'.hom ▷ tgt₁) ▷ i) ≫
          (α_ (a ≫ (hV ≫ uP)) tgt₁ i).hom ≫ ((a ≫ (hV ≫ uP)) ◁ c₂Base.hom) ≫
          (α_ (a ≫ (hV ≫ uP)) r₁ tgt).inv ≫ rest := by
      intro Z rest
      have hs : (α_ emb' (r' ≫ tgt₁) i).hom ≫ (emb' ◁ (α_ r' tgt₁ i).hom) ≫
            (emb' ◁ (r' ◁ c₂Base.hom)) ≫ (emb' ◁ (α_ r' r₁ tgt).inv) ≫
            (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((α_ emb' r' r₁).inv ▷ tgt) ≫
            ((hcomp'.hom ▷ r₁) ▷ tgt) =
          ((α_ emb' r' tgt₁).inv ▷ i) ≫ ((hcomp'.hom ▷ tgt₁) ▷ i) ≫
            (α_ (a ≫ (hV ≫ uP)) tgt₁ i).hom ≫ ((a ≫ (hV ≫ uP)) ◁ c₂Base.hom) ≫
            (α_ (a ≫ (hV ≫ uP)) r₁ tgt).inv := by
        have h1 : (α_ emb' (r' ≫ tgt₁) i).hom ≫ (emb' ◁ (α_ r' tgt₁ i).hom) ≫
              (emb' ◁ (r' ◁ c₂Base.hom)) ≫ (emb' ◁ (α_ r' r₁ tgt).inv) ≫
              (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((α_ emb' r' r₁).inv ▷ tgt) =
            ((α_ emb' r' tgt₁).inv ▷ i) ≫ (α_ (emb' ≫ r') tgt₁ i).hom ≫
              ((emb' ≫ r') ◁ c₂Base.hom) ≫ (α_ (emb' ≫ r') r₁ tgt).inv := by
          bicategory
        have h2 : ((emb' ≫ r') ◁ c₂Base.hom) ≫ (α_ (emb' ≫ r') r₁ tgt).inv ≫
              ((hcomp'.hom ▷ r₁) ▷ tgt) =
            (hcomp'.hom ▷ (tgt₁ ≫ i)) ≫ ((a ≫ (hV ≫ uP)) ◁ c₂Base.hom) ≫
              (α_ (a ≫ (hV ≫ uP)) r₁ tgt).inv := by
          have h2a : (α_ (emb' ≫ r') r₁ tgt).inv ≫ ((hcomp'.hom ▷ r₁) ▷ tgt) =
              (hcomp'.hom ▷ (r₁ ≫ tgt)) ≫ (α_ (a ≫ (hV ≫ uP)) r₁ tgt).inv := by bicategory
          rw [h2a, ← Category.assoc, Bicategory.whisker_exchange hcomp'.hom c₂Base.hom,
            Category.assoc]
        calc (α_ emb' (r' ≫ tgt₁) i).hom ≫ (emb' ◁ (α_ r' tgt₁ i).hom) ≫
                (emb' ◁ (r' ◁ c₂Base.hom)) ≫ (emb' ◁ (α_ r' r₁ tgt).inv) ≫
                (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((α_ emb' r' r₁).inv ▷ tgt) ≫
                ((hcomp'.hom ▷ r₁) ▷ tgt)
            = ((α_ emb' (r' ≫ tgt₁) i).hom ≫ (emb' ◁ (α_ r' tgt₁ i).hom) ≫
                (emb' ◁ (r' ◁ c₂Base.hom)) ≫ (emb' ◁ (α_ r' r₁ tgt).inv) ≫
                (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((α_ emb' r' r₁).inv ▷ tgt)) ≫
                ((hcomp'.hom ▷ r₁) ▷ tgt) := by simp only [Category.assoc]
          _ = ((α_ emb' r' tgt₁).inv ▷ i) ≫ (α_ (emb' ≫ r') tgt₁ i).hom ≫
                (((emb' ≫ r') ◁ c₂Base.hom) ≫ (α_ (emb' ≫ r') r₁ tgt).inv ≫
                ((hcomp'.hom ▷ r₁) ▷ tgt)) := by rw [h1]; simp only [Category.assoc]
          _ = ((α_ emb' r' tgt₁).inv ▷ i) ≫
                ((α_ (emb' ≫ r') tgt₁ i).hom ≫ (hcomp'.hom ▷ (tgt₁ ≫ i))) ≫
                ((a ≫ (hV ≫ uP)) ◁ c₂Base.hom) ≫ (α_ (a ≫ (hV ≫ uP)) r₁ tgt).inv := by
              rw [h2]; simp only [Category.assoc]
          _ = _ := by
              have h3 : (α_ (emb' ≫ r') tgt₁ i).hom ≫ (hcomp'.hom ▷ (tgt₁ ≫ i)) =
                  ((hcomp'.hom ▷ tgt₁) ▷ i) ≫ (α_ (a ≫ (hV ≫ uP)) tgt₁ i).hom := by bicategory
              rw [h3]; simp only [Category.assoc]
      calc (α_ emb' (r' ≫ tgt₁) i).hom ≫ (emb' ◁ (α_ r' tgt₁ i).hom) ≫
              (emb' ◁ (r' ◁ c₂Base.hom)) ≫ (emb' ◁ (α_ r' r₁ tgt).inv) ≫
              (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((α_ emb' r' r₁).inv ▷ tgt) ≫
              ((hcomp'.hom ▷ r₁) ▷ tgt) ≫ rest
          = ((α_ emb' (r' ≫ tgt₁) i).hom ≫ (emb' ◁ (α_ r' tgt₁ i).hom) ≫
              (emb' ◁ (r' ◁ c₂Base.hom)) ≫ (emb' ◁ (α_ r' r₁ tgt).inv) ≫
              (α_ emb' (r' ≫ r₁) tgt).inv ≫ ((α_ emb' r' r₁).inv ▷ tgt) ≫
              ((hcomp'.hom ▷ r₁) ▷ tgt)) ≫ rest := by simp only [Category.assoc]
        _ = _ := by rw [hs]; simp only [Category.assoc]
    rw [hslide]
    dsimp only [ψUB]
    simp only [Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeft_comp, Category.assoc]
    bicategory
  exact hstep3 c₁V overV hcore

end HodgeAtoms.Stack
