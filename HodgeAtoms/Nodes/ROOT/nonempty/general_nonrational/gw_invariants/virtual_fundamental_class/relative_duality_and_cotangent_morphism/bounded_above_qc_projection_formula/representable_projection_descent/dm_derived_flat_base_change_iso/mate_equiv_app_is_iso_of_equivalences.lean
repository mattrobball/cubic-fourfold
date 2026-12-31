module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence
import StacksFrontier.CategoryTheory.Adjunction.MateEquivalenceConjugation
import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.SupportedPullbackBaseChangeDegreewise
import StacksFrontier.CategoryTheory.Adjunction.ConjugateCompTransfer

public section

open CategoryTheory CategoryTheory.Functor

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ v₁' v₂' v₃' v₄' u₁ u₂ u₃ u₄ u₁' u₂' u₃' u₄'

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {F : Type u₄} [Category.{v₄} F]
  {C' : Type u₁'} [Category.{v₁'} C'] {D' : Type u₂'} [Category.{v₂'} D']
  {E' : Type u₃'} [Category.{v₃'} E'] {F' : Type u₄'} [Category.{v₄'} F']
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  {G' : C' ⥤ E'} {H' : D' ⥤ F'} {L₁' : C' ⥤ D'} {R₁' : D' ⥤ C'} {L₂' : E' ⥤ F'} {R₂' : F' ⥤ E'}
  (eC : C ≌ C') (eD : D ≌ D') (eE : E ≌ E') (eF : F ≌ F')
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₁' : L₁' ⊣ R₁') (adj₂' : L₂' ⊣ R₂')
  (ιG : G ⋙ eE.functor ≅ eC.functor ⋙ G')
  (ιH : H ⋙ eF.functor ≅ eD.functor ⋙ H')
  (ιL₁ : L₁ ⋙ eD.functor ≅ eC.functor ⋙ L₁')
  (ιL₂ : L₂ ⋙ eF.functor ≅ eE.functor ⋙ L₂')
  (α : TwoSquare G L₁ L₂ H) (α' : TwoSquare G' L₁' L₂' H')

theorem mateEquiv_app_isIso_iff_of_equivalences
    (hα : (associator G L₂ eF.functor).inv ≫ whiskerRight α eF.functor ≫
            (associator L₁ H eF.functor).hom ≫ whiskerLeft L₁ ιH.hom ≫
              (associator L₁ eD.functor H').inv ≫ whiskerRight ιL₁.hom H' ≫
                (associator eC.functor L₁' H').hom
          = whiskerLeft G ιL₂.hom ≫ (associator G eE.functor L₂').inv ≫
              whiskerRight ιG.hom L₂' ≫ (associator eC.functor G' L₂').hom ≫
                whiskerLeft eC.functor α')
    (d : D) :
    IsIso ((mateEquiv adj₁ adj₂ α).app d) ↔
      IsIso ((mateEquiv adj₁' adj₂' α').app (eD.functor.obj d)) := by
  -- The two adjunctions conjugated to the primed categories.
  let adjC₁ := eC.symm.toAdjunction.comp (adj₁.comp eD.toAdjunction)
  let adjC₂ := eE.symm.toAdjunction.comp (adj₂.comp eF.toAdjunction)
  let ℓ₁ : (eC.inverse ⋙ L₁ ⋙ eD.functor) ≅ L₁' :=
    { hom := (associator eC.inverse L₁ eD.functor).hom ≫ whiskerLeft eC.inverse ιL₁.hom ≫
        (associator eC.inverse eC.functor L₁').inv ≫ whiskerRight eC.counitIso.hom L₁' ≫
        (leftUnitor L₁').hom
      inv := (leftUnitor L₁').inv ≫ whiskerRight eC.counitIso.inv L₁' ≫
        (associator eC.inverse eC.functor L₁').hom ≫ whiskerLeft eC.inverse ιL₁.inv ≫
        (associator eC.inverse L₁ eD.functor).inv
      hom_inv_id := by cat_disch
      inv_hom_id := by cat_disch }
  let ℓ₂ : (eE.inverse ⋙ L₂ ⋙ eF.functor) ≅ L₂' :=
    { hom := (associator eE.inverse L₂ eF.functor).hom ≫ whiskerLeft eE.inverse ιL₂.hom ≫
        (associator eE.inverse eE.functor L₂').inv ≫ whiskerRight eE.counitIso.hom L₂' ≫
        (leftUnitor L₂').hom
      inv := (leftUnitor L₂').inv ≫ whiskerRight eE.counitIso.inv L₂' ≫
        (associator eE.inverse eE.functor L₂').hom ≫ whiskerLeft eE.inverse ιL₂.inv ≫
        (associator eE.inverse L₂ eF.functor).inv
      hom_inv_id := by cat_disch
      inv_hom_id := by cat_disch }
  let eG : (eC.inverse ⋙ G ⋙ eE.functor) ≅ G' :=
    { hom := whiskerLeft eC.inverse ιG.hom ≫ (associator eC.inverse eC.functor G').inv ≫
        whiskerRight eC.counitIso.hom G' ≫ (leftUnitor G').hom
      inv := (leftUnitor G').inv ≫ whiskerRight eC.counitIso.inv G' ≫
        (associator eC.inverse eC.functor G').hom ≫ whiskerLeft eC.inverse ιG.inv
      hom_inv_id := by cat_disch
      inv_hom_id := by cat_disch }
  let eH : (eD.inverse ⋙ H ⋙ eF.functor) ≅ H' :=
    { hom := whiskerLeft eD.inverse ιH.hom ≫ (associator eD.inverse eD.functor H').inv ≫
        whiskerRight eD.counitIso.hom H' ≫ (leftUnitor H').hom
      inv := (leftUnitor H').inv ≫ whiskerRight eD.counitIso.inv H' ≫
        (associator eD.inverse eD.functor H').hom ≫ whiskerLeft eD.inverse ιH.inv
      hom_inv_id := by cat_disch
      inv_hom_id := by cat_disch }
  -- Componentwise form of the hypothesis on `α` and `α'`.
  have hαx : ∀ x : C, eF.functor.map (α.app x) ≫ ιH.hom.app (L₁.obj x) ≫
      H'.map (ιL₁.hom.app x) =
      ιL₂.hom.app (G.obj x) ≫ L₂'.map (ιG.hom.app x) ≫ α'.app (eC.functor.obj x) := by
    intro x
    have h := congrArg (fun τ => τ.app x) hα
    simpa only [NatTrans.comp_app, Functor.comp_obj, Functor.id_obj,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map,
      associator_hom_app, associator_inv_app, Category.comp_id, Category.id_comp,
      Functor.map_id, NatTrans.id_app] using h
  -- `α'` is the conjugate of `α` by the four equivalences and the given isomorphisms.
  have hα₂ : ∀ a : C',
      α'.app a = ℓ₂.inv.app (G'.obj a) ≫
        (eE.inverse ⋙ L₂ ⋙ eF.functor).map (eG.inv.app a) ≫
        (Stacks.CategoryTheory.Equivalence.twoSquareConjLeft eC eD eE eF α).app a ≫
        eH.hom.app ((eC.inverse ⋙ L₁ ⋙ eD.functor).obj a) ≫
        H'.map (ℓ₁.hom.app a) := by
    intro a
    let x0 := eC.inverse.obj a
    let c := eC.counitIso.app a
    let Biso : eF.functor.obj (L₂.obj (G.obj x0)) ≅ L₂'.obj (G'.obj (eC.functor.obj x0)) :=
      (ιL₂.app (G.obj x0)).trans (L₂'.mapIso (ιG.app x0))
    have hNat := (α').naturality c.hom
    have hNat' : L₂'.map (G'.map c.hom) ≫ α'.app a =
        α'.app (eC.functor.obj x0) ≫ H'.map (L₁'.map c.hom) := by
      simpa using hNat
    have hAlpha : α'.app a = (L₂'.mapIso (G'.mapIso c)).inv ≫
        α'.app (eC.functor.obj x0) ≫ H'.map (L₁'.map c.hom) := by
      calc
        α'.app a = (L₂'.mapIso (G'.mapIso c)).inv ≫
            ((L₂'.mapIso (G'.mapIso c)).hom ≫ α'.app a) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = (L₂'.mapIso (G'.mapIso c)).inv ≫
            (α'.app (eC.functor.obj x0) ≫ H'.map (L₁'.map c.hom)) := by
          rw [show (L₂'.mapIso (G'.mapIso c)).hom = L₂'.map (G'.map c.hom) from rfl,
            hNat']
    have hx := hαx x0
    have hx'' : eF.functor.map (α.app x0) ≫ ιH.hom.app (L₁.obj x0) ≫
        H'.map (ιL₁.hom.app x0) = Biso.hom ≫ α'.app (eC.functor.obj x0) := by
      simpa only [Biso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc] using hx
    have hx' : α'.app (eC.functor.obj x0) = Biso.inv ≫
        (eF.functor.map (α.app x0) ≫ ιH.hom.app (L₁.obj x0) ≫
          H'.map (ιL₁.hom.app x0)) := by
      calc
        α'.app (eC.functor.obj x0) =
            Biso.inv ≫ (Biso.hom ≫ α'.app (eC.functor.obj x0)) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = Biso.inv ≫ (eF.functor.map (α.app x0) ≫ ιH.hom.app (L₁.obj x0) ≫
            H'.map (ιL₁.hom.app x0)) := by rw [hx'']
    have hC : c.inv = eC.counitIso.inv.app a := rfl
    -- Component formulas for the four comparison isomorphisms.
    have hℓ₂ : ℓ₂.inv.app (G'.obj a) =
        L₂'.map (eE.counitIso.inv.app (G'.obj a)) ≫
          ιL₂.inv.app (eE.inverse.obj (G'.obj a)) := by
      simp only [ℓ₂, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_inv, Functor.mapIso_hom,
        NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_map, associator_hom_app, associator_inv_app, leftUnitor_hom_app,
        leftUnitor_inv_app, Category.comp_id, Category.id_comp, Category.assoc]
    have heG : eG.inv.app a = G'.map c.inv ≫ ιG.inv.app x0 := by
      simp only [eG, c, x0, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
        Iso.app_hom, Iso.app_inv, NatTrans.comp_app, Functor.comp_obj,
        Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map,
        associator_hom_app, associator_inv_app, leftUnitor_hom_app,
        leftUnitor_inv_app, Category.comp_id, Category.id_comp, Category.assoc]
    have hℓ₁ : ℓ₁.hom.app a = ιL₁.hom.app x0 ≫ L₁'.map c.hom := by
      simp only [ℓ₁, c, x0, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, Functor.comp_map, associator_hom_app,
        associator_inv_app, leftUnitor_hom_app, Category.comp_id,
        Category.id_comp, Category.assoc]
      simp
    have heH : eH.hom.app ((eC.inverse ⋙ L₁ ⋙ eD.functor).obj a) =
        ιH.hom.app (eD.inverse.obj (eD.functor.obj (L₁.obj x0))) ≫
          H'.map (eD.counitIso.hom.app (eD.functor.obj (L₁.obj x0))) := by
      simp only [eH, x0, NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, Functor.comp_map, associator_hom_app, associator_inv_app,
        leftUnitor_hom_app, Category.comp_id, Category.id_comp, Category.assoc]
      simp
    have hαC : (Stacks.CategoryTheory.Equivalence.twoSquareConjLeft eC eD eE eF α).app a =
        eF.functor.map (L₂.map (eE.unitIso.inv.app (G.obj x0)) ≫ α.app x0 ≫
          H.map (eD.unitIso.hom.app (L₁.obj x0))) := rfl
    rw [hαC]
    -- Split the two sides into the common middle factor `eF.map (α.app x0)`.
    have hPre : (L₂'.mapIso (G'.mapIso c)).inv ≫ Biso.inv =
        ℓ₂.inv.app (G'.obj a) ≫
          (eE.inverse ⋙ L₂ ⋙ eF.functor).map (eG.inv.app a) ≫
          eF.functor.map (L₂.map (eE.unitIso.inv.app (G.obj x0))) := by
      let h : G'.obj a ⟶ eE.functor.obj (G.obj x0) := G'.map c.inv ≫ ιG.inv.app x0
      let h' : eE.inverse.obj (G'.obj a) ⟶ G.obj x0 :=
        eE.inverse.map h ≫ eE.unitIso.inv.app (G.obj x0)
      have hL : (L₂'.mapIso (G'.mapIso c)).inv ≫ Biso.inv =
          L₂'.map h ≫ ιL₂.inv.app (G.obj x0) := by
        simp only [Biso, h, Iso.trans_inv, Functor.mapIso_inv, Functor.mapIso_hom,
          Iso.app_inv, Category.assoc, Functor.map_comp]
      have hRcomp : eF.functor.map (L₂.map (eE.inverse.map h)) ≫
          eF.functor.map (L₂.map (eE.unitIso.inv.app (G.obj x0))) =
          eF.functor.map (L₂.map h') := by
        simp only [h', ← Functor.map_comp]
      have htri : eE.counitIso.inv.app (G'.obj a) ≫ eE.functor.map h' = h := by
        simp only [h', Functor.map_comp]
        have hnatc := (eE.counitIso.inv).naturality h
        simp only [Functor.comp_map] at hnatc
        rw [← Category.assoc, ← hnatc, Category.assoc,
          ← Equivalence.counit_app_functor eE (G.obj x0), Iso.inv_hom_id_app,
          Category.comp_id]
        rfl
      have hnatL₂ := (ιL₂.inv).naturality h'
      simp only [Functor.comp_map] at hnatL₂
      have hR : ℓ₂.inv.app (G'.obj a) ≫
          (eE.inverse ⋙ L₂ ⋙ eF.functor).map (eG.inv.app a) ≫
          eF.functor.map (L₂.map (eE.unitIso.inv.app (G.obj x0))) =
          L₂'.map h ≫ ιL₂.inv.app (G.obj x0) := by
        rw [hℓ₂, heG]
        simp only [Functor.comp_map, Category.assoc]
        rw [hRcomp, ← hnatL₂, ← Category.assoc, ← Functor.map_comp, htri]
      exact hL.trans hR.symm
    have hSuf : ιH.hom.app (L₁.obj x0) ≫ H'.map (ιL₁.hom.app x0) ≫
        H'.map (L₁'.map c.hom) =
        eF.functor.map (H.map (eD.unitIso.hom.app (L₁.obj x0))) ≫
          eH.hom.app ((eC.inverse ⋙ L₁ ⋙ eD.functor).obj a) ≫
          H'.map (ℓ₁.hom.app a) := by
      let Z := L₁.obj x0
      let f := eD.unitIso.hom.app Z
      let y := eD.functor.obj Z
      have hnatH := ιH.hom.naturality f
      simp only [Functor.comp_map, Functor.comp_obj] at hnatH
      have hpref : eF.functor.map (H.map f) ≫
          ιH.hom.app (eD.inverse.obj (eD.functor.obj Z)) ≫
          H'.map (eD.counitIso.hom.app (eD.functor.obj Z)) = ιH.hom.app Z := by
        rw [← Category.assoc, hnatH, Category.assoc, ← Functor.map_comp,
          Equivalence.functor_unit_comp eD Z]
        simp
      rw [heH, hℓ₁]
      simp only [Functor.map_comp]
      rw [← hpref]
      simp only [Category.assoc]
      rfl
    rw [hAlpha, hx']
    simp only [Functor.map_comp, Category.assoc]
    conv_lhs => rw [← Category.assoc]
    rw [hPre]
    simp only [Category.assoc]
    rw [hSuf]
  -- Compare the two mates using `mateEquiv_transport_app`.
  let θ := mateEquiv adj₁ adj₂ α
  let d₁ := Adjunction.rightAdjointUniq (adjC₁.ofNatIsoLeft ℓ₁) adj₁'
  let d₂ := Adjunction.rightAdjointUniq (adjC₂.ofNatIsoLeft ℓ₂) adj₂'
  have hAdj₁ : ((adjC₁.ofNatIsoLeft ℓ₁).ofNatIsoRight d₁) = adj₁' := by
    simpa only [d₁] using
      (Stacks.CategoryTheory.eq_ofNatIsoRight_rightAdjointUniq (adjC₁.ofNatIsoLeft ℓ₁) adj₁').symm
  have hAdj₂ : ((adjC₂.ofNatIsoLeft ℓ₂).ofNatIsoRight d₂) = adj₂' := by
    simpa only [d₂] using
      (Stacks.CategoryTheory.eq_ofNatIsoRight_rightAdjointUniq (adjC₂.ofNatIsoLeft ℓ₂) adj₂').symm
  have hτ := Stacks.CategoryTheory.Equivalence.mateEquiv_twoSquareConjLeft
    eC eD eE eF adj₁ adj₂ α
  have hkey := Stacks.CategoryTheory.mateEquiv_transport_app adjC₁ adjC₂
    ℓ₁ ℓ₂ d₁ d₂ eG eH
    (Stacks.CategoryTheory.Equivalence.twoSquareConjLeft eC eD eE eF α) α' hα₂
    (eD.functor.obj d)
  rw [hAdj₁, hAdj₂, hτ] at hkey
  -- The conjugated mate at `eD d` is isomorphic to `eE` applied to the original mate at `d`.
  have hconj : IsIso ((Stacks.CategoryTheory.Equivalence.twoSquareConjRight eC eD eE eF
      θ).app (eD.functor.obj d)) ↔ IsIso (θ.app d) := by
    let t := eD.inverse.obj (eD.functor.obj d)
    let A := G.map (eC.unitIso.inv.app (R₁.obj t))
    let B := R₂.map (eF.unitIso.hom.app (H.obj t))
    have hcomp : (Stacks.CategoryTheory.Equivalence.twoSquareConjRight eC eD eE eF θ).app
        (eD.functor.obj d) = eE.functor.map (A ≫ θ.app t ≫ B) := rfl
    rw [hcomp, isIso_iff_of_reflects_iso _ eE.functor]
    have hAB : IsIso (A ≫ θ.app t ≫ B) ↔ IsIso (θ.app t) := by
      rw [isIso_comp_left_iff A, isIso_comp_right_iff (θ.app t) B]
    exact hAB.trans (NatTrans.isIso_app_iff_of_iso θ (eD.unitIso.app d)).symm
  -- Assemble.
  rw [hkey]
  let Z := eD.functor.obj d
  let central := (Stacks.CategoryTheory.Equivalence.twoSquareConjRight eC eD eE eF θ).app Z
  have hwhole : IsIso (G'.map (d₁.inv.app Z) ≫
      eG.inv.app ((eD.inverse ⋙ R₁ ⋙ eC.functor).obj Z) ≫ central ≫
      (eF.inverse ⋙ R₂ ⋙ eE.functor).map (eH.hom.app Z) ≫
      d₂.hom.app (H'.obj Z)) ↔ IsIso central := by
    rw [isIso_comp_left_iff (G'.map (d₁.inv.app Z)),
      isIso_comp_left_iff (eG.inv.app ((eD.inverse ⋙ R₁ ⋙ eC.functor).obj Z)),
      isIso_comp_right_iff central
        ((eF.inverse ⋙ R₂ ⋙ eE.functor).map (eH.hom.app Z) ≫
          d₂.hom.app (H'.obj Z))]
  change IsIso (θ.app d) ↔ IsIso (G'.map (d₁.inv.app Z) ≫
    eG.inv.app ((eD.inverse ⋙ R₁ ⋙ eC.functor).obj Z) ≫ central ≫
    (eF.inverse ⋙ R₂ ⋙ eE.functor).map (eH.hom.app Z) ≫
    d₂.hom.app (H'.obj Z))
  exact hconj.symm.trans hwhole.symm

end HodgeAtoms.Stack
