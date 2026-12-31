module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Restrict

public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.Modules

/-- Pullback and restriction identify the local frame section with the section transported
from the chart through the open immersion. -/
@[blueprint "section_zero_ideal_equality.frame_diag.frame_section_transport"]
theorem section_zero_ideal_equality_frame_diag_frame_section_transport
    {P : Scheme} (W : P.Opens)
    {Y : Scheme} (j : Y ⟶ P) [IsOpenImmersion j]
    (e : Y ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (hRange : j ''ᵁ ⊤ = W)
    (L : P.Modules) (s : Γ(L, ⊤))
    (φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ≅
      (Scheme.Modules.pullback j).obj L)
    (c : Γ(Y, ⊤))
    (hscalar :
      (ConcreteCategory.hom (Scheme.Modules.Hom.app φ.inv ⊤))
          (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ s) =
        c • (ConcreteCategory.hom (Scheme.Modules.Hom.app φ.inv ⊤))
          ((ConcreteCategory.hom (Scheme.Modules.Hom.app φ.hom ⊤)) (1 : Γ(Y, ⊤)))) :
    let FW := (Scheme.Modules.pullback W.ι).obj L
    let c1 := ((Scheme.Modules.pullbackComp e.hom W.ι).app L) ≪≫
      ((Scheme.Modules.pullbackCongr he).app L)
    let q := (Scheme.Modules.pullback e.inv).mapIso φ ≪≫
      ((Scheme.Modules.pullback e.inv).mapIso ((Scheme.Modules.pullbackCongr he).app L)).symm ≪≫
      ((Scheme.Modules.pullback e.inv).mapIso ((Scheme.Modules.pullbackComp e.hom W.ι).app L)).symm
    let hid : e.inv ≫ e.hom = 𝟙 W.toScheme := e.inv_hom_id
    let c2 := ((Scheme.Modules.pullbackComp e.inv e.hom).app FW) ≪≫
      ((Scheme.Modules.pullbackCongr hid).app FW) ≪≫
      ((Scheme.Modules.pullbackId W.toScheme).app FW)
    let localTriv :
      (show W.toScheme.Modules from SheafOfModules.unit W.toScheme.ringCatSheaf) ≅ FW :=
        (Scheme.Modules.pullbackObjUnitIso e.inv).symm ≪≫ q ≪≫ c2
    let frame : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf :=
      ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app L) ≪≫ localTriv.symm
    let g : Γ(W.toScheme, ⊤) := frame.hom.app ⊤
      ((L.restrictAppIso W.ι ⊤).inv
        (L.presheaf.map (homOfLE (show W.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op s))
    W.topIso.hom.hom g =
      (P.presheaf.map (eqToHom hRange.symm).op)
        ((j.appIso ⊤).inv c) := by
  intro FW c1 q hid c2 localTriv frame g
  let t := W.ι.pullbackSections L ⊤ s
  let u := j.pullbackSections L ⊤ s
  have hone : φ.inv.app ⊤ (φ.hom.app ⊤ (1 : Γ(Y, ⊤))) = (1 : Γ(Y, ⊤)) :=
    congr($(φ.hom_inv_id).app ⊤ (1 : Γ(Y, ⊤)))
  have hφ : φ.inv.app ⊤ u = c := by
    have hu : ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ s = u :=
      (j.pullbackSections_apply L ⊤ s).symm
    rw [hu, hone] at hscalar
    exact hscalar.trans (mul_one c)

  -- The composition comparisons identify each iterated pullback of the section.
  have hc1 : c1.hom.app ⊤ (e.hom.pullbackSections FW ⊤ t) = u := by
    have h : c1.inv.app ⊤ u = e.hom.pullbackSections FW ⊤ t :=
      Scheme.Hom.pullbackSections_comp_of_eq W.ι L e.hom he s
    rw [← h]
    exact congr($(c1.inv_hom_id).app ⊤ u)
  have hidsec : ((Scheme.Modules.pullbackId W.toScheme).inv.app FW).app ⊤ t =
      (𝟙 W.toScheme : W.toScheme ⟶ W.toScheme).pullbackSections FW ⊤ t := by
    let z : Γ((Scheme.Modules.pullback (𝟙 W.toScheme)).obj FW, ⊤) :=
      (𝟙 W.toScheme : W.toScheme ⟶ W.toScheme).pullbackSections FW ⊤ t
    have hz : ((Scheme.Modules.pullbackId W.toScheme).hom.app FW).app ⊤ z = t :=
      Scheme.Hom.pullbackSections_id FW ⊤ t
    have h1 := congrArg (fun a : (Scheme.Modules.pullback (𝟙 W.toScheme)).obj FW ⟶
      (Scheme.Modules.pullback (𝟙 W.toScheme)).obj FW ↦ a.app ⊤ z)
      ((Scheme.Modules.pullbackId W.toScheme).app FW).hom_inv_id
    simp only [Iso.app_hom, Iso.app_inv, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.Hom.id_app] at h1
    calc ((Scheme.Modules.pullbackId W.toScheme).inv.app FW).app ⊤ t
        = ((Scheme.Modules.pullbackId W.toScheme).inv.app FW).app ⊤
            (((Scheme.Modules.pullbackId W.toScheme).hom.app FW).app ⊤ z) := by rw [← hz]
      _ = (ConcreteCategory.hom (𝟙 Γ((Scheme.Modules.pullback (𝟙 W.toScheme)).obj FW, ⊤))) z :=
            (ConcreteCategory.comp_apply _ _ z).symm.trans h1
      _ = z := ConcreteCategory.id_apply z
  have hc2 : c2.inv.app ⊤ t =
      e.inv.pullbackSections _ ⊤ (e.hom.pullbackSections FW ⊤ t) := by
    change ((Scheme.Modules.pullbackComp e.inv e.hom).inv.app FW).app ⊤
      (((Scheme.Modules.pullbackCongr hid).inv.app FW).app ⊤
        (((Scheme.Modules.pullbackId W.toScheme).inv.app FW).app ⊤ t)) = _
    rw [hidsec]
    exact Scheme.Hom.pullbackSections_comp_of_eq e.hom FW e.inv hid t

  -- Naturality transports the scalar through the inverse frame and then through e.
  have hq : q.inv =
      (Scheme.Modules.pullback e.inv).map c1.hom ≫ (Scheme.Modules.pullback e.inv).map φ.inv := by
    simp only [q, c1, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Functor.mapIso_hom,
      ← Functor.map_comp]
    rfl
  have hframe : localTriv.inv.app ⊤ t = e.inv.appTop c := by
    change (Scheme.Modules.pullbackObjUnitIso e.inv).hom.app ⊤ (q.inv.app ⊤ (c2.inv.app ⊤ t)) = _
    rw [hq, hc2]
    change (Scheme.Modules.pullbackObjUnitIso e.inv).hom.app ⊤
      (((Scheme.Modules.pullback e.inv).map φ.inv).app ⊤
        (((Scheme.Modules.pullback e.inv).map c1.hom).app ⊤
          (e.inv.pullbackSections _ ⊤ (e.hom.pullbackSections FW ⊤ t)))) = _
    erw [Scheme.Hom.pullbackSections_naturality e.inv _ ⊤ c1.hom, hc1,
      Scheme.Hom.pullbackSections_naturality e.inv _ ⊤ φ.inv, hφ]
    have hunit := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε e.inv ⊤ c
    simp only [sectionsFunctor_ε] at hunit
    exact hunit

  have hg : g = e.inv.appTop c := by
    refine Eq.trans ?_ hframe
    apply congrArg (fun z ↦ localTriv.inv.app ⊤ z)
    exact (L.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv W.ι ⊤ _).trans
      ((W.ι.pullbackSectionsLE_map L ⊤ ⊤ W.ι.preimage_top.ge (homOfLE le_top) _ s).trans
        (W.ι.pullbackSectionsLE_top L s))

  -- Both expressions on W restrict along j to the original scalar c.
  have square : CommSq j e.hom (𝟙 P) W.ι := ⟨by simpa using he.symm⟩
  let r := W.topIso.hom g
  have hle : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ W := square.top_le_preimage_preimage
  have hr : j.appLE W ⊤ hle r = c := by
    refine (square.appLE_app_topIso_hom g).trans ?_
    rw [hg, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
  have hidW : ∀ f : W ⟶ W, P.presheaf.map f.op r = r := by
    intro f
    rw [Subsingleton.elim f (𝟙 W), op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  change r = (P.presheaf.map (eqToHom hRange.symm).op) ((j.appIso ⊤).inv c)
  rw [← hr, Scheme.Hom.appLE_appIso_inv_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
    ← op_comp, hidW]

end
