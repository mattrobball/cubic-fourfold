module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Abstract finite-locally-free duality equivalence along a section `s : T ⟶ P` of `π : P ⟶ T`:
given `j : L ⟶ π^* D` and `Q : π^* D^∨ ⟶ O1` linked by `pullbackDualIso π D ≫ j^∨ ≫ c = Q`,
`g^∨` intertwines `s^* Q` up to an isomorphism `O^∨ ≅ s^* O1` if and only if `s^* j` factors
through `g : O ⟶ D` up to an isomorphism `s^* L ≅ O`. -/
private theorem flf_pullback_dual_factor_iff
    {T P : Scheme.{u}} (π : P ⟶ T) (s : T ⟶ P) (hs : s ≫ π = 𝟙 T)
    (D O : FiniteLocallyFreeSheaf T) (g : O ⟶ D)
    (L O1 : FiniteLocallyFreeSheaf P)
    (j : L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj D)
    (Q : (FiniteLocallyFreeSheaf.pullback π).obj D.dual ⟶ O1)
    (c : L.dual ≅ O1)
    (hjdual : (FiniteLocallyFreeSheaf.pullbackDualIso π D).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map j.op ≫ c.hom = Q) :
    (∃ ψ : O.dual.obj ≅ (Scheme.Modules.pullback s).obj O1.obj,
      (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom ≫ ψ.hom =
        (Scheme.Modules.pullbackId T).inv.app D.dual.obj ≫
          (Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs).inv.app D.dual.obj ≫
          (Scheme.Modules.pullback s).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π D.dual).symm ≫ Q.hom)) ↔
    (∃ w : (Scheme.Modules.pullback s).obj L.obj ≅ O.obj,
      (Scheme.Modules.pullback s).map
          (j.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π D)) ≫
        (Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs ≪≫
          Scheme.Modules.pullbackId T).hom.app D.obj =
        w.hom ≫ g.hom) := by
  let pullCongr {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
      (E : FiniteLocallyFreeSheaf Y) :
      (FiniteLocallyFreeSheaf.pullback f₁).obj E ≅ (FiniteLocallyFreeSheaf.pullback f₂).obj E :=
    eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) h)
  have pullCongr_hom_hom {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
      (E : FiniteLocallyFreeSheaf Y) :
      (pullCongr h E).hom.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f₁ E) ≫
          (Scheme.Modules.pullbackCongr h).hom.app E.obj ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f₂ E).symm := by
    subst h
    simp [pullCongr, Scheme.Modules.pullbackCongr]
  have pullCongr_inv_hom {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
      (E : FiniteLocallyFreeSheaf Y) :
      (pullCongr h E).inv.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f₂ E) ≫
          (Scheme.Modules.pullbackCongr h).inv.app E.obj ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f₁ E).symm := by
    subst h
    simp [pullCongr, Scheme.Modules.pullbackCongr]
  have pullbackDualIso_congr {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
      (E : FiniteLocallyFreeSheaf Y) :
      (pullCongr h E.dual).inv ≫ (FiniteLocallyFreeSheaf.pullbackDualIso f₁ E).hom =
        (FiniteLocallyFreeSheaf.pullbackDualIso f₂ E).hom ≫
          (FiniteLocallyFreeSheaf.dualIsoOfIso (pullCongr h E)).hom := by
    subst h
    simp only [pullCongr, eqToIso_refl, Iso.refl_inv, FiniteLocallyFreeSheaf.dualIsoOfIso_hom,
      Iso.refl_hom, op_id, Category.id_comp]
    have hmap : (FiniteLocallyFreeSheaf.dualFunctor.map
          (𝟙 (op ((FiniteLocallyFreeSheaf.pullback f₁).obj E))) :
          ((FiniteLocallyFreeSheaf.pullback f₁).obj E).dual ⟶
          ((FiniteLocallyFreeSheaf.pullback f₁).obj E).dual) =
        𝟙 ((FiniteLocallyFreeSheaf.pullback f₁).obj E).dual :=
      FiniteLocallyFreeSheaf.dualFunctor.map_id _
    rw [hmap]
    exact (Category.comp_id (FiniteLocallyFreeSheaf.pullbackDualIso f₁ E).hom).symm
  let aFLF (E : FiniteLocallyFreeSheaf T) :
      (FiniteLocallyFreeSheaf.pullback s).obj ((FiniteLocallyFreeSheaf.pullback π).obj E) ≅ E :=
    (FiniteLocallyFreeSheaf.pullbackComp s π).app E ≪≫
      pullCongr hs E ≪≫
      (FiniteLocallyFreeSheaf.pullbackId T).app E
  have aFLF_hom_hom (E : FiniteLocallyFreeSheaf T) :
      (aFLF E).hom.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s
            ((FiniteLocallyFreeSheaf.pullback π).obj E)) ≫
          (Scheme.Modules.pullback s).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) ≫
          (Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs ≪≫
            Scheme.Modules.pullbackId T).hom.app E.obj := by
    simp only [aFLF, Iso.trans_hom, Iso.app_hom, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, pullCongr_hom_hom,
      FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, NatTrans.comp_app,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_map]
  have aFLF_inv_hom (E : FiniteLocallyFreeSheaf T) :
      (aFLF E).inv.hom =
        (Scheme.Modules.pullbackId T).inv.app E.obj ≫
          (Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs).inv.app E.obj ≫
          (Scheme.Modules.pullback s).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s
            ((FiniteLocallyFreeSheaf.pullback π).obj E)).symm := by
    simp only [aFLF, Iso.trans_inv, Iso.app_inv, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackId_inv_app_hom, pullCongr_inv_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, NatTrans.comp_app,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      eqToHom_map]
  have hid_abs {A B C : FiniteLocallyFreeSheaf T} (e : A ≅ B) (ed : C ≅ B.dual) (pd : C ⟶ A.dual)
      (h : pd ≫ (FiniteLocallyFreeSheaf.dualIsoOfIso e).inv = ed.hom) :
      ed.inv ≫ pd = (FiniteLocallyFreeSheaf.dualIsoOfIso e).hom := by
    rw [Iso.inv_comp_eq, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have haDual_abs {A B C E K M N : FiniteLocallyFreeSheaf T}
      (eComp : A ≅ B) (eCongr : B ≅ C) (eId : C ≅ E)
      (edComp : K ≅ M) (edCongr : M ≅ N) (edId : N ≅ E.dual)
      (pdId : N ⟶ C.dual) (pdSπ : M ⟶ B.dual) (pdTail : K ⟶ A.dual)
      (hid : edId.inv ≫ pdId = (FiniteLocallyFreeSheaf.dualIsoOfIso eId).hom)
      (hcongr : edCongr.inv ≫ pdSπ = pdId ≫ (FiniteLocallyFreeSheaf.dualIsoOfIso eCongr).hom)
      (hcomp : pdSπ ≫ (FiniteLocallyFreeSheaf.dualIsoOfIso eComp).hom = edComp.inv ≫ pdTail) :
      (FiniteLocallyFreeSheaf.dualIsoOfIso (eComp ≪≫ eCongr ≪≫ eId)).hom =
        (edComp ≪≫ edCongr ≪≫ edId).inv ≫ pdTail := by
    have hda : (FiniteLocallyFreeSheaf.dualIsoOfIso (eComp ≪≫ eCongr ≪≫ eId)).hom =
        (FiniteLocallyFreeSheaf.dualIsoOfIso eId).hom ≫
          (FiniteLocallyFreeSheaf.dualIsoOfIso eCongr).hom ≫
          (FiniteLocallyFreeSheaf.dualIsoOfIso eComp).hom := by
      rw [FiniteLocallyFreeSheaf.dualIsoOfIso_hom, FiniteLocallyFreeSheaf.dualIsoOfIso_hom,
        FiniteLocallyFreeSheaf.dualIsoOfIso_hom, FiniteLocallyFreeSheaf.dualIsoOfIso_hom]
      simp only [Iso.trans_hom, op_comp, Functor.map_comp]
      erw [Category.assoc]
    rw [hda, ← hid, Category.assoc, ← Category.assoc pdId, ← hcongr, Category.assoc, hcomp]
    simp only [Iso.trans_inv, Category.assoc]
  have haDual : (FiniteLocallyFreeSheaf.dualIsoOfIso (aFLF D)).hom =
      (aFLF D.dual).inv ≫
        (FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.pullbackDualIso π D).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s ((FiniteLocallyFreeSheaf.pullback π).obj D)).hom :=
    haDual_abs
      ((FiniteLocallyFreeSheaf.pullbackComp s π).app D)
      (pullCongr hs D)
      ((FiniteLocallyFreeSheaf.pullbackId T).app D)
      ((FiniteLocallyFreeSheaf.pullbackComp s π).app D.dual)
      (pullCongr hs D.dual)
      ((FiniteLocallyFreeSheaf.pullbackId T).app D.dual)
      (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) D).hom
      (FiniteLocallyFreeSheaf.pullbackDualIso (s ≫ π) D).hom
      ((FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.pullbackDualIso π D).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s ((FiniteLocallyFreeSheaf.pullback π).obj D)).hom)
      (hid_abs ((FiniteLocallyFreeSheaf.pullbackId T).app D)
        ((FiniteLocallyFreeSheaf.pullbackId T).app D.dual)
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) D).hom
        (by
          rw [FiniteLocallyFreeSheaf.dualIsoOfIso_inv]
          exact FiniteLocallyFreeSheaf.pullbackDualIso_hom_id D))
      (pullbackDualIso_congr hs D)
      (by
        rw [FiniteLocallyFreeSheaf.dualIsoOfIso_hom]
        exact FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp s π D)
  have hcore :
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback s).map j ≫ (aFLF D).hom).op =
        (aFLF D.dual).inv ≫
          (FiniteLocallyFreeSheaf.pullback s).map Q ≫
          (FiniteLocallyFreeSheaf.pullback s).map c.inv ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso s L).hom := by
    have hj' : (FiniteLocallyFreeSheaf.pullbackDualIso π D).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map j.op = Q ≫ c.inv := by
      have cancel_c : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y Z W : C}
          (a : X ⟶ Y) (b : Y ⟶ Z) (e : Z ≅ W) (q : X ⟶ W),
          a ≫ b ≫ e.hom = q → a ≫ b = q ≫ e.inv := by
        rintro C _ X Y Z W a b e q h
        rw [← h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact cancel_c _ _ c Q hjdual
    have hcomp_op : FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback s).map j ≫ (aFLF D).hom).op =
        (FiniteLocallyFreeSheaf.dualIsoOfIso (aFLF D)).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback s).map j).op := by
      rw [FiniteLocallyFreeSheaf.dualIsoOfIso_hom, op_comp,
        FiniteLocallyFreeSheaf.dualFunctor.map_comp]
      rfl
    have h1 : (aFLF D.dual).inv ≫
          ((FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.pullbackDualIso π D).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso s ((FiniteLocallyFreeSheaf.pullback π).obj D)).hom) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback s).map j).op =
        (aFLF D.dual).inv ≫
          (FiniteLocallyFreeSheaf.pullback s).map Q ≫
          (FiniteLocallyFreeSheaf.pullback s).map c.inv ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso s L).hom := by
      have hnat_abs : ∀ {C : Type (u + 1)} [Category.{u} C] {A B E F G H I : C}
          (invA : A ⟶ B) (p1 : B ⟶ E) (p2 : E ⟶ F) (p3 : F ⟶ G)
          (q2 : E ⟶ H) (q3 : H ⟶ G) (sQ : B ⟶ I) (sCi : I ⟶ H),
          p2 ≫ p3 = q2 ≫ q3 →
          p1 ≫ q2 = sQ ≫ sCi →
          (invA ≫ p1 ≫ p2) ≫ p3 = invA ≫ sQ ≫ sCi ≫ q3 := by
        rintro C _ A B E F G H I invA p1 p2 p3 q2 q3 sQ sCi hnat hmap
        rw [Category.assoc invA, Category.assoc p1 p2 p3, hnat, ← Category.assoc p1 q2 q3,
          hmap, Category.assoc]
      exact hnat_abs (aFLF D.dual).inv
        ((FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.pullbackDualIso π D).hom)
        (FiniteLocallyFreeSheaf.pullbackDualIso s ((FiniteLocallyFreeSheaf.pullback π).obj D)).hom
        (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback s).map j).op)
        ((FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.dualFunctor.map j.op))
        (FiniteLocallyFreeSheaf.pullbackDualIso s L).hom
        ((FiniteLocallyFreeSheaf.pullback s).map Q)
        ((FiniteLocallyFreeSheaf.pullback s).map c.inv)
        (FiniteLocallyFreeSheaf.pullbackDualIso_naturality s j).symm
        (((FiniteLocallyFreeSheaf.pullback s).map_comp
            (FiniteLocallyFreeSheaf.pullbackDualIso π D).hom
            (FiniteLocallyFreeSheaf.dualFunctor.map j.op)).symm.trans
          ((congrArg (FiniteLocallyFreeSheaf.pullback s).map hj').trans
            ((FiniteLocallyFreeSheaf.pullback s).map_comp Q c.inv)))
    rw [hcomp_op, haDual]
    exact h1
  have : (FiniteLocallyFreeSheaf.dualFunctor (X := T)).IsEquivalence := by
    rw [← FiniteLocallyFreeSheaf.dualEquiv_inverse]
    infer_instance
  constructor
  · rintro ⟨ψ, hψ⟩
    let ψFLF : O.dual ≅ (FiniteLocallyFreeSheaf.pullback s).obj O1 :=
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T)
        (ψ ≪≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s O1)).symm)
    have hψFLF : FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫ ψFLF.hom =
        (aFLF D.dual).inv ≫ (FiniteLocallyFreeSheaf.pullback s).map Q := by
      apply ObjectProperty.hom_ext
      have hL : (FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫ ψFLF.hom).hom =
          ((FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom ≫ ψ.hom) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s O1).symm :=
        (Category.assoc _ _ _).symm
      have hR : ((aFLF D.dual).inv ≫ (FiniteLocallyFreeSheaf.pullback s).map Q).hom =
          ((Scheme.Modules.pullbackId T).inv.app D.dual.obj ≫
            (Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs).inv.app D.dual.obj ≫
            (Scheme.Modules.pullback s).map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π D.dual).symm ≫ Q.hom)) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s O1).symm := by
        simp only [ObjectProperty.FullSubcategory.comp_hom, aFLF_inv_hom,
          FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact hL.trans ((congrArg (· ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s O1).symm) hψ).trans hR.symm)
    let u : O.dual ≅ ((FiniteLocallyFreeSheaf.pullback s).obj L).dual :=
      ψFLF ≪≫ (FiniteLocallyFreeSheaf.pullback s).mapIso c.symm ≪≫
        FiniteLocallyFreeSheaf.pullbackDualIso s L
    have hdu : FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback s).map j ≫ (aFLF D).hom).op =
        FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫ u.hom := by
      have h1 : (aFLF D.dual).inv ≫ (FiniteLocallyFreeSheaf.pullback s).map Q ≫
            (FiniteLocallyFreeSheaf.pullback s).map c.inv ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso s L).hom =
          ((aFLF D.dual).inv ≫ (FiniteLocallyFreeSheaf.pullback s).map Q) ≫
            (FiniteLocallyFreeSheaf.pullback s).map c.inv ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso s L).hom := by
        simp only [Category.assoc]
      rw [hcore, h1, ← hψFLF]
      erw [Category.assoc]
    let u' : (FiniteLocallyFreeSheaf.dualFunctor (X := T)).obj (op O) ⟶
        (FiniteLocallyFreeSheaf.dualFunctor (X := T)).obj (op ((FiniteLocallyFreeSheaf.pullback s).obj L)) :=
      u.hom
    let vop : op O ⟶ op ((FiniteLocallyFreeSheaf.pullback s).obj L) :=
      (FiniteLocallyFreeSheaf.dualFunctor (X := T)).preimage u'
    have hvop : (FiniteLocallyFreeSheaf.dualFunctor (X := T)).map vop = u' :=
      (FiniteLocallyFreeSheaf.dualFunctor (X := T)).map_preimage u'
    have : IsIso ((FiniteLocallyFreeSheaf.dualFunctor (X := T)).map vop) := hvop ▸ u.isIso_hom
    have : IsIso vop := isIso_of_reflects_iso vop (FiniteLocallyFreeSheaf.dualFunctor (X := T))
    let wFLF : (FiniteLocallyFreeSheaf.pullback s).obj L ≅ O := (asIso vop).unop
    have hwFLF : (FiniteLocallyFreeSheaf.pullback s).map j ≫ (aFLF D).hom = wFLF.hom ≫ g := by
      apply Quiver.Hom.op_inj
      apply (FiniteLocallyFreeSheaf.dualFunctor (X := T)).map_injective
      have h1 : FiniteLocallyFreeSheaf.dualFunctor.map (wFLF.hom ≫ g).op =
          FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map vop :=
        FiniteLocallyFreeSheaf.dualFunctor.map_comp g.op vop
      exact hdu.trans ((congrArg (FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫ ·) hvop.symm).trans h1.symm)
    let w : (Scheme.Modules.pullback s).obj L.obj ≅ O.obj :=
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s L)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso wFLF
    refine ⟨w, ?_⟩
    have hw' := congrArg (fun k => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s L).symm ≫
        k.hom) hwFLF
    simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
      aFLF_hom_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] at hw'
    rw [Functor.map_comp, Category.assoc]
    exact hw'.trans (Category.assoc _ _ _).symm
  · rintro ⟨w, hw⟩
    let wFLF : (FiniteLocallyFreeSheaf.pullback s).obj L ≅ O :=
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s L) ≪≫ w)
    have hwFLF : (FiniteLocallyFreeSheaf.pullback s).map j ≫ (aFLF D).hom = wFLF.hom ≫ g := by
      apply ObjectProperty.hom_ext
      have hL : ((FiniteLocallyFreeSheaf.pullback s).map j ≫ (aFLF D).hom).hom =
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s L) ≫
            ((Scheme.Modules.pullback s).map
                (j.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π D)) ≫
              (Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs ≪≫
                Scheme.Modules.pullbackId T).hom.app D.obj) := by
        simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
          aFLF_hom_hom, Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
      have hR : (wFLF.hom ≫ g).hom =
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s L) ≫ w.hom ≫ g.hom :=
        Category.assoc _ _ _
      exact hL.trans ((congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s L) ≫ ·) hw).trans hR.symm)
    let ψFLF : O.dual ≅ (FiniteLocallyFreeSheaf.pullback s).obj O1 :=
      FiniteLocallyFreeSheaf.dualIsoOfIso wFLF ≪≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s L).symm ≪≫
        (FiniteLocallyFreeSheaf.pullback s).mapIso c
    have hψFLF : FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫ ψFLF.hom =
        (aFLF D.dual).inv ≫ (FiniteLocallyFreeSheaf.pullback s).map Q := by
      have h1 : FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback s).map j ≫ (aFLF D).hom).op =
          FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫
            (FiniteLocallyFreeSheaf.dualIsoOfIso wFLF).hom := by
        rw [hwFLF, op_comp, FiniteLocallyFreeSheaf.dualFunctor.map_comp,
          FiniteLocallyFreeSheaf.dualIsoOfIso_hom]
        rfl
      have h2 := congrArg (fun k => k ≫ (FiniteLocallyFreeSheaf.pullbackDualIso s L).inv ≫
          (FiniteLocallyFreeSheaf.pullback s).map c.hom) (h1.symm.trans hcore)
      have hL : (FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫
            (FiniteLocallyFreeSheaf.dualIsoOfIso wFLF).hom) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso s L).inv ≫
            (FiniteLocallyFreeSheaf.pullback s).map c.hom =
          FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫ ψFLF.hom := by
        erw [Category.assoc]
      have hR : ((aFLF D.dual).inv ≫ (FiniteLocallyFreeSheaf.pullback s).map Q ≫
            (FiniteLocallyFreeSheaf.pullback s).map c.inv ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso s L).hom) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso s L).inv ≫
            (FiniteLocallyFreeSheaf.pullback s).map c.hom =
          (aFLF D.dual).inv ≫ (FiniteLocallyFreeSheaf.pullback s).map Q := by
        rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
          ← Functor.map_comp, Iso.inv_hom_id]
        simp only [CategoryTheory.Functor.map_id, Category.comp_id]
      exact hL.symm.trans (h2.trans hR)
    let ψ : O.dual.obj ≅ (Scheme.Modules.pullback s).obj O1.obj :=
      (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso ψFLF ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s O1)
    refine ⟨ψ, ?_⟩
    have hψ' := congrArg (fun k => k.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s O1)) hψFLF
    have hL : (FiniteLocallyFreeSheaf.dualFunctor.map g.op ≫ ψFLF.hom).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s O1) =
        (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom ≫ ψ.hom :=
      Category.assoc _ _ _
    have hR : ((aFLF D.dual).inv ≫ (FiniteLocallyFreeSheaf.pullback s).map Q).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s O1) =
        (Scheme.Modules.pullbackId T).inv.app D.dual.obj ≫
          (Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs).inv.app D.dual.obj ≫
          (Scheme.Modules.pullback s).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π D.dual).symm ≫ Q.hom) := by
      simp only [ObjectProperty.FullSubcategory.comp_hom, aFLF_inv_hom,
        FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hL.symm.trans (hψ'.trans hR)

/-- For a finite locally free sheaf `D` on a scheme `T`, a morphism `g : 𝒪_T ⟶ D`, and a
section `s : T ⟶ P(D^∨)` of the projective bundle projection, the pulled-back degree-one
quotient intertwines the dual of `g` via an isomorphism `𝒪_T^∨ ≅ s^* 𝒪(1)` if and only if
the pulled-back tautological inclusion factors through `g` via an isomorphism
`s^* 𝒪(-1) ≅ 𝒪_T`. -/
@[blueprint "schemeTautologicalIncl_pullback_factor_iff"]
theorem schemeTautologicalIncl_pullback_factor_iff
    {T : Scheme.{u}} (D : FiniteLocallyFreeSheaf T)
    (g : (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T) ⟶ D)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent D).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj = 𝟙 T) :
    (∃ ψ : ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)).dual.obj ≅
        (Scheme.Modules.pullback s).obj (schemeTautologicalO1 (dualQuasicoherent D)).obj,
      (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom ≫ ψ.hom =
        (Scheme.Modules.pullbackId T).inv.app D.dual.obj ≫
          (Scheme.Modules.pullbackComp s
              (Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj) ≪≫
            Scheme.Modules.pullbackCongr hs).inv.app D.dual.obj ≫
          (Scheme.Modules.pullback s).map (schemeDegreeOneQuotient D)) ↔
    (∃ w : (Scheme.Modules.pullback s).obj
        (schemeTautologicalLine (dualQuasicoherent D)).obj ≅ (InvertibleSheaf.trivial T).obj,
      (Scheme.Modules.pullback s).map (schemeTautologicalIncl D) ≫
        (Scheme.Modules.pullbackComp s
            (Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj) ≪≫
          Scheme.Modules.pullbackCongr hs ≪≫ Scheme.Modules.pullbackId T).hom.app D.obj =
        w.hom ≫ g.hom) := by
  obtain ⟨j, Q, c, hj, hQf, hjdual⟩ := schemeTautologicalIncl_flf D
  have h := flf_pullback_dual_factor_iff
    (Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj) s hs D
    ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)) g
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent D)))
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent D)))
    j Q c hjdual
  rw [hj, hQf] at h
  exact h

end HodgeAtoms.Stack
