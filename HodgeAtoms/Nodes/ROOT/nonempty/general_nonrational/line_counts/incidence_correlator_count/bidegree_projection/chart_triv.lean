module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.H1k
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.hW_int
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.Chow.Basic

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical

lemma hChartTrivG_unitIso (m : ℕ) (i : Fin (m + 2)) :
    let Ui := ProjectiveSpace.U (m + 1) ℂ i
    let gP : Γ((O1k (m + 1)).obj, Ui) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) Ui le_rfl
    let gP_res : Γ((O1k (m + 1)).obj, Ui.ι ''ᵁ ⊤) :=
      (O1k (m + 1)).obj.presheaf.map (eqToHom (Scheme.Opens.ι_image_top Ui)).op gP
    IsIso (unitToMod ((Scheme.Modules.restrictFunctor Ui.ι).obj (O1k (m + 1)).obj) gP_res) := by
  intro Ui gP gP_res
  let cP := Proj.twistingSheaf.chartIso 1 (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) Ui le_rfl
  have hUi_le : ∀ (V : Ui.toScheme.Opens), Ui.ι ''ᵁ V ≤ Ui :=
    fun _ _ ⟨y, _, hy⟩ => hy ▸ y.2
  have hTopUi : Ui.ι ''ᵁ ⊤ = Ui := Scheme.Opens.ι_image_top Ui
  let χUi : (SheafOfModules.unit Ui.toScheme.ringCatSheaf : Ui.toScheme.Modules) ⟶
      (Scheme.Modules.restrictFunctor Ui.ι).obj (O1k (m + 1)).obj :=
    unitToMod ((Scheme.Modules.restrictFunctor Ui.ι).obj (O1k (m + 1)).obj) gP_res
  have hχUi_app_iso : ∀ V : (Ui.toScheme.Opens)ᵒᵖ, IsIso (χUi.val.app V) := by
    intro V
    let hV : Ui.ι ''ᵁ V.unop ⟶ Ui := homOfLE (hUi_le V.unop)
    have hEqV : ∀ a : Γ(Ui.toScheme, V.unop),
        (χUi.val.app V a : (O1k (m + 1)).obj.val.obj (op (Ui.ι ''ᵁ V.unop))) =
          cP.hom.val.app (op (Over.mk hV)) ((Ui.ι.appIso V.unop).inv a) := by
      intro a
      let b : (P (m + 1)).left.ringCatSheaf.obj.obj (op (Ui.ι ''ᵁ V.unop)) :=
        (Ui.ι.appIso V.unop).inv a
      let sV : (O1k (m + 1)).obj.val.obj (op (Ui.ι ''ᵁ V.unop)) :=
        (O1k (m + 1)).obj.presheaf.map (homOfLE (hUi_le V.unop) ≫ eqToHom hTopUi.symm).op gP_res
      have h := unitToMod_val_app ((Scheme.Modules.restrictFunctor Ui.ι).obj (O1k (m + 1)).obj)
        gP_res V.unop a
      change ((unitToMod ((Scheme.Modules.restrictFunctor Ui.ι).obj (O1k (m + 1)).obj)
          gP_res).val.app V a :
          (O1k (m + 1)).obj.val.obj (op (Ui.ι ''ᵁ V.unop))) =
        cP.hom.val.app (op (Over.mk hV)) ((Ui.ι.appIso V.unop).inv a)
      rw [h]
      change b • sV = cP.hom.val.app (op (Over.mk hV)) b
      apply Subtype.ext; funext x
      have hCI := Proj.twistingSheaf.chartIso_hom_app_apply_apply 1 (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) Ui le_rfl (Over.mk hV) b x
      dsimp only [cP]
      rw [hCI]
      change (b.val x).val * gP.val ⟨x.1, hUi_le V.unop x.2⟩ = _
      congr 1
      dsimp only [gP]
      exact (Proj.twistingSheaf.chartGenerator_apply 1 (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) Ui le_rfl ⟨x.1, hUi_le V.unop x.2⟩).trans
        (Proj.twistingSheaf.chartGenerator_apply 1 (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X ℂ i) (Over.mk hV).left hV.le x).symm
    let invV : ((Scheme.Modules.restrictFunctor Ui.ι).obj (O1k (m + 1)).obj).val.obj V ⟶
        (SheafOfModules.unit Ui.toScheme.ringCatSheaf).val.obj V :=
      ModuleCat.ofHom (R := Ui.toScheme.ringCatSheaf.obj.obj V)
        (X := ((Scheme.Modules.restrictFunctor Ui.ι).obj (O1k (m + 1)).obj).val.obj V)
        (Y := (SheafOfModules.unit Ui.toScheme.ringCatSheaf).val.obj V)
        { toFun := fun s => (Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) s)
          map_add' := fun s₁ s₂ => by
            let x₁ : (O1k (m + 1)).obj.val.obj (op (Ui.ι ''ᵁ V.unop)) := s₁
            let x₂ : (O1k (m + 1)).obj.val.obj (op (Ui.ι ''ᵁ V.unop)) := s₂
            change (Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) (x₁ + x₂)) =
              (Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) x₁) +
              (Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) x₂)
            erw [(cP.inv.val.app (op (Over.mk hV))).hom.map_add, map_add]
          map_smul' := fun r s => by
            let r' : Γ(Ui.toScheme, V.unop) := r
            let b : (P (m + 1)).left.ringCatSheaf.obj.obj (op (Ui.ι ''ᵁ V.unop)) :=
              (Ui.ι.appIso V.unop).inv r'
            let s' : (O1k (m + 1)).obj.val.obj (op (Ui.ι ''ᵁ V.unop)) := s
            change (Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) (b • s')) =
              r' * (Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) s')
            erw [(cP.inv.val.app (op (Over.mk hV))).hom.map_smul, smul_eq_mul, map_mul]
            have hCancel : (Ui.ι.appIso V.unop).hom b = r' :=
              Iso.inv_hom_id_apply (Ui.ι.appIso V.unop) r'
            rw [hCancel] }
    refine ⟨invV, ?_, ?_⟩
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      change (Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) (χUi.val.app V a)) = a
      rw [hEqV a]
      have hHI := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (congrArg (fun g => PresheafOfModules.Hom.app g.val (op (Over.mk hV))) cP.hom_inv_id))
        ((Ui.ι.appIso V.unop).inv a)
      change (Ui.ι.appIso V.unop).hom ((cP.hom ≫ cP.inv).val.app (op (Over.mk hV)) _) = a
      rw [hHI]
      exact Iso.inv_hom_id_apply (Ui.ι.appIso V.unop) a
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
      change (χUi.val.app V ((Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) s)) :
        (O1k (m + 1)).obj.val.obj (op (Ui.ι ''ᵁ V.unop))) = s
      rw [hEqV]
      have hCancel : (Ui.ι.appIso V.unop).inv ((Ui.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) s)) =
          cP.inv.val.app (op (Over.mk hV)) s :=
        Iso.hom_inv_id_apply (Ui.ι.appIso V.unop) _
      rw [hCancel]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (congrArg (fun g => PresheafOfModules.Hom.app g.val (op (Over.mk hV))) cP.inv_hom_id)) s
  have hχUi_iso : IsIso χUi := by
    refine ⟨⟨⟨{ app := fun V => @inv _ _ _ _ (χUi.val.app V) (hχUi_app_iso V)
                naturality := fun {V₁ V₂} f => by
                  haveI := hχUi_app_iso V₁
                  haveI := hχUi_app_iso V₂
                  have hNat := χUi.val.naturality f
                  symm
                  rw [IsIso.inv_comp_eq, ← Category.assoc]
                  have h2 := congrArg (fun g => g ≫
                    (ModuleCat.restrictScalars (Ui.toScheme.ringCatSheaf.obj.map f).hom).map
                      (inv (χUi.val.app V₂))) hNat
                  dsimp at h2
                  rw [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
                    CategoryTheory.Functor.map_id, Category.comp_id] at h2
                  exact h2 }⟩,
      by apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V; exact @IsIso.hom_inv_id _ _ _ _ (χUi.val.app V) (hχUi_app_iso V),
      by apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V; exact @IsIso.inv_hom_id _ _ _ _ (χUi.val.app V) (hχUi_app_iso V)⟩⟩
  exact hχUi_iso

lemma hChartTrivG (m n : ℕ) (i : Fin (m + 2)) :
    let X := W (m + 1) n
    let pr1 : X ⟶ (P (m + 1)).left := pullback.fst (P (m + 1)).hom (P n).hom
    let Wg := cycleComponent X (genericPoint X)
    let ιG : Wg ⟶ X := cycleComponentι X (genericPoint X)
    let q : Wg ⟶ (P (m + 1)).left := ιG ≫ pr1
    let MG : Wg.Modules := (Scheme.Modules.pullback ιG).obj (H1k (m + 1) n).obj
    let eQ : (Scheme.Modules.pullback q).obj (O1k (m + 1)).obj ≅ MG :=
      (Scheme.Modules.pullbackComp ιG pr1).symm.app (O1k (m + 1)).obj
    let uQ := (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (O1k (m + 1)).obj
    ∃ (t : _root_.SheafOfModules.free
          (R := Wg.ringCatSheaf.over (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)) PUnit ≅
        MG.over (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i))
      (u : Γ(Wg, q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)ˣ),
      eQ.hom.app (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)
        (uQ.app (ProjectiveSpace.U (m + 1) ℂ i)
          (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
            (MvPolynomial.isHomogeneous_X ℂ i)
            (ProjectiveSpace.U (m + 1) ℂ i) le_rfl)) =
        (u : Γ(Wg, q ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ i)) •
          Scheme.Modules.trivializationGenerator MG t := by
  intro X pr1 Wg ιG q MG eQ uQ
  let Ui := ProjectiveSpace.U (m + 1) ℂ i
  let Wi := q ⁻¹ᵁ Ui
  let gP : Γ((O1k (m + 1)).obj, Ui) :=
    Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X ℂ i) Ui le_rfl
  let gW : Γ(MG, Wi) := eQ.hom.app Wi (uQ.app Ui gP)
  have hTopWi : Wi.ι ''ᵁ ⊤ = Wi := Scheme.Opens.ι_image_top Wi
  let gW_res : Γ(MG, Wi.ι ''ᵁ ⊤) :=
    MG.presheaf.map (eqToHom hTopWi).op gW
  let χWi : (SheafOfModules.unit Wi.toScheme.ringCatSheaf : Wi.toScheme.Modules) ⟶
      (Scheme.Modules.restrictFunctor Wi.ι).obj MG :=
    unitToMod ((Scheme.Modules.restrictFunctor Wi.ι).obj MG) gW_res
  have hχWi_iso : IsIso χWi := hPullUnitIso q (O1k (m + 1)).obj MG eQ Ui gP (hChartTrivG_unitIso m i)
  let t : _root_.SheafOfModules.free (R := Wg.ringCatSheaf.over Wi) PUnit ≅ MG.over Wi :=
    (Scheme.Modules.overIsoFreeOfRestrictIsoFree MG Wi
      ((asIso χWi).symm ≪≫ (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm
  let e1 : Γ(Wg, Wi) ≃ₗ[Γ(Wg, Wi)] Γ(MG, Wi) :=
    { toFun := fun a => a • gW
      invFun := fun s => Wg.presheaf.map (eqToHom hTopWi.symm).op
        ((Wi.ι.appIso ⊤).inv ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s)))
      map_add' := fun a b => add_smul a b gW
      map_smul' := fun r a => by simp [smul_eq_mul, mul_smul]
      left_inv := fun a => by
        have hApp : MG.presheaf.map (eqToHom hTopWi).op (a • gW) =
            (asIso χWi).hom.val.app (op ⊤) ((Wi.ι.appIso ⊤).hom (Wg.presheaf.map (eqToHom hTopWi).op a)) := by
          rw [MG.map_smul]
          have h := unitToMod_val_app ((Scheme.Modules.restrictFunctor Wi.ι).obj MG) gW_res ⊤
            ((Wi.ι.appIso ⊤).hom (Wg.presheaf.map (eqToHom hTopWi).op a))
          change Wg.presheaf.map (eqToHom hTopWi).op a • gW_res =
            (unitToMod ((Scheme.Modules.restrictFunctor Wi.ι).obj MG) gW_res).val.app (op ⊤)
              ((Wi.ι.appIso ⊤).hom (Wg.presheaf.map (eqToHom hTopWi).op a))
          rw [h]
          change Wg.presheaf.map (eqToHom hTopWi).op a • gW_res =
            (Wi.ι.appIso ⊤).inv ((Wi.ι.appIso ⊤).hom (Wg.presheaf.map (eqToHom hTopWi).op a)) •
              MG.presheaf.map (𝟙 _).op gW_res
          rw [Iso.hom_inv_id_apply (Wi.ι.appIso ⊤), op_id, MG.presheaf.map_id, ConcreteCategory.id_apply]
        dsimp only
        rw [hApp]
        have hHI := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (congrArg (fun f => f.val.app (op ⊤)) (asIso χWi).hom_inv_id))
          ((Wi.ι.appIso ⊤).hom (Wg.presheaf.map (eqToHom hTopWi).op a))
        erw [hHI]
        change Wg.presheaf.map (eqToHom hTopWi.symm).op
          ((Wi.ι.appIso ⊤).inv ((Wi.ι.appIso ⊤).hom (Wg.presheaf.map (eqToHom hTopWi).op a))) = a
        rw [Iso.hom_inv_id_apply (Wi.ι.appIso ⊤)]
        change (Wg.presheaf.map (eqToHom hTopWi).op ≫ Wg.presheaf.map (eqToHom hTopWi.symm).op) a = a
        rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
        rfl
      right_inv := fun s => by
        dsimp only
        have hIH := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (congrArg (fun f => f.val.app (op ⊤)) (asIso χWi).inv_hom_id))
          (MG.presheaf.map (eqToHom hTopWi).op s)
        have hApp : MG.presheaf.map (eqToHom hTopWi).op
            (Wg.presheaf.map (eqToHom hTopWi.symm).op
              ((Wi.ι.appIso ⊤).inv ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s))) • gW) =
            MG.presheaf.map (eqToHom hTopWi).op s := by
          rw [MG.map_smul]
          have hId : Wg.presheaf.map (eqToHom hTopWi).op
              (Wg.presheaf.map (eqToHom hTopWi.symm).op
                ((Wi.ι.appIso ⊤).inv ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s)))) =
              (Wi.ι.appIso ⊤).inv ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s)) := by
            change (Wg.presheaf.map (eqToHom hTopWi.symm).op ≫ Wg.presheaf.map (eqToHom hTopWi).op) _ = _
            rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
            rfl
          rw [hId]
          change (Wi.ι.appIso ⊤).inv ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s)) • gW_res = _
          have h1 : (asIso χWi).hom.val.app (op ⊤) ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s)) =
              (Wi.ι.appIso ⊤).inv ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s)) • gW_res := by
            have h := unitToMod_val_app ((Scheme.Modules.restrictFunctor Wi.ι).obj MG) gW_res ⊤
              ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s))
            change (unitToMod ((Scheme.Modules.restrictFunctor Wi.ι).obj MG) gW_res).val.app
                (op ⊤) ((asIso χWi).inv.val.app (op ⊤) (MG.presheaf.map (eqToHom hTopWi).op s)) =
              (Wi.ι.appIso ⊤).inv ((asIso χWi).inv.val.app (op ⊤)
                (MG.presheaf.map (eqToHom hTopWi).op s)) • gW_res
            rw [h]
            change (Wi.ι.appIso ⊤).inv _ • MG.presheaf.map (𝟙 _).op gW_res =
              (Wi.ι.appIso ⊤).inv ((asIso χWi).inv.val.app (op ⊤)
                (MG.presheaf.map (eqToHom hTopWi).op s)) • gW_res
            rw [op_id, MG.presheaf.map_id, ConcreteCategory.id_apply]
          rw [← h1]
          exact hIH
        have hMap := congrArg (MG.presheaf.map (eqToHom hTopWi.symm).op) hApp
        have hCancelM : ∀ x : Γ(MG, Wi),
            MG.presheaf.map (eqToHom hTopWi.symm).op (MG.presheaf.map (eqToHom hTopWi).op x) = x := by
          intro x
          change (MG.presheaf.map (eqToHom hTopWi).op ≫ MG.presheaf.map (eqToHom hTopWi.symm).op) x = x
          rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
          rfl
        rw [hCancelM, hCancelM] at hMap
        exact hMap }
  let eLin : Γ(Wg, Wi) ≃ₗ[Γ(Wg, Wi)] Γ(Wg, Wi) :=
    e1.trans (Scheme.Modules.trivializationCoordinate MG t (𝟙 Wi))
  have he1_one : e1 1 = gW := one_smul _ _
  have hmul : eLin 1 * eLin.symm 1 = 1 := by
    rw [mul_comm, ← smul_eq_mul, ← eLin.map_smul, smul_eq_mul, mul_one, eLin.apply_symm_apply]
  let u : Γ(Wg, Wi)ˣ := Units.mkOfMulEqOne (eLin 1) (eLin.symm 1) hmul
  refine ⟨t, u, ?_⟩
  have hEq := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator MG t (𝟙 Wi) gW
  rw [op_id, MG.presheaf.map_id, ConcreteCategory.id_apply] at hEq
  have hu_val : (u : Γ(Wg, Wi)) = Scheme.Modules.trivializationCoordinate MG t (𝟙 Wi) gW := by
    change eLin 1 = _
    dsimp only [eLin, LinearEquiv.trans_apply]
    rw [he1_one]
  rw [hu_val]
  exact hEq

end BidegProj
end
end HodgeAtoms
end
