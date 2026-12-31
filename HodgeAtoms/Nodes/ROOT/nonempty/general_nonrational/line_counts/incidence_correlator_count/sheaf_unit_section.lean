module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod

/-! Sheaves of modules on a scheme: the map from the structure sheaf given by a global section, and how pullbacks of local trivializations restrict to opens. Shared by the bidegree projection and the incidence class proofs. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Classical

universe u

namespace HodgeAtoms.LineIncidence


lemma unitToMod_app_top_one {Y : Scheme.{u}} (M : Y.Modules) (s : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app (unitToMod M s) ⊤ (1 : Γ(Y, ⊤)) = s := by
  have hle : (⊤ : Y.Opens).leTop = 𝟙 ⊤ := Subsingleton.elim _ _
  change (unitToMod M s).val.app (op ⊤) (1 : Γ(Y, ⊤)) = s
  rw [unitToMod_val_app, hle, op_id, M.presheaf.map_id, ConcreteCategory.id_apply, one_smul]

lemma hRestUnit {Y : Scheme.{u}} (U : Y.Opens) (N : Y.Modules) (s : Γ(N, U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N).app ⊤
        (N.presheaf.map (eqToHom (Scheme.Opens.ι_image_top U)).op s) =
      ((Scheme.Modules.pullback U.ι).obj N).presheaf.map
        (eqToHom (Scheme.Opens.ι_preimage_self U).symm).op
        (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app N).app U s) := by
  have hU := (Scheme.Modules.restrictAdjunction U.ι).unit_leftAdjointUniq_hom
    (Scheme.Modules.pullbackPushforwardAdjunction U.ι)
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun (f : N ⟶ (Scheme.Modules.pushforward U.ι).obj ((Scheme.Modules.pullback U.ι).obj N)) =>
      f.val.app (op U)) (NatTrans.congr_app hU N))) s
  have hNat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N).val.naturality
      (eqToHom (Scheme.Opens.ι_preimage_self U).symm).op))
    (((Scheme.Modules.restrictAdjunction U.ι).unit.app N).app U s)
  erw [← h2]
  have hL : ((Scheme.Modules.restrictFunctor U.ι).obj N).presheaf.map
      (eqToHom (Scheme.Opens.ι_preimage_self U).symm).op
      (((Scheme.Modules.restrictAdjunction U.ι).unit.app N).app U s) =
      N.presheaf.map (eqToHom (Scheme.Opens.ι_image_top U)).op s := by
    change (N.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op ≫
      N.presheaf.map (U.ι.opensFunctor.map (eqToHom (Scheme.Opens.ι_preimage_self U).symm)).op) s = _
    rw [← Functor.map_comp]; rfl
  erw [← hL]
  exact hNat

def chartTrivEWi {X Y : Scheme.{u}} (q : X ⟶ Y) (L : Y.Modules) (MG : X.Modules)
    (eQ : (Scheme.Modules.pullback q).obj L ≅ MG) (Ui : Y.Opens) :
    (Scheme.Modules.restrictFunctor (q ⁻¹ᵁ Ui).ι).obj MG ≅
      (Scheme.Modules.pullback (q ∣_ Ui)).obj ((Scheme.Modules.pullback Ui.ι).obj L) :=
  (Scheme.Modules.restrictFunctor (q ⁻¹ᵁ Ui).ι).mapIso eQ.symm ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (q ⁻¹ᵁ Ui).ι).app _ ≪≫
    (Scheme.Modules.pullbackComp (q ⁻¹ᵁ Ui).ι q).app _ ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι q Ui).symm).app _ ≪≫
    (Scheme.Modules.pullbackComp (q ∣_ Ui) Ui.ι).symm.app _

lemma hChartTrivG_sq {X Y : Scheme.{u}} (q : X ⟶ Y) (L : Y.Modules) (MG : X.Modules)
    (eQ : (Scheme.Modules.pullback q).obj L ≅ MG) (Ui : Y.Opens)
    (s : Γ(L, Ui)) :
    let uQ := (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app L
    let Wi := q ⁻¹ᵁ Ui
    let qi : Wi.toScheme ⟶ Ui.toScheme := q ∣_ Ui
    let F_Ui : Ui.toScheme.Modules := (Scheme.Modules.pullback Ui.ι).obj L
    let eUi : (Scheme.Modules.restrictFunctor Ui.ι).obj L ≅ F_Ui :=
      (Scheme.Modules.restrictFunctorIsoPullback Ui.ι).app L
    (chartTrivEWi q L MG eQ Ui).hom.app ⊤
        (MG.presheaf.map (eqToHom (Scheme.Opens.ι_image_top Wi)).op (eQ.hom.app Wi (uQ.app Ui s))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction qi).unit.app F_Ui).app ⊤
        (eUi.hom.app ⊤ (L.presheaf.map (eqToHom (Scheme.Opens.ι_image_top Ui)).op s)) := by
  intro uQ Wi qi F_Ui eUi
  let eWi := chartTrivEWi q L MG eQ Ui
  have hTopUi : Ui.ι ''ᵁ ⊤ = Ui := Scheme.Opens.ι_image_top Ui
  have hTopWi : Wi.ι ''ᵁ ⊤ = Wi := Scheme.Opens.ι_image_top Wi
  have hCancel : (eQ.symm.hom.app (Wi.ι ''ᵁ ⊤)
      (MG.presheaf.map (eqToHom hTopWi).op (eQ.hom.app Wi (uQ.app Ui s)))) =
      ((Scheme.Modules.pullback q).obj L).presheaf.map
        (eqToHom hTopWi).op (uQ.app Ui s) := by
    have hNat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (eQ.symm.hom.val.naturality (eqToHom hTopWi).op))
      (eQ.hom.app Wi (uQ.app Ui s))
    have hInv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun f => f.val.app (op Wi)) eQ.hom_inv_id)) (uQ.app Ui s)
    exact hNat.trans (congrArg (((Scheme.Modules.pullback q).obj L).presheaf.map
      (eqToHom hTopWi).op) hInv)
  have hStep1 : eWi.hom.app ⊤
      (MG.presheaf.map (eqToHom hTopWi).op (eQ.hom.app Wi (uQ.app Ui s))) =
      ((Scheme.Modules.pullbackComp qi Ui.ι).inv.app _).app ⊤
        (((Scheme.Modules.pullbackCongr (morphismRestrict_ι q Ui).symm).hom.app _).app ⊤
          (((Scheme.Modules.pullbackComp Wi.ι q).hom.app _).app ⊤
            (((Scheme.Modules.restrictFunctorIsoPullback Wi.ι).hom.app _).app ⊤
              (((Scheme.Modules.pullback q).obj L).presheaf.map
                (eqToHom hTopWi).op (uQ.app Ui s))))) := by
    change ((Scheme.Modules.pullbackComp qi Ui.ι).inv.app _).app ⊤
      (((Scheme.Modules.pullbackCongr (morphismRestrict_ι q Ui).symm).hom.app _).app ⊤
        (((Scheme.Modules.pullbackComp Wi.ι q).hom.app _).app ⊤
          (((Scheme.Modules.restrictFunctorIsoPullback Wi.ι).hom.app _).app ⊤
            (eQ.symm.hom.app (Wi.ι ''ᵁ ⊤)
              (MG.presheaf.map (eqToHom hTopWi).op (eQ.hom.app Wi (uQ.app Ui s))))))) = _
    rw [hCancel]
  rw [hStep1]
  rw [hRestUnit Wi ((Scheme.Modules.pullback q).obj L) (uQ.app Ui s)]
  have hR := hRestUnit Ui L s
  rw [show eUi.hom.app ⊤ (L.presheaf.map (eqToHom hTopUi).op s) = _ from hR]
  have hTopPre : (⊤ : Wi.toScheme.Opens) = (qi ≫ Ui.ι) ⁻¹ᵁ Ui := by
    rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]; rfl
  have hNat1 : ∀ (F G : Wi.toScheme.Modules) (φ : F ⟶ G) {U V : Wi.toScheme.Opens} (h : U = V) (x : Γ(F, V)),
      φ.app U (F.presheaf.map (eqToHom h).op x) = G.presheaf.map (eqToHom h).op (φ.app V x) := by
    intro F G φ U V h x; subst h; simp
  have hNatR : ∀ (V : Ui.toScheme.Opens) (hV : ⊤ = V) (x : Γ(F_Ui, V)),
      ((Scheme.Modules.pullbackPushforwardAdjunction qi).unit.app F_Ui).app ⊤
        (F_Ui.presheaf.map (eqToHom hV).op x) =
      ((Scheme.Modules.pullback qi).obj F_Ui).presheaf.map
        (eqToHom (show ⊤ = qi ⁻¹ᵁ V by rw [← hV]; rfl)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction qi).unit.app F_Ui).app V x) := by
    intro V hV x; subst hV
    simp only [eqToHom_refl, op_id]
    change _ = ((Scheme.Modules.pullback qi).obj F_Ui).presheaf.map (𝟙 (⊤ : Wi.toScheme.Opens)).op _
    simp
  have hC1 := Scheme.Modules.unit_comp_pushforward_map_pullbackComp_inv_app Wi.ι q L
  have hC2 := Scheme.Modules.unit_comp_pushforward_map_pullbackComp_inv_app qi Ui.ι L
  have h1_inv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun f => f.val.app (op Ui)) hC1)) s
  have h1 : ((Scheme.Modules.pullbackComp Wi.ι q).hom.app L).app (Wi.ι ⁻¹ᵁ Wi)
      (((Scheme.Modules.pullbackPushforwardAdjunction Wi.ι).unit.app
        ((Scheme.Modules.pullback q).obj L)).app Wi (uQ.app Ui s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Wi.ι ≫ q)).unit.app L).app Ui s := by
    have hInv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun f => f.val.app (op ((Wi.ι ≫ q) ⁻¹ᵁ Ui)))
        ((Scheme.Modules.pullbackComp Wi.ι q).inv_hom_id_app L)))
      (((Scheme.Modules.pullbackPushforwardAdjunction (Wi.ι ≫ q)).unit.app L).app Ui s)
    exact (congrArg (((Scheme.Modules.pullbackComp Wi.ι q).hom.app _).app _) h1_inv.symm).trans hInv
  have h2 : ((Scheme.Modules.pullbackComp qi Ui.ι).inv.app L).app ((qi ≫ Ui.ι) ⁻¹ᵁ Ui)
      (((Scheme.Modules.pullbackPushforwardAdjunction (qi ≫ Ui.ι)).unit.app L).app Ui s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction qi).unit.app F_Ui).app (Ui.ι ⁻¹ᵁ Ui)
        (((Scheme.Modules.pullbackPushforwardAdjunction Ui.ι).unit.app L).app Ui s) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun f => f.val.app (op Ui)) hC2)) s
  have hN1 := hNat1 ((Scheme.Modules.pullback Wi.ι).obj ((Scheme.Modules.pullback q).obj L))
    ((Scheme.Modules.pullback (Wi.ι ≫ q)).obj L)
    ((Scheme.Modules.pullbackComp Wi.ι q).hom.app L)
    (Scheme.Opens.ι_preimage_self Wi).symm
    (((Scheme.Modules.pullbackPushforwardAdjunction Wi.ι).unit.app
      ((Scheme.Modules.pullback q).obj L)).app Wi (uQ.app Ui s))
  have h3_aux : ∀ (f₁ f₂ : Wi.toScheme ⟶ Y) (hf : f₁ = f₂)
      (h₁ : ⊤ = f₁ ⁻¹ᵁ Ui) (h₂ : ⊤ = f₂ ⁻¹ᵁ Ui),
      ((Scheme.Modules.pullbackCongr hf).hom.app L).app ⊤
        (((Scheme.Modules.pullback f₁).obj L).presheaf.map (eqToHom h₁).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f₁).unit.app L).app Ui s)) =
      ((Scheme.Modules.pullback f₂).obj L).presheaf.map (eqToHom h₂).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f₂).unit.app L).app Ui s) := by
    intro f₁ f₂ hf h₁ h₂; subst hf; rfl
  have h3 := h3_aux (Wi.ι ≫ q) (qi ≫ Ui.ι) (morphismRestrict_ι q Ui).symm
    (Scheme.Opens.ι_preimage_self Wi).symm hTopPre
  have hStepA := congrArg (((Scheme.Modules.pullbackComp qi Ui.ι).inv.app L).app ⊤)
    (congrArg (((Scheme.Modules.pullbackCongr (morphismRestrict_ι q Ui).symm).hom.app L).app ⊤)
      (hN1.trans (congrArg _ h1)))
  have hStepB := congrArg (((Scheme.Modules.pullbackComp qi Ui.ι).inv.app L).app ⊤) h3
  have hStepC := hNat1 ((Scheme.Modules.pullback (qi ≫ Ui.ι)).obj L)
    ((Scheme.Modules.pullback qi).obj F_Ui)
    ((Scheme.Modules.pullbackComp qi Ui.ι).inv.app L)
    hTopPre
    (((Scheme.Modules.pullbackPushforwardAdjunction (qi ≫ Ui.ι)).unit.app L).app Ui s)
  have hStepD := congrArg (((Scheme.Modules.pullback qi).obj F_Ui).presheaf.map (eqToHom hTopPre).op) h2
  have hStepE := (hNatR (Ui.ι ⁻¹ᵁ Ui) (Scheme.Opens.ι_preimage_self Ui).symm
    (((Scheme.Modules.pullbackPushforwardAdjunction Ui.ι).unit.app L).app Ui s)).symm
  exact hStepA.trans (hStepB.trans (hStepC.trans (hStepD.trans hStepE)))

lemma hPullUnitIso {X Y : Scheme.{u}} (q : X ⟶ Y) (L : Y.Modules) (MG : X.Modules)
    (eQ : (Scheme.Modules.pullback q).obj L ≅ MG) (Ui : Y.Opens) (s : Γ(L, Ui))
    (hIso : IsIso (unitToMod ((Scheme.Modules.restrictFunctor Ui.ι).obj L)
      (L.presheaf.map (eqToHom (Scheme.Opens.ι_image_top Ui)).op s))) :
    IsIso (unitToMod ((Scheme.Modules.restrictFunctor (q ⁻¹ᵁ Ui).ι).obj MG)
      (MG.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (q ⁻¹ᵁ Ui))).op
        (eQ.hom.app (q ⁻¹ᵁ Ui) (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app L).app Ui s)))) := by
  let uQ := (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app L
  let Wi := q ⁻¹ᵁ Ui
  let qi : Wi.toScheme ⟶ Ui.toScheme := q ∣_ Ui
  let F_Ui : Ui.toScheme.Modules := (Scheme.Modules.pullback Ui.ι).obj L
  let eUi : (Scheme.Modules.restrictFunctor Ui.ι).obj L ≅ F_Ui :=
    (Scheme.Modules.restrictFunctorIsoPullback Ui.ι).app L
  let eWi : (Scheme.Modules.restrictFunctor Wi.ι).obj MG ≅
      (Scheme.Modules.pullback qi).obj F_Ui :=
    chartTrivEWi q L MG eQ Ui
  let gP_res : Γ(L, Ui.ι ''ᵁ ⊤) := L.presheaf.map (eqToHom (Scheme.Opens.ι_image_top Ui)).op s
  let gW_res : Γ(MG, Wi.ι ''ᵁ ⊤) :=
    MG.presheaf.map (eqToHom (Scheme.Opens.ι_image_top Wi)).op (eQ.hom.app Wi (uQ.app Ui s))
  let χUi : (SheafOfModules.unit Ui.toScheme.ringCatSheaf : Ui.toScheme.Modules) ⟶
      (Scheme.Modules.restrictFunctor Ui.ι).obj L :=
    unitToMod ((Scheme.Modules.restrictFunctor Ui.ι).obj L) gP_res
  let φUi : (SheafOfModules.unit Ui.toScheme.ringCatSheaf : Ui.toScheme.Modules) ⟶ F_Ui :=
    χUi ≫ eUi.hom
  have hφUi_iso : IsIso φUi := @IsIso.comp_isIso _ _ _ _ _ _ _ hIso eUi.isIso_hom
  have hGenPull :=
    («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
      qi F_Ui).1 (Scheme.Modules.Hom.app φUi ⊤ (1 : Γ(Ui.toScheme, ⊤))) ⟨φUi, rfl, hφUi_iso⟩
  let χWi : (SheafOfModules.unit Wi.toScheme.ringCatSheaf : Wi.toScheme.Modules) ⟶
      (Scheme.Modules.restrictFunctor Wi.ι).obj MG :=
    unitToMod ((Scheme.Modules.restrictFunctor Wi.ι).obj MG) gW_res
  let ψWi : (SheafOfModules.unit Wi.toScheme.ringCatSheaf : Wi.toScheme.Modules) ⟶
      (Scheme.Modules.pullback qi).obj F_Ui :=
    χWi ≫ eWi.hom
  have hψWi_iso : IsIso ψWi := by
    apply hGenPull.2 ψWi
    have hψ_1 : Scheme.Modules.Hom.app ψWi ⊤ (1 : Γ(Wi.toScheme, ⊤)) = eWi.hom.app ⊤ gW_res := by
      change eWi.hom.app ⊤ (Scheme.Modules.Hom.app χWi ⊤ (1 : Γ(Wi.toScheme, ⊤))) = _
      dsimp only [χWi]
      erw [unitToMod_app_top_one]
    have hφ1 : Scheme.Modules.Hom.app φUi ⊤ (1 : Γ(Ui.toScheme, ⊤)) = eUi.hom.app ⊤ gP_res := by
      change eUi.hom.app ⊤ (Scheme.Modules.Hom.app χUi ⊤ (1 : Γ(Ui.toScheme, ⊤))) = _
      dsimp only [χUi]
      erw [unitToMod_app_top_one]
    rw [hψ_1, hφ1]
    exact hChartTrivG_sq q L MG eQ Ui s
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ eWi.isIso_hom hψWi_iso

/-- A global section `g` of `M` over `W` whose map `𝒪_W → M|_W` is an isomorphism is a unit
multiple of the generator of some trivialization of `M` over `W`. -/
lemma hUnitToMod_triv_unit {X : Scheme.{u}} (M : X.Modules) (W : X.Opens) (gW : Γ(M, W))
    (hIso : IsIso (unitToMod ((Scheme.Modules.restrictFunctor W.ι).obj M)
      (M.presheaf.map (eqToHom (Scheme.Opens.ι_image_top W)).op gW))) :
    ∃ (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W)
      (u : Γ(X, W)ˣ),
      gW = (u : Γ(X, W)) • Scheme.Modules.trivializationGenerator M t := by
  have hTopW : W.ι ''ᵁ ⊤ = W := Scheme.Opens.ι_image_top W
  let gW_res : Γ(M, W.ι ''ᵁ ⊤) := M.presheaf.map (eqToHom hTopW).op gW
  let χW : (SheafOfModules.unit W.toScheme.ringCatSheaf : W.toScheme.Modules) ⟶
      (Scheme.Modules.restrictFunctor W.ι).obj M :=
    unitToMod ((Scheme.Modules.restrictFunctor W.ι).obj M) gW_res
  let t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W :=
    (Scheme.Modules.overIsoFreeOfRestrictIsoFree M W
      ((@asIso _ _ _ _ χW hIso).symm ≪≫ (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm
  let e1 : Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
    { toFun := fun a => a • gW
      invFun := fun s => X.presheaf.map (eqToHom hTopW.symm).op
        ((W.ι.appIso ⊤).inv ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤) (M.presheaf.map (eqToHom hTopW).op s)))
      map_add' := fun a b => add_smul a b gW
      map_smul' := fun r a => by simp [smul_eq_mul, mul_smul]
      left_inv := fun a => by
        have hApp : M.presheaf.map (eqToHom hTopW).op (a • gW) =
            (@asIso _ _ _ _ χW hIso).hom.val.app (op ⊤)
              ((W.ι.appIso ⊤).hom (X.presheaf.map (eqToHom hTopW).op a)) := by
          rw [M.map_smul]
          have h := unitToMod_val_app ((Scheme.Modules.restrictFunctor W.ι).obj M) gW_res ⊤
            ((W.ι.appIso ⊤).hom (X.presheaf.map (eqToHom hTopW).op a))
          change X.presheaf.map (eqToHom hTopW).op a • gW_res =
            (unitToMod ((Scheme.Modules.restrictFunctor W.ι).obj M) gW_res).val.app (op ⊤)
              ((W.ι.appIso ⊤).hom (X.presheaf.map (eqToHom hTopW).op a))
          rw [h]
          change X.presheaf.map (eqToHom hTopW).op a • gW_res =
            (W.ι.appIso ⊤).inv ((W.ι.appIso ⊤).hom (X.presheaf.map (eqToHom hTopW).op a)) •
              M.presheaf.map (𝟙 _).op gW_res
          rw [Iso.hom_inv_id_apply (W.ι.appIso ⊤), op_id, M.presheaf.map_id, ConcreteCategory.id_apply]
        dsimp only
        rw [hApp]
        have hHI := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (congrArg (fun f => f.val.app (op ⊤)) (@asIso _ _ _ _ χW hIso).hom_inv_id))
          ((W.ι.appIso ⊤).hom (X.presheaf.map (eqToHom hTopW).op a))
        erw [hHI]
        change X.presheaf.map (eqToHom hTopW.symm).op
          ((W.ι.appIso ⊤).inv ((W.ι.appIso ⊤).hom (X.presheaf.map (eqToHom hTopW).op a))) = a
        rw [Iso.hom_inv_id_apply (W.ι.appIso ⊤)]
        change (X.presheaf.map (eqToHom hTopW).op ≫ X.presheaf.map (eqToHom hTopW.symm).op) a = a
        rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
        rfl
      right_inv := fun s => by
        dsimp only
        have hIH := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (congrArg (fun f => f.val.app (op ⊤)) (@asIso _ _ _ _ χW hIso).inv_hom_id))
          (M.presheaf.map (eqToHom hTopW).op s)
        have hApp : M.presheaf.map (eqToHom hTopW).op
            ((X.presheaf.map (eqToHom hTopW.symm).op
              ((W.ι.appIso ⊤).inv ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤)
                (M.presheaf.map (eqToHom hTopW).op s)))) • gW) =
            M.presheaf.map (eqToHom hTopW).op s := by
          rw [M.map_smul]
          have hComp : X.presheaf.map (eqToHom hTopW).op
              (X.presheaf.map (eqToHom hTopW.symm).op
                ((W.ι.appIso ⊤).inv ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤)
                  (M.presheaf.map (eqToHom hTopW).op s)))) =
              (W.ι.appIso ⊤).inv ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤)
                (M.presheaf.map (eqToHom hTopW).op s)) := by
            change (X.presheaf.map (eqToHom hTopW.symm).op ≫ X.presheaf.map (eqToHom hTopW).op) _ = _
            rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
              CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
          rw [hComp]
          have hStep : (W.ι.appIso ⊤).inv ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤)
                (M.presheaf.map (eqToHom hTopW).op s)) • gW_res =
              (@asIso _ _ _ _ χW hIso).hom.val.app (op ⊤)
                ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤) (M.presheaf.map (eqToHom hTopW).op s)) := by
            let c0 : Γ(X, W.ι ''ᵁ ⊤) := (W.ι.appIso ⊤).inv ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤)
              (M.presheaf.map (eqToHom hTopW).op s))
            have h := unitToMod_val_app ((Scheme.Modules.restrictFunctor W.ι).obj M) gW_res ⊤
              ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤)
                (M.presheaf.map (eqToHom hTopW).op s))
            change c0 • gW_res =
              (unitToMod ((Scheme.Modules.restrictFunctor W.ι).obj M) gW_res).val.app (op ⊤)
                ((@asIso _ _ _ _ χW hIso).inv.val.app (op ⊤)
                  (M.presheaf.map (eqToHom hTopW).op s))
            rw [h]
            change c0 • gW_res = c0 • M.presheaf.map (𝟙 _).op gW_res
            rw [op_id, M.presheaf.map_id, ConcreteCategory.id_apply]
          exact hStep.trans hIH
        have hInv := congrArg (M.presheaf.map (eqToHom hTopW.symm).op) hApp
        have hCancel : ∀ x : Γ(M, W),
            M.presheaf.map (eqToHom hTopW.symm).op (M.presheaf.map (eqToHom hTopW).op x) = x := fun x => by
          change (M.presheaf.map (eqToHom hTopW).op ≫ M.presheaf.map (eqToHom hTopW.symm).op) x = x
          rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
            CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        rw [hCancel, hCancel] at hInv
        exact hInv }
  let eLin : Γ(X, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
    e1.trans (Scheme.Modules.trivializationCoordinate M t (𝟙 W))
  have hMul : eLin 1 * eLin.symm 1 = 1 := by
    have h1 := map_smul eLin (eLin.symm 1) (1 : Γ(X, W))
    rw [smul_eq_mul, mul_one, eLin.apply_symm_apply, smul_eq_mul, mul_comm] at h1
    exact h1.symm
  let u : Γ(X, W)ˣ := Units.mkOfMulEqOne (eLin 1) (eLin.symm 1) hMul
  refine ⟨t, u, ?_⟩
  have hCoord := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M t (𝟙 W) gW
  simpa [u, eLin, e1] using hCoord


lemma hPullUnitNat {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (N : X.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ N) {U V : Y.Opens} (i : U ⟶ V) (s : Γ(M, V)) :
    let u := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
    N.presheaf.map ((Opens.map f.base).map i).op (e.hom.app (f ⁻¹ᵁ V) (u.app V s)) =
      e.hom.app (f ⁻¹ᵁ U) (u.app U (M.presheaf.map i.op s)) := by
  intro u
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (e.hom.val.naturality ((Opens.map f.base).map i).op)) (u.app V s)
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (u.val.naturality i.op)) s
  exact h1.symm.trans (congrArg (e.hom.app (f ⁻¹ᵁ U)) h2.symm)

lemma appLE_hom_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst h; rfl

lemma hPullUnitSmul {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (N : X.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ N) {V : Y.Opens} (r : Γ(Y, V)) (s : Γ(M, V)) :
    let u := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
    e.hom.app (f ⁻¹ᵁ V) (u.app V (r • s)) = f.app V r • e.hom.app (f ⁻¹ᵁ V) (u.app V s) := by
  intro u
  have h1 : u.app V (r • s) = r • u.app V s :=
    (u.val.app (op V)).hom.map_smul r s
  let x : ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ V)) := u.app V s
  have h1' : (u.app V (r • s) : ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ V))) =
      f.app V r • x := h1
  exact (congrArg (e.hom.app (f ⁻¹ᵁ V)) h1').trans (Scheme.Modules.Hom.app_smul e.hom (f.app V r) x)


lemma hTrivUnitIso {Y : Scheme.{u}} (M : Y.Modules) (V : Y.Opens)
    (t : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ M.over V) :
    IsIso (unitToMod ((Scheme.Modules.restrictFunctor V.ι).obj M)
      (M.presheaf.map (eqToHom (Scheme.Opens.ι_image_top V)).op
        (Scheme.Modules.trivializationGenerator M t))) := by
  have hV_le : ∀ (O : V.toScheme.Opens), V.ι ''ᵁ O ≤ V := fun _ _ ⟨y, _, hy⟩ => hy ▸ y.2
  have hTopV : V.ι ''ᵁ ⊤ = V := Scheme.Opens.ι_image_top V
  let gV := Scheme.Modules.trivializationGenerator M t
  let gV_res : Γ(M, V.ι ''ᵁ ⊤) := M.presheaf.map (eqToHom hTopV).op gV
  let χV := unitToMod ((Scheme.Modules.restrictFunctor V.ι).obj M) gV_res
  have hAppIso : ∀ O : (V.toScheme.Opens)ᵒᵖ, IsIso (χV.val.app O) := by
    intro O
    let hO : V.ι ''ᵁ O.unop ⟶ V := homOfLE (hV_le O.unop)
    have hEqO : ∀ a : Γ(V.toScheme, O.unop),
        (χV.val.app O a : M.val.obj (op (V.ι ''ᵁ O.unop))) =
          ((V.ι.appIso O.unop).inv a) • M.presheaf.map hO.op gV := by
      intro a
      let b : Γ(Y, V.ι ''ᵁ O.unop) := (V.ι.appIso O.unop).inv a
      let sV : Γ(M, V.ι ''ᵁ O.unop) :=
        M.presheaf.map (hO ≫ eqToHom hTopV.symm).op gV_res
      have h := unitToMod_val_app ((Scheme.Modules.restrictFunctor V.ι).obj M) gV_res O.unop a
      change ((unitToMod ((Scheme.Modules.restrictFunctor V.ι).obj M) gV_res).val.app O a :
          M.val.obj (op (V.ι ''ᵁ O.unop))) =
        ((V.ι.appIso O.unop).inv a) • M.presheaf.map hO.op gV
      rw [h]
      change b • sV = b • M.presheaf.map hO.op gV
      congr 1
      change (M.presheaf.map (eqToHom hTopV).op ≫ M.presheaf.map (hO ≫ eqToHom hTopV.symm).op) gV = _
      rw [← Functor.map_comp]; rfl
    let invO : ((Scheme.Modules.restrictFunctor V.ι).obj M).val.obj O ⟶
        (SheafOfModules.unit V.toScheme.ringCatSheaf).val.obj O :=
      ModuleCat.ofHom (R := V.toScheme.ringCatSheaf.obj.obj O)
        (X := ((Scheme.Modules.restrictFunctor V.ι).obj M).val.obj O)
        (Y := (SheafOfModules.unit V.toScheme.ringCatSheaf).val.obj O)
        { toFun := fun s => (V.ι.appIso O.unop).hom (Scheme.Modules.trivializationCoordinate M t hO s)
          map_add' := fun s₁ s₂ => by
            let x₁ : Γ(M, V.ι ''ᵁ O.unop) := s₁
            let x₂ : Γ(M, V.ι ''ᵁ O.unop) := s₂
            change (V.ι.appIso O.unop).hom (Scheme.Modules.trivializationCoordinate M t hO (x₁ + x₂)) =
              (V.ι.appIso O.unop).hom (Scheme.Modules.trivializationCoordinate M t hO x₁) +
              (V.ι.appIso O.unop).hom (Scheme.Modules.trivializationCoordinate M t hO x₂)
            rw [map_add, map_add]
          map_smul' := fun r s => by
            let r' : Γ(V.toScheme, O.unop) := r
            let s' : Γ(M, V.ι ''ᵁ O.unop) := s
            change (V.ι.appIso O.unop).hom (Scheme.Modules.trivializationCoordinate M t hO
                ((V.ι.appIso O.unop).inv r' • s')) =
              r' * (V.ι.appIso O.unop).hom (Scheme.Modules.trivializationCoordinate M t hO s')
            rw [map_smul, smul_eq_mul, map_mul, Iso.inv_hom_id_apply (V.ι.appIso O.unop)] }
    refine ⟨⟨invO, ?_, ?_⟩⟩
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro (a : Γ(V.toScheme, O.unop))
      change (V.ι.appIso O.unop).hom (Scheme.Modules.trivializationCoordinate M t hO (χV.val.app O a)) = a
      rw [hEqO a, map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one, Iso.inv_hom_id_apply (V.ι.appIso O.unop)]
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro (s : Γ(M, V.ι ''ᵁ O.unop))
      change χV.val.app O ((V.ι.appIso O.unop).hom (Scheme.Modules.trivializationCoordinate M t hO s)) = s
      rw [hEqO, Iso.hom_inv_id_apply (V.ι.appIso O.unop)]
      exact (Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M t hO s).symm
  refine ⟨⟨⟨{ app := fun O => @inv _ _ _ _ (χV.val.app O) (hAppIso O)
              naturality := fun {O₁ O₂} f => by
                have := hAppIso O₁; have := hAppIso O₂
                have hNat := χV.val.naturality f
                symm; rw [IsIso.inv_comp_eq, ← Category.assoc]
                have h2 := congrArg (fun g => g ≫
                  (ModuleCat.restrictScalars (V.toScheme.ringCatSheaf.obj.map f).hom).map
                    (inv (χV.val.app O₂))) hNat
                dsimp at h2
                rw [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
                  CategoryTheory.Functor.map_id, Category.comp_id] at h2
                exact h2 }⟩,
    by apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro O; exact @IsIso.hom_inv_id _ _ _ _ (χV.val.app O) (hAppIso O),
    by apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro O; exact @IsIso.inv_hom_id _ _ _ _ (χV.val.app O) (hAppIso O)⟩⟩

end HodgeAtoms.LineIncidence
