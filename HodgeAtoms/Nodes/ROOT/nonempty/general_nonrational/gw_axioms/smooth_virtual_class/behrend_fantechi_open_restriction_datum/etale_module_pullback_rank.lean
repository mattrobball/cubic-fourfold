module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

theorem transport_rank_scalars
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}}
    (eR : R₁ ≅ R₂) (A : SheafOfModules.{u + 1} R₂) (r : ℕ)
    (q : A.LocalGeneratorsData.{u + 1}) (hq_lf : q.IsLocallyFreeData)
    (hq_rk : ∀ i, Nonempty ((q.generators i).I ≃ Fin r)) :
    ∃ q' : ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj A).LocalGeneratorsData.{u + 1},
      q'.IsLocallyFreeData ∧ ∀ i, Nonempty ((q'.generators i).I ≃ Fin r) := by
  let restrictScalarsEquiv : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {S₁ S₂ : Sheaf J RingCat.{u + 1}} (eS : S₁ ≅ S₂),
      SheafOfModules.{u + 1} S₂ ≌ SheafOfModules.{u + 1} S₁ := fun {C _ J S₁ S₂} eS =>
    let res := SheafOfModules.restrictScalars.{u + 1} eS.hom
    let inv := SheafOfModules.restrictScalars.{u + 1} eS.inv
    { functor := res
      inverse := inv
      unitIso := NatIso.ofComponents (fun B =>
        { hom := { val :=
            { app := fun U =>
                (ModuleCat.ofHom (R := S₂.obj.obj U)
                  (X := B.val.obj U) (Y := (inv.obj (res.obj B)).val.obj U)
                  { toFun := id, map_add' := fun _ _ => rfl,
                    map_smul' := fun s m => by
                      dsimp only [id_eq, RingHom.id_apply]
                      have hc : eS.hom.hom.app U (eS.inv.hom.app U s) = s :=
                        ConcreteCategory.congr_hom
                          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eS.inv_hom_id) U) s
                      change s • m = (eS.hom.hom.app U (eS.inv.hom.app U s)) • m
                      exact congrArg (· • m) hc.symm })
              naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
          inv := { val :=
            { app := fun U =>
                (ModuleCat.ofHom (R := S₂.obj.obj U)
                  (X := (inv.obj (res.obj B)).val.obj U) (Y := B.val.obj U)
                  { toFun := id, map_add' := fun _ _ => rfl,
                    map_smul' := fun s m => by
                      dsimp only [id_eq, RingHom.id_apply]
                      let m' : B.val.obj U := m
                      have hc : eS.hom.hom.app U (eS.inv.hom.app U s) = s :=
                        ConcreteCategory.congr_hom
                          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eS.inv_hom_id) U) s
                      change (eS.hom.hom.app U (eS.inv.hom.app U s)) • m' = s • m'
                      exact congrArg (· • m') hc })
              naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
          hom_inv_id := by ext U x; rfl
          inv_hom_id := by ext U x; rfl }) (fun _ => by ext U x; rfl)
      counitIso := NatIso.ofComponents (fun B =>
        { hom := { val :=
            { app := fun U =>
                (ModuleCat.ofHom (R := S₁.obj.obj U)
                  (X := (res.obj (inv.obj B)).val.obj U) (Y := B.val.obj U)
                  { toFun := id, map_add' := fun _ _ => rfl,
                    map_smul' := fun s m => by
                      dsimp only [id_eq, RingHom.id_apply]
                      let m' : B.val.obj U := m
                      have hc : eS.inv.hom.app U (eS.hom.hom.app U s) = s :=
                        ConcreteCategory.congr_hom
                          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eS.hom_inv_id) U) s
                      change (eS.inv.hom.app U (eS.hom.hom.app U s)) • m' = s • m'
                      exact congrArg (· • m') hc })
              naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
          inv := { val :=
            { app := fun U =>
                (ModuleCat.ofHom (R := S₁.obj.obj U)
                  (X := B.val.obj U) (Y := (res.obj (inv.obj B)).val.obj U)
                  { toFun := id, map_add' := fun _ _ => rfl,
                    map_smul' := fun s m => by
                      dsimp only [id_eq, RingHom.id_apply]
                      have hc : eS.inv.hom.app U (eS.hom.hom.app U s) = s :=
                        ConcreteCategory.congr_hom
                          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eS.hom_inv_id) U) s
                      change s • m = (eS.inv.hom.app U (eS.hom.hom.app U s)) • m
                      exact congrArg (· • m) hc.symm })
              naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
          hom_inv_id := by ext U x; rfl
          inv_hom_id := by ext U x; rfl }) (fun _ => by ext U x; rfl)
      functor_unitIso_comp := fun _ => by ext U x; rfl }
  let restrictScalarsUnitIso : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {S₁ S₂ : Sheaf J RingCat.{u + 1}} (eS : S₁ ≅ S₂),
      SheafOfModules.unit S₁ ≅
        (SheafOfModules.restrictScalars.{u + 1} eS.hom).obj (SheafOfModules.unit S₂) :=
    fun {C _ J S₁ S₂} eS =>
      { hom := { val :=
          { app := fun U =>
              (ModuleCat.ofHom (R := S₁.obj.obj U)
                (X := (SheafOfModules.unit S₁).val.obj U)
                (Y := ((SheafOfModules.restrictScalars.{u + 1} eS.hom).obj
                  (SheafOfModules.unit S₂)).val.obj U)
                { toFun := eS.hom.hom.app U
                  map_add' := fun a b => map_add _ a b
                  map_smul' := fun a b => by
                    let a' : S₁.obj.obj U := a
                    let b' : S₁.obj.obj U := b
                    exact map_mul (eS.hom.hom.app U).hom a' b' })
            naturality := fun {U V} f => by
              apply ModuleCat.hom_ext
              apply LinearMap.ext; intro a
              exact ConcreteCategory.congr_hom (eS.hom.hom.naturality f) a } }
        inv := { val :=
          { app := fun U =>
              (ModuleCat.ofHom (R := S₁.obj.obj U)
                (X := ((SheafOfModules.restrictScalars.{u + 1} eS.hom).obj
                  (SheafOfModules.unit S₂)).val.obj U)
                (Y := (SheafOfModules.unit S₁).val.obj U)
                { toFun := eS.inv.hom.app U
                  map_add' := fun a b => map_add _ a b
                  map_smul' := fun a b => by
                    let a' : S₁.obj.obj U := a
                    let b' : S₂.obj.obj U := b
                    have hm : eS.inv.hom.app U (eS.hom.hom.app U a' * b') =
                        eS.inv.hom.app U (eS.hom.hom.app U a') * eS.inv.hom.app U b' :=
                      map_mul (eS.inv.hom.app U).hom _ b'
                    have hc : eS.inv.hom.app U (eS.hom.hom.app U a') = a' :=
                      ConcreteCategory.congr_hom
                        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eS.hom_inv_id) U) a'
                    rw [hc] at hm
                    exact hm })
            naturality := fun {U V} f => by
              apply ModuleCat.hom_ext
              apply LinearMap.ext; intro a
              exact ConcreteCategory.congr_hom (eS.inv.hom.naturality f) a } }
        hom_inv_id := by
          ext U
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eS.hom_inv_id) U) 1
        inv_hom_id := by
          ext U a
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eS.inv_hom_id) U) a }
  let restrictScalarsOverIso (X₀ : C) :
      (SheafOfModules.restrictScalars.{u + 1}
        (((Over.forget X₀).sheafPushforwardContinuous RingCat.{u + 1}
          (J.over X₀)
          J).mapIso eR).hom).obj
        (A.over X₀) ≅
        ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj A).over X₀ :=
    { hom := { val :=
        { app := fun U =>
            (ModuleCat.ofHom (R := (R₁.over X₀).obj.obj U)
              (X := ((SheafOfModules.restrictScalars.{u + 1}
                (((Over.forget X₀).sheafPushforwardContinuous RingCat.{u + 1}
                  (J.over X₀)
                  J).mapIso eR).hom).obj
                (A.over X₀)).val.obj U)
              (Y := (((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj A).over X₀).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
          naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
      inv := { val :=
        { app := fun U =>
            (ModuleCat.ofHom (R := (R₁.over X₀).obj.obj U)
              (X := (((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj A).over X₀).val.obj U)
              (Y := ((SheafOfModules.restrictScalars.{u + 1}
                (((Over.forget X₀).sheafPushforwardContinuous RingCat.{u + 1}
                  (J.over X₀)
                  J).mapIso eR).hom).obj
                (A.over X₀)).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
          naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl }
  let res := SheafOfModules.restrictScalars.{u + 1} eR.hom
  let eR_over (i : q.I) : R₁.over (q.X i) ≅ R₂.over (q.X i) :=
    ((Over.forget (q.X i)).sheafPushforwardContinuous RingCat.{u + 1}
      (J.over (q.X i))
      J).mapIso eR
  have hPres (i : q.I) :
      PreservesColimitsOfSize.{u + 1, u + 1} (SheafOfModules.restrictScalars.{u + 1} (eR_over i).hom) :=
    (restrictScalarsEquiv (eR_over i)).toAdjunction.leftAdjoint_preservesColimits
  let q' : (res.obj A).LocalGeneratorsData.{u + 1} :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := fun i =>
        letI := hPres i
        (q.generators i).mapIso (SheafOfModules.restrictScalars.{u + 1} (eR_over i).hom)
          (restrictScalarsUnitIso (eR_over i)) (restrictScalarsOverIso (q.X i)) }
  have hq'_lf : q'.IsLocallyFreeData := by
    constructor
    intro i
    have := hq_lf.isIso i
    have := hPres i
    exact SheafOfModules.GeneratingSections.isIso_mapIso_π (q.generators i)
      (SheafOfModules.restrictScalars.{u + 1} (eR_over i).hom)
      (restrictScalarsUnitIso (eR_over i)) (restrictScalarsOverIso (q.X i))
  have hq'_rk : ∀ i : q'.I, Nonempty ((q'.generators i).I ≃ Fin r) := fun i => by
    have := hPres i
    have hI : (q'.generators i).I = (q.generators i).I :=
      SheafOfModules.GeneratingSections.mapIso_I (q.generators i)
        (SheafOfModules.restrictScalars.{u + 1} (eR_over i).hom)
        (restrictScalarsUnitIso (eR_over i)) (restrictScalarsOverIso (q.X i))
    rw [hI]
    exact hq_rk i
  exact ⟨q', hq'_lf, hq'_rk⟩

set_option backward.isDefEq.respectTransparency false in
private theorem slicePost_pushforward_isEquivalence
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    (hTopIff : ∀ W S, S ∈ J W ↔ S.functorPushforward F ∈ K (F.obj W))
    {R_C : Sheaf J RingCat.{u + 1}} {R_D : Sheaf K RingCat.{u + 1}}
    (ringIso : R_C ≅ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D)
    (W : C) (hEqW : (Over.post F : Over W ⥤ Over (F.obj W)).IsEquivalence)
    [(Over.post F : Over W ⥤ Over (F.obj W)).IsContinuous (J.over W) (K.over (F.obj W))] :
    let ringIsoW : R_C.over W ≅
        ((Over.post F).sheafPushforwardContinuous RingCat.{u + 1}
          (J.over W) (K.over (F.obj W))).obj (R_D.over (F.obj W)) :=
      ObjectProperty.isoMk _ (Functor.isoWhiskerLeft (Over.forget W).op
        ((sheafToPresheaf _ _).mapIso ringIso))
    (SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J.over W)
      (K := K.over (F.obj W)) ringIsoW.hom).IsEquivalence := by
  have typeFunctor_map_comp_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E] (G : E ⥤ Type (u + 1))
      {X₀ Y₀ Z₀ : E} (f : X₀ ⟶ Y₀) (g : Y₀ ⟶ Z₀) (x : G.obj X₀),
      G.map g (G.map f x) = G.map (f ≫ g) x := by
    intro E _ G X₀ Y₀ Z₀ f g x; rw [G.map_comp]; rfl
  have typeFunctor_map_id_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E] (G : E ⥤ Type (u + 1))
      {X₀ : E} (x : G.obj X₀), G.map (𝟙 X₀) x = x := by
    intro E _ G X₀ x; rw [G.map_id]; rfl
  have presheafOfModules_map_comp_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E]
      {R : Eᵒᵖ ⥤ RingCat.{u + 1}} (B : PresheafOfModules.{u + 1} R)
      {U₀ V₀ W₀ : Eᵒᵖ} (f : U₀ ⟶ V₀) (g : V₀ ⟶ W₀) (b : B.obj U₀),
      B.map g (B.map f b) = B.map (f ≫ g) b := by
    intro E _ R B U₀ V₀ W₀ f g b
    exact (ConcreteCategory.congr_hom (B.map_comp f g) b).symm
  have presheafOfModules_map_id_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E]
      {R : Eᵒᵖ ⥤ RingCat.{u + 1}} (B : PresheafOfModules.{u + 1} R)
      {U₀ : Eᵒᵖ} (b : B.obj U₀), B.map (𝟙 U₀) b = b := by
    intro E _ R B U₀ b
    exact ConcreteCategory.congr_hom (B.map_id _) b
  let EW := (Over.post F : Over W ⥤ Over (F.obj W)).asEquivalence
  have hInvCont : EW.inverse.IsContinuous (K.over (F.obj W)) (J.over W) := by
    refine ⟨fun G => ?_⟩
    intro Z' S' hS' x hx
    let eZ : (Over.post F).obj (EW.inverse.obj Z') ≅ Z' := EW.counitIso.app Z'
    have hS_Y : (S'.pullback eZ.hom).functorPullback (Over.post F) ∈
        (J.over W) (EW.inverse.obj Z') := by
      refine (hTopIff (EW.inverse.obj Z').left _).2 ?_
      have hcov : S'.pullback eZ.hom ∈ (K.over (F.obj W)) ((Over.post F).obj (EW.inverse.obj Z')) :=
        (K.over (F.obj W)).pullback_stable eZ.hom hS'
      refine K.superset_covering ?_ hcov
      rintro Q' k ⟨Q, a, hQ, ha, hka⟩
      let Q_lift := EW.inverse.obj Q
      let eQ : (Over.post F).obj Q_lift ≅ Q := EW.counitIso.app Q
      let m := (Over.post F).preimage (eQ.hom ≫ a)
      refine ⟨Q_lift.left, m.left, hQ ≫ eQ.inv.left, ?_, ?_⟩
      · refine ⟨Q_lift, m, 𝟙 _, ?_, (Category.id_comp _).symm⟩
        change S' ((Over.post F).map m ≫ eZ.hom)
        rw [(Over.post F).map_preimage, Category.assoc]
        exact S'.downward_closed ha eQ.hom
      · change k = (hQ ≫ eQ.inv.left) ≫ F.map m.left
        have hm : F.map m.left = eQ.hom.left ≫ a.left :=
          congrArg CommaMorphism.left ((Over.post F).map_preimage (eQ.hom ≫ a))
        have hhi : eQ.inv.left ≫ eQ.hom.left = 𝟙 Q.left :=
          congrArg CommaMorphism.left eQ.inv_hom_id
        rw [hm, Category.assoc, ← Category.assoc eQ.inv.left, hhi, Category.id_comp]
        exact hka
    let xY : Presieve.FamilyOfElements G.obj
        ((S'.pullback eZ.hom).functorPullback (Over.post F) : Presieve (EW.inverse.obj Z')) :=
      fun Q a ha => G.obj.map (EW.unitIso.app Q).hom.op (x ((Over.post F).map a ≫ eZ.hom) ha)
    have hxY : xY.Compatible := by
      intro Q₁ Q₂ Q₃ k₁ k₂ a₁ a₂ ha₁ ha₂ heq
      have hcomp := hx ((Over.post F).map k₁) ((Over.post F).map k₂) ha₁ ha₂ (by
        rw [← Category.assoc, ← Category.assoc, ← (Over.post F).map_comp, ← (Over.post F).map_comp, heq])
      change G.obj.map (EW.inverse.map ((Over.post F).map k₁)).op (x ((Over.post F).map a₁ ≫ eZ.hom) ha₁) =
        G.obj.map (EW.inverse.map ((Over.post F).map k₂)).op (x ((Over.post F).map a₂ ≫ eZ.hom) ha₂) at hcomp
      have hu₁ : k₁ ≫ (EW.unitIso.app Q₁).hom = (EW.unitIso.app Q₃).hom ≫ EW.inverse.map ((Over.post F).map k₁) :=
        EW.unitIso.hom.naturality k₁
      have hu₂ : k₂ ≫ (EW.unitIso.app Q₂).hom = (EW.unitIso.app Q₃).hom ≫ EW.inverse.map ((Over.post F).map k₂) :=
        EW.unitIso.hom.naturality k₂
      change G.obj.map k₁.op (G.obj.map (EW.unitIso.app Q₁).hom.op _) =
        G.obj.map k₂.op (G.obj.map (EW.unitIso.app Q₂).hom.op _)
      erw [typeFunctor_map_comp_apply, typeFunctor_map_comp_apply, ← op_comp, ← op_comp,
        hu₁, hu₂, op_comp, op_comp, ← typeFunctor_map_comp_apply, ← typeFunctor_map_comp_apply]
      exact congrArg (G.obj.map (EW.unitIso.app Q₃).hom.op) hcomp
    obtain ⟨t, ht, huniq⟩ := (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 G.2 _ hS_Y xY hxY
    refine ⟨t, fun Q' f hf => ?_, fun t' ht' => huniq t' (fun Q a ha => ?_)⟩
    · let m := (Over.post F).preimage ((EW.counitIso.app Q').hom ≫ f ≫ eZ.inv)
      have hm : (Over.post F).map m ≫ eZ.hom = (EW.counitIso.app Q').hom ≫ f := by
        rw [(Over.post F).map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hm_mem : ((S'.pullback eZ.hom).functorPullback (Over.post F)) m := by
        change S' ((Over.post F).map m ≫ eZ.hom)
        rw [hm]
        exact S'.downward_closed hf (EW.counitIso.app Q').hom
      have h1 := ht m hm_mem
      have hm_direct : m = EW.inverse.map f := by
        apply (Over.post F).map_injective
        rw [(Over.post F).map_preimage]
        rw [← cancel_mono (EW.counitIso.app Z').hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
        exact (EW.counitIso.hom.naturality f).symm
      have h4 : xY m hm_mem = x f hf := by
        have h6 := hx (𝟙 ((Over.post F).obj (EW.inverse.obj Q'))) (EW.counitIso.app Q').hom
          hm_mem hf (by rw [Category.id_comp, hm])
        change G.obj.map (EW.inverse.map (𝟙 _)).op (x ((Over.post F).map m ≫ eZ.hom) hm_mem) =
          G.obj.map (EW.inverse.map (EW.counitIso.app Q').hom).op (x f hf) at h6
        rw [EW.inverse.map_id, op_id, typeFunctor_map_id_apply] at h6
        have h7 := congrArg (G.obj.map (EW.unitIso.app (EW.inverse.obj Q')).hom.op) h6
        change xY m hm_mem = G.obj.map (EW.unitIso.app (EW.inverse.obj Q')).hom.op
          (G.obj.map (EW.inverse.map (EW.counitIso.app Q').hom).op (x f hf)) at h7
        erw [typeFunctor_map_comp_apply, ← op_comp] at h7
        erw [EW.unit_inverse_comp Q'] at h7
        erw [op_id, typeFunctor_map_id_apply] at h7
        exact h7
      change G.obj.map (EW.inverse.map f).op t = x f hf
      rw [← hm_direct, h1, h4]
    · have h1 := ht' ((Over.post F).map a ≫ eZ.hom) ha
      have h2 : a = (EW.unitIso.app Q).hom ≫ EW.inverse.map ((Over.post F).map a ≫ eZ.hom) := by
        rw [EW.inverse.map_comp, ← Category.assoc]
        have hnat : (EW.unitIso.app Q).hom ≫ EW.inverse.map ((Over.post F).map a) =
            a ≫ (EW.unitIso.app (EW.inverse.obj Z')).hom :=
          (EW.unitIso.hom.naturality a).symm
        rw [hnat, Category.assoc]
        erw [EW.unit_inverse_comp Z', Category.comp_id]
      change G.obj.map a.op t' =
        G.obj.map (EW.unitIso.app Q).hom.op (x ((Over.post F).map a ≫ eZ.hom) ha)
      change G.obj.map (EW.inverse.map ((Over.post F).map a ≫ eZ.hom)).op t' =
        x ((Over.post F).map a ≫ eZ.hom) ha at h1
      rw [← h1]
      erw [typeFunctor_map_comp_apply, ← op_comp, ← h2]
      rfl
  intro ringIsoW
  let PushW := SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J.over W)
    (K := K.over (F.obj W)) ringIsoW.hom
  let counitOp : 𝟭 (Over (F.obj W))ᵒᵖ ≅ EW.inverse.op ⋙ (Over.post F).op :=
    NatIso.ofComponents (fun U => (EW.counitIso.app U.unop).op) (fun {U V} k => by
      change k ≫ (EW.counitIso.app V.unop).hom.op =
        (EW.counitIso.app U.unop).hom.op ≫ ((Over.post F).map (EW.inverse.map k.unop)).op
      rw [← Quiver.Hom.op_unop k, ← op_comp, ← op_comp]
      exact congrArg Quiver.Hom.op (EW.counitIso.hom.naturality k.unop).symm)
  let ringIsoWInv : R_D.over (F.obj W) ≅
      (EW.inverse.sheafPushforwardContinuous RingCat.{u + 1}
        (K.over (F.obj W)) (J.over W)).obj (R_C.over W) :=
    ObjectProperty.isoMk _
      ((Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight counitOp (R_D.over (F.obj W)).obj ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft EW.inverse.op
          ((sheafToPresheaf _ _).mapIso ringIsoW.symm))
  let PullW := SheafOfModules.pushforward.{u + 1} (F := EW.inverse) (J := K.over (F.obj W))
    (K := J.over W) ringIsoWInv.hom
  let eqv : SheafOfModules.{u + 1} (R_D.over (F.obj W)) ≌ SheafOfModules.{u + 1} (R_C.over W) :=
    { functor := PushW
      inverse := PullW
      unitIso := NatIso.ofComponents (fun B =>
        { hom := { val :=
            { app := fun U =>
                (ModuleCat.ofHom (R := (R_D.over (F.obj W)).obj.obj U)
                  (X := B.val.obj U) (Y := (PullW.obj (PushW.obj B)).val.obj U)
                  { toFun := fun b => B.val.map (EW.counitIso.app U.unop).hom.op b
                    map_add' := fun _ _ => map_add _ _ _
                    map_smul' := fun r b => by
                      dsimp only [RingHom.id_apply]
                      have h := (B.val.map (EW.counitIso.app U.unop).hom.op).hom.map_smul r b
                      let U' : Cᵒᵖ := op (EW.inverse.obj U.unop).left
                      let r₀ : ((F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D).obj.obj U' :=
                        (R_D.over (F.obj W)).obj.map (EW.counitIso.app U.unop).hom.op r
                      have hc : ringIso.hom.hom.app U' (ringIso.inv.hom.app U' r₀) = r₀ :=
                        ConcreteCategory.congr_hom
                          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.inv_hom_id) U') r₀
                      change B.val.map (EW.counitIso.app U.unop).hom.op (r • b) =
                        (ringIso.hom.hom.app U' (ringIso.inv.hom.app U' r₀)) •
                        B.val.map (EW.counitIso.app U.unop).hom.op b
                      rw [hc]
                      exact h })
              naturality := fun {U V} k => by
                apply ModuleCat.hom_ext; ext b
                have hnat : (EW.counitIso.app U.unop).hom.op ≫
                    ((Over.post F).map (EW.inverse.map k.unop)).op =
                    k ≫ (EW.counitIso.app V.unop).hom.op := by
                  rw [← Quiver.Hom.op_unop k, ← op_comp, ← op_comp]
                  exact congrArg Quiver.Hom.op (EW.counitIso.hom.naturality k.unop)
                change B.val.map (EW.counitIso.app V.unop).hom.op (B.val.map k b) =
                  B.val.map ((Over.post F).map (EW.inverse.map k.unop)).op
                    (B.val.map (EW.counitIso.app U.unop).hom.op b)
                erw [presheafOfModules_map_comp_apply, presheafOfModules_map_comp_apply, hnat]
                rfl } }
          inv := { val :=
            { app := fun U =>
                (ModuleCat.ofHom (R := (R_D.over (F.obj W)).obj.obj U)
                  (X := (PullW.obj (PushW.obj B)).val.obj U) (Y := B.val.obj U)
                  { toFun := fun b => B.val.map (EW.counitIso.app U.unop).inv.op b
                    map_add' := fun _ _ => map_add _ _ _
                    map_smul' := fun r b => by
                      dsimp only [RingHom.id_apply]
                      let U' : Cᵒᵖ := op (EW.inverse.obj U.unop).left
                      let r₀ : ((F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D).obj.obj U' :=
                        (R_D.over (F.obj W)).obj.map (EW.counitIso.app U.unop).hom.op r
                      let r' : (R_D.over (F.obj W)).obj.obj (op ((Over.post F).obj (EW.inverse.obj U.unop))) :=
                        ringIso.hom.hom.app U' (ringIso.inv.hom.app U' r₀)
                      let b' : B.val.obj (op ((Over.post F).obj (EW.inverse.obj U.unop))) := b
                      have h := (B.val.map (EW.counitIso.app U.unop).inv.op).hom.map_smul r' b'
                      have hc : r' = r₀ :=
                        ConcreteCategory.congr_hom
                          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.inv_hom_id) U') r₀
                      have hc2 : (R_D.over (F.obj W)).obj.map (EW.counitIso.app U.unop).inv.op
                          ((R_D.over (F.obj W)).obj.map (EW.counitIso.app U.unop).hom.op r) = r := by
                        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
                          ← op_comp, Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]; rfl
                      change B.val.map (EW.counitIso.app U.unop).inv.op (r' • b') =
                        r • B.val.map (EW.counitIso.app U.unop).inv.op b'
                      rw [h]
                      let b'' : B.val.obj U := B.val.map (EW.counitIso.app U.unop).inv.op b'
                      change ((R_D.over (F.obj W)).obj.map (EW.counitIso.app U.unop).inv.op r') • b'' =
                        r • b''
                      rw [hc, hc2] })
              naturality := fun {U V} k => by
                apply ModuleCat.hom_ext; ext b
                have hnat : ((Over.post F).map (EW.inverse.map k.unop)).op ≫
                    (EW.counitIso.app V.unop).inv.op =
                    (EW.counitIso.app U.unop).inv.op ≫ k := by
                  rw [← Quiver.Hom.op_unop k, ← op_comp, ← op_comp]
                  exact congrArg Quiver.Hom.op (EW.counitIso.inv.naturality k.unop).symm
                change B.val.map (EW.counitIso.app V.unop).inv.op
                    (B.val.map ((Over.post F).map (EW.inverse.map k.unop)).op b) =
                  B.val.map k (B.val.map (EW.counitIso.app U.unop).inv.op b)
                erw [presheafOfModules_map_comp_apply, presheafOfModules_map_comp_apply, hnat]
                rfl } }
          hom_inv_id := by
            ext U b
            change B.val.map (EW.counitIso.app U.unop).inv.op
              (B.val.map (EW.counitIso.app U.unop).hom.op b) = b
            erw [presheafOfModules_map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
              presheafOfModules_map_id_apply]
          inv_hom_id := by
            ext U b
            change B.val.map (EW.counitIso.app U.unop).hom.op
              (B.val.map (EW.counitIso.app U.unop).inv.op b) = b
            erw [presheafOfModules_map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id,
              presheafOfModules_map_id_apply] })
        (fun {B₁ B₂} k => by
          ext U b
          exact (ConcreteCategory.congr_hom
            (k.val.naturality (EW.counitIso.app U.unop).hom.op) b).symm)
      counitIso := NatIso.ofComponents (fun B =>
        { hom := { val :=
            { app := fun U =>
                (ModuleCat.ofHom (R := (R_C.over W).obj.obj U)
                  (X := (PushW.obj (PullW.obj B)).val.obj U) (Y := B.val.obj U)
                  { toFun := fun b => B.val.map (EW.unitIso.app U.unop).hom.op b
                    map_add' := fun _ _ => map_add _ _ _
                    map_smul' := fun r b => by
                      dsimp only [RingHom.id_apply]
                      let rY : R_C.obj.obj (op U.unop.left) := r
                      let U' : Cᵒᵖ := op (EW.inverse.obj ((Over.post F).obj U.unop)).left
                      let r₀ : ((F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D).obj.obj U' :=
                        (R_D.over (F.obj W)).obj.map
                          (EW.counitIso.app ((Over.post F).obj U.unop)).hom.op
                          (ringIso.hom.hom.app (op U.unop.left) rY)
                      let r' : (R_C.over W).obj.obj (op (EW.inverse.obj ((Over.post F).obj U.unop))) :=
                        ringIso.inv.hom.app U' r₀
                      let b' : B.val.obj (op (EW.inverse.obj ((Over.post F).obj U.unop))) := b
                      have h := (B.val.map (EW.unitIso.app U.unop).hom.op).hom.map_smul r' b'
                      change B.val.map (EW.unitIso.app U.unop).hom.op (r' • b') =
                        r • B.val.map (EW.unitIso.app U.unop).hom.op b'
                      rw [h]
                      have hnat := ConcreteCategory.congr_hom
                        (ringIso.inv.hom.naturality ((EW.unitIso.app U.unop).hom.left).op) r₀
                      have htri : (R_D.over (F.obj W)).obj.map
                          ((Over.post F).map (EW.unitIso.app U.unop).hom).op
                          ((R_D.over (F.obj W)).obj.map
                            (EW.counitIso.app ((Over.post F).obj U.unop)).hom.op
                            (ringIso.hom.hom.app (op U.unop.left) rY)) =
                          ringIso.hom.hom.app (op U.unop.left) rY := by
                        erw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
                          ← op_comp, EW.functor_unitIso_comp U.unop, op_id,
                          CategoryTheory.Functor.map_id]; rfl
                      have hsc : (R_C.over W).obj.map (EW.unitIso.app U.unop).hom.op r' = r := by
                        change (R_C.over W).obj.map (EW.unitIso.app U.unop).hom.op
                          (ringIso.inv.hom.app U' r₀) = rY
                        erw [← hnat]
                        change ringIso.inv.hom.app (op U.unop.left)
                          ((R_D.over (F.obj W)).obj.map
                            ((Over.post F).map (EW.unitIso.app U.unop).hom).op
                            ((R_D.over (F.obj W)).obj.map
                              (EW.counitIso.app ((Over.post F).obj U.unop)).hom.op
                              (ringIso.hom.hom.app (op U.unop.left) rY))) = rY
                        rw [htri]
                        exact ConcreteCategory.congr_hom
                          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.hom_inv_id) _) rY
                      let b'' : B.val.obj U := B.val.map (EW.unitIso.app U.unop).hom.op b'
                      change ((R_C.over W).obj.map (EW.unitIso.app U.unop).hom.op r') • b'' = r • b''
                      rw [hsc] })
              naturality := fun {U V} k => by
                apply ModuleCat.hom_ext; ext b
                have hnat : (EW.inverse.map ((Over.post F).map k.unop)).op ≫
                    (EW.unitIso.app V.unop).hom.op =
                    (EW.unitIso.app U.unop).hom.op ≫ k := by
                  rw [← Quiver.Hom.op_unop k, ← op_comp, ← op_comp]
                  exact congrArg Quiver.Hom.op (EW.unitIso.hom.naturality k.unop).symm
                change B.val.map (EW.unitIso.app V.unop).hom.op
                    (B.val.map (EW.inverse.map ((Over.post F).map k.unop)).op b) =
                  B.val.map k (B.val.map (EW.unitIso.app U.unop).hom.op b)
                erw [presheafOfModules_map_comp_apply, presheafOfModules_map_comp_apply, hnat]
                rfl } }
          inv := { val :=
            { app := fun U =>
                (ModuleCat.ofHom (R := (R_C.over W).obj.obj U)
                  (X := B.val.obj U) (Y := (PushW.obj (PullW.obj B)).val.obj U)
                  { toFun := fun b => B.val.map (EW.unitIso.app U.unop).inv.op b
                    map_add' := fun _ _ => map_add _ _ _
                    map_smul' := fun r b => by
                      dsimp only [RingHom.id_apply]
                      let rY : R_C.obj.obj (op U.unop.left) := r
                      let U' : Cᵒᵖ := op (EW.inverse.obj ((Over.post F).obj U.unop)).left
                      let r₀ : ((F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D).obj.obj U' :=
                        (R_D.over (F.obj W)).obj.map
                          (EW.counitIso.app ((Over.post F).obj U.unop)).hom.op
                          (ringIso.hom.hom.app (op U.unop.left) rY)
                      have h := (B.val.map (EW.unitIso.app U.unop).inv.op).hom.map_smul r b
                      have htri : ((Over.post F).map (EW.unitIso.app U.unop).inv) =
                          (EW.counitIso.app ((Over.post F).obj U.unop)).hom := by
                        rw [← cancel_epi ((Over.post F).map (EW.unitIso.app U.unop).hom),
                          ← (Over.post F).map_comp, Iso.hom_inv_id, (Over.post F).map_id]
                        exact (EW.functor_unitIso_comp U.unop).symm
                      have hnat := ConcreteCategory.congr_hom
                        (ringIso.hom.hom.naturality ((EW.unitIso.app U.unop).inv.left).op) rY
                      have hsc : (R_C.over W).obj.map (EW.unitIso.app U.unop).inv.op r =
                          ringIso.inv.hom.app U' r₀ := by
                        change (R_C.over W).obj.map (EW.unitIso.app U.unop).inv.op rY =
                          ringIso.inv.hom.app U' ((R_D.over (F.obj W)).obj.map
                            (EW.counitIso.app ((Over.post F).obj U.unop)).hom.op
                            (ringIso.hom.hom.app (op U.unop.left) rY))
                        rw [← htri]
                        change (R_C.over W).obj.map (EW.unitIso.app U.unop).inv.op rY =
                          ringIso.inv.hom.app U' (R_D.obj.map (F.map (EW.unitIso.app U.unop).inv.left).op
                            (ringIso.hom.hom.app (op U.unop.left) rY))
                        erw [← hnat]
                        exact (ConcreteCategory.congr_hom
                          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.hom_inv_id) U') _).symm
                      change B.val.map (EW.unitIso.app U.unop).inv.op (r • b) =
                        (ringIso.inv.hom.app U' r₀) •
                        B.val.map (EW.unitIso.app U.unop).inv.op b
                      rw [← hsc]
                      exact h })
              naturality := fun {U V} k => by
                apply ModuleCat.hom_ext; ext b
                have hnat : (EW.unitIso.app U.unop).inv.op ≫
                    (EW.inverse.map ((Over.post F).map k.unop)).op =
                    k ≫ (EW.unitIso.app V.unop).inv.op := by
                  rw [← Quiver.Hom.op_unop k, ← op_comp, ← op_comp]
                  exact congrArg Quiver.Hom.op (EW.unitIso.inv.naturality k.unop)
                change B.val.map (EW.unitIso.app V.unop).inv.op (B.val.map k b) =
                  B.val.map (EW.inverse.map ((Over.post F).map k.unop)).op
                    (B.val.map (EW.unitIso.app U.unop).inv.op b)
                erw [presheafOfModules_map_comp_apply, presheafOfModules_map_comp_apply, hnat]
                rfl } }
          hom_inv_id := by
            ext U b
            change B.val.map (EW.unitIso.app U.unop).inv.op
              (B.val.map (EW.unitIso.app U.unop).hom.op b) = b
            erw [presheafOfModules_map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
              presheafOfModules_map_id_apply]
          inv_hom_id := by
            ext U b
            change B.val.map (EW.unitIso.app U.unop).hom.op
              (B.val.map (EW.unitIso.app U.unop).inv.op b) = b
            erw [presheafOfModules_map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id,
              presheafOfModules_map_id_apply] })
        (fun {B₁ B₂} k => by
          ext U b
          exact (ConcreteCategory.congr_hom
            (k.val.naturality (EW.unitIso.app U.unop).hom.op) b).symm)
      functor_unitIso_comp := fun B => by
        ext U b
        change B.val.map ((Over.post F).map (EW.unitIso.app U.unop).hom).op
          (B.val.map (EW.counitIso.app ((Over.post F).obj U.unop)).hom.op b) = b
        erw [presheafOfModules_map_comp_apply, ← op_comp, EW.functor_unitIso_comp U.unop, op_id,
          presheafOfModules_map_id_apply] }
  exact eqv.isEquivalence_functor

private noncomputable def pushforwardUnitIso
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {F : C ⥤ D} [F.IsContinuous J K]
    {R_C : Sheaf J RingCat.{u + 1}} {R_D : Sheaf K RingCat.{u + 1}}
    (ringIso : R_C ≅ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D) :
    SheafOfModules.unit R_C ≅
      (SheafOfModules.pushforward.{u + 1} (F := F) (J := J) (K := K) ringIso.hom).obj
        (SheafOfModules.unit R_D) :=
  { hom := SheafOfModules.unitToPushforwardObjUnit ringIso.hom
    inv := { val :=
      { app := fun U =>
          (ModuleCat.ofHom (R := R_C.obj.obj U)
            (X := ((SheafOfModules.pushforward.{u + 1} (F := F) (J := J) (K := K) ringIso.hom).obj
              (SheafOfModules.unit R_D)).val.obj U)
            (Y := (SheafOfModules.unit R_C).val.obj U)
            { toFun := ringIso.inv.hom.app U
              map_add' := fun a b => map_add _ a b
              map_smul' := fun a b => by
                let a' : R_C.obj.obj U := a
                let b' : ((F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D).obj.obj U := b
                have hm : ringIso.inv.hom.app U (ringIso.hom.hom.app U a' * b') =
                    ringIso.inv.hom.app U (ringIso.hom.hom.app U a') * ringIso.inv.hom.app U b' :=
                  map_mul (ringIso.inv.hom.app U).hom _ b'
                have hc : ringIso.inv.hom.app U (ringIso.hom.hom.app U a') = a' :=
                  ConcreteCategory.congr_hom
                    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.hom_inv_id) U) a'
                rw [hc] at hm
                exact hm })
        naturality := fun {U V} k => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext; intro a
          exact ConcreteCategory.congr_hom (ringIso.inv.hom.naturality k) a } }
    hom_inv_id := by
      ext U
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.hom_inv_id) U) 1
    inv_hom_id := by
      ext U a
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.inv_hom_id) U) a }

private noncomputable def pushforwardOverIso
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {F : C ⥤ D} [F.IsContinuous J K]
    {R_C : Sheaf J RingCat.{u + 1}} {R_D : Sheaf K RingCat.{u + 1}}
    (ringIso : R_C ≅ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D)
    (M : SheafOfModules.{u + 1} R_D) (W : C)
    [(Over.post F : Over W ⥤ Over (F.obj W)).IsContinuous (J.over W) (K.over (F.obj W))] :
    let ringIsoW : R_C.over W ≅
        ((Over.post F).sheafPushforwardContinuous RingCat.{u + 1}
          (J.over W) (K.over (F.obj W))).obj (R_D.over (F.obj W)) :=
      ObjectProperty.isoMk _ (Functor.isoWhiskerLeft (Over.forget W).op
        ((sheafToPresheaf _ _).mapIso ringIso))
    (SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J.over W)
      (K := K.over (F.obj W)) ringIsoW.hom).obj (M.over (F.obj W)) ≅
      ((SheafOfModules.pushforward.{u + 1} (F := F) (J := J) (K := K) ringIso.hom).obj M).over W :=
  let ringIsoW : R_C.over W ≅
      ((Over.post F).sheafPushforwardContinuous RingCat.{u + 1}
        (J.over W) (K.over (F.obj W))).obj (R_D.over (F.obj W)) :=
    ObjectProperty.isoMk _ (Functor.isoWhiskerLeft (Over.forget W).op
      ((sheafToPresheaf _ _).mapIso ringIso))
  { hom := { val :=
      { app := fun U =>
          (ModuleCat.ofHom (R := (R_C.over W).obj.obj U)
            (X := ((SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J.over W)
              (K := K.over (F.obj W)) ringIsoW.hom).obj (M.over (F.obj W))).val.obj U)
            (Y := (((SheafOfModules.pushforward.{u + 1} (F := F) (J := J) (K := K) ringIso.hom).obj
              M).over W).val.obj U)
            { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
        naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
    inv := { val :=
      { app := fun U =>
          (ModuleCat.ofHom (R := (R_C.over W).obj.obj U)
            (X := (((SheafOfModules.pushforward.{u + 1} (F := F) (J := J) (K := K) ringIso.hom).obj
              M).over W).val.obj U)
            (Y := ((SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J.over W)
              (K := K.over (F.obj W)) ringIsoW.hom).obj (M.over (F.obj W))).val.obj U)
            { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
        naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
    hom_inv_id := by ext U x; rfl
    inv_hom_id := by ext U x; rfl }

set_option backward.isDefEq.respectTransparency false in
theorem pushforward_preserves_rank
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D] [HasPullbacks C]
    [HasPullbacks D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [∀ W : C, HasSheafify (J.over W) AddCommGrpCat.{u + 1}]
    [∀ W : C, (J.over W).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [∀ W : D, HasSheafify (K.over W) AddCommGrpCat.{u + 1}]
    [∀ W : D, (K.over W).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [∀ (W : C) (V : Over W), HasSheafify ((J.over W).over V) AddCommGrpCat.{u + 1}]
    [∀ (W : C) (V : Over W), ((J.over W).over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [∀ (W : D) (V : Over W), HasSheafify ((K.over W).over V) AddCommGrpCat.{u + 1}]
    [∀ (W : D) (V : Over W), ((K.over W).over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (F : C ⥤ D)
    [F.IsContinuous J K]
    (hEqOver : ∀ W, (Over.post F : Over W ⥤ Over (F.obj W)).IsEquivalence)
    (hTopIff : ∀ W S, S ∈ J W ↔ S.functorPushforward F ∈ K (F.obj W))
    {R_C : Sheaf J RingCat.{u + 1}} {R_D : Sheaf K RingCat.{u + 1}}
    (ringIso : R_C ≅ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_D)
    (M : SheafOfModules.{u + 1} R_D)
    (r : ℕ) (qM : M.LocalGeneratorsData.{u + 1}) (hqM_lf : qM.IsLocallyFreeData)
    (hqM_rk : ∀ i, Nonempty ((qM.generators i).I ≃ Fin r)) :
    ∃ qN : ((SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).obj M).LocalGeneratorsData.{u + 1},
      qN.IsLocallyFreeData ∧ ∀ t, Nonempty ((qN.generators t).I ≃ Fin r) := by
  have typeFunctor_map_comp_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E] (G : E ⥤ Type (u + 1))
      {X₀ Y₀ Z₀ : E} (f : X₀ ⟶ Y₀) (g : Y₀ ⟶ Z₀) (x : G.obj X₀),
      G.map g (G.map f x) = G.map (f ≫ g) x := by
    intro E _ G X₀ Y₀ Z₀ f g x; rw [G.map_comp]; rfl
  have typeFunctor_map_id_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E] (G : E ⥤ Type (u + 1))
      {X₀ : E} (x : G.obj X₀), G.map (𝟙 X₀) x = x := by
    intro E _ G X₀ x; rw [G.map_id]; rfl
  let J_X := K
  let J_Y := J
  let R_X := R_D
  let R_Y := R_C
  have slicePost_isContinuous : ∀ (W : C),
      (Over.post F : Over W ⥤ Over (F.obj W)).IsContinuous (J_Y.over W) (J_X.over (F.obj W)) := by
    intro W
    have := hEqOver W
    let EW := (Over.post F : Over W ⥤ Over (F.obj W)).asEquivalence
    refine ⟨fun G => ?_⟩
    intro Z S hS x hx
    have hS' : S.functorPushforward (Over.post F) ∈ (J_X.over (F.obj W)) ((Over.post F).obj Z) := by
      change (S.functorPushforward (Over.post F)).functorPushforward (Over.forget (F.obj W)) ∈
        J_X (F.obj Z.left)
      rw [← Sieve.functorPushforward_comp]
      change S.functorPushforward (Over.forget W ⋙ F) ∈ J_X (F.obj Z.left)
      rw [Sieve.functorPushforward_comp]
      exact (hTopIff Z.left _).1 hS
    let S_eq := S.functorPushforward (Over.post F)
    let x' : Presieve.FamilyOfElements G.obj (S_eq : Presieve ((Over.post F).obj Z)) :=
      fun Z' f hf => G.obj.map (hf.choose_spec.choose_spec.choose).op
        (x hf.choose_spec.choose hf.choose_spec.choose_spec.choose_spec.1)
    have hx' : x'.Compatible := by
      intro Z₁ Z₂ Z₃ g₁ g₂ f₁ f₂ hf₁ hf₂ heq
      let s₁ := hf₁.choose_spec.choose
      let k₁ := hf₁.choose_spec.choose_spec.choose
      have hs₁ : S s₁ := hf₁.choose_spec.choose_spec.choose_spec.1
      have hfac₁ : f₁ = k₁ ≫ (Over.post F).map s₁ := hf₁.choose_spec.choose_spec.choose_spec.2
      let s₂ := hf₂.choose_spec.choose
      let k₂ := hf₂.choose_spec.choose_spec.choose
      have hs₂ : S s₂ := hf₂.choose_spec.choose_spec.choose_spec.1
      have hfac₂ : f₂ = k₂ ≫ (Over.post F).map s₂ := hf₂.choose_spec.choose_spec.choose_spec.2
      let l₁ := (Over.post F).preimage ((EW.counitIso.app Z₃).hom ≫ g₁ ≫ k₁)
      let l₂ := (Over.post F).preimage ((EW.counitIso.app Z₃).hom ≫ g₂ ≫ k₂)
      have h1 : (Over.post F).map l₁ = (EW.counitIso.app Z₃).hom ≫ g₁ ≫ k₁ :=
        (Over.post F).map_preimage _
      have h2 : (Over.post F).map l₂ = (EW.counitIso.app Z₃).hom ≫ g₂ ≫ k₂ :=
        (Over.post F).map_preimage _
      have heq_l : l₁ ≫ s₁ = l₂ ≫ s₂ := by
        apply (Over.post F).map_injective
        rw [(Over.post F).map_comp, (Over.post F).map_comp, h1, h2, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, ← hfac₁, ← hfac₂, heq]
      have hcomp := hx l₁ l₂ hs₁ hs₂ heq_l
      change G.obj.map ((Over.post F).map l₁).op _ = G.obj.map ((Over.post F).map l₂).op _ at hcomp
      rw [h1, h2] at hcomp
      have hm := congrArg (G.obj.map (EW.counitIso.app Z₃).inv.op) hcomp
      erw [typeFunctor_map_comp_apply, typeFunctor_map_comp_apply, ← op_comp, ← op_comp,
        ← Category.assoc (EW.counitIso.app Z₃).inv (EW.counitIso.app Z₃).hom,
        ← Category.assoc (EW.counitIso.app Z₃).inv (EW.counitIso.app Z₃).hom,
        Iso.inv_hom_id, Category.id_comp, Category.id_comp,
        op_comp, op_comp, ← typeFunctor_map_comp_apply, ← typeFunctor_map_comp_apply] at hm
      exact hm
    obtain ⟨t, ht, huniq⟩ := (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 G.2 S_eq hS' x' hx'
    refine ⟨t, fun Z₁ a ha => ?_, fun t' ht' => huniq t' (fun Z' f hf => ?_)⟩
    · have hmem : S_eq ((Over.post F).map a) := ⟨Z₁, a, 𝟙 _, ha, (Category.id_comp _).symm⟩
      have h1 := ht _ hmem
      have hval : x' ((Over.post F).map a) hmem = x a ha := by
        let s₀ := hmem.choose_spec.choose
        let k₀ := hmem.choose_spec.choose_spec.choose
        have hs₀ : S s₀ := hmem.choose_spec.choose_spec.choose_spec.1
        have hfac : (Over.post F).map a = k₀ ≫ (Over.post F).map s₀ :=
          hmem.choose_spec.choose_spec.choose_spec.2
        let l := (Over.post F).preimage k₀
        have hl : (Over.post F).map l = k₀ := (Over.post F).map_preimage _
        have hlw : l ≫ s₀ = a := by
          apply (Over.post F).map_injective
          rw [(Over.post F).map_comp, hl, ← hfac]
        have hcomp := hx l (𝟙 Z₁) hs₀ ha (hlw.trans (Category.id_comp a).symm)
        change G.obj.map ((Over.post F).map l).op _ = G.obj.map ((Over.post F).map (𝟙 Z₁)).op (x a ha) at hcomp
        rw [hl, (Over.post F).map_id, op_id, typeFunctor_map_id_apply] at hcomp
        exact hcomp
      rwa [hval] at h1
    · let s₀ := hf.choose_spec.choose
      let k₀ := hf.choose_spec.choose_spec.choose
      have hs₀ : S s₀ := hf.choose_spec.choose_spec.choose_spec.1
      have hfac : f = k₀ ≫ (Over.post F).map s₀ := hf.choose_spec.choose_spec.choose_spec.2
      change G.obj.map f.op t' = G.obj.map k₀.op (x s₀ hs₀)
      have hG := congrArg (fun m => G.obj.map m.op t') hfac
      refine hG.trans ?_
      rw [op_comp]
      erw [← typeFunctor_map_comp_apply]
      exact congrArg (G.obj.map k₀.op) (ht' s₀ hs₀)
  let N := (SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom).obj M
  let Idx := (i : qM.I) × (W : C) ×
    (F.obj W ⟶ qM.X i)
  let coverX : Idx → C := fun t => t.2.1
  have hCovers : J_Y.CoversTop coverX := by
    intro W₀
    have hcovX : Sieve.ofObjects qM.X (F.obj W₀) ∈ J_X (F.obj W₀) := qM.coversTop (F.obj W₀)
    have hpull : (Sieve.ofObjects qM.X (F.obj W₀)).functorPullback F ∈ J_Y W₀ := by
      refine (hTopIff W₀ _).2 ?_
      refine J_X.superset_covering ?_ hcovX
      rintro Z' f ⟨i, ⟨s⟩⟩
      have := hEqOver W₀
      let E := (Over.post F : Over W₀ ⥤ Over (F.obj W₀)).asEquivalence
      let Z := E.inverse.obj (Over.mk f)
      let eOver : (Over.post F).obj Z ≅ Over.mk f := E.counitIso.app (Over.mk f)
      refine ⟨Z.left, Z.hom, eOver.inv.left, ⟨i, ⟨eOver.hom.left ≫ s⟩⟩, ?_⟩
      change f = eOver.inv.left ≫ ((Over.post F).obj Z).hom
      rw [← eOver.hom.w]
      have hhi : eOver.inv.left ≫ eOver.hom.left = 𝟙 Z' :=
        congrArg CommaMorphism.left eOver.inv_hom_id
      rw [← Category.assoc, hhi]
      exact (Category.id_comp f).symm
    refine J_Y.superset_covering ?_ hpull
    rintro W a ⟨i, ⟨s⟩⟩
    exact ⟨⟨i, W, s⟩, ⟨𝟙 W⟩⟩
  let ringIsoW (W : C) :
      letI := slicePost_isContinuous W
      R_Y.over W ≅
        ((Over.post F).sheafPushforwardContinuous RingCat.{u + 1}
          (J_Y.over W) (J_X.over (F.obj W))).obj (R_X.over (F.obj W)) :=
    letI := slicePost_isContinuous W
    ObjectProperty.isoMk _ (Functor.isoWhiskerLeft (Over.forget W).op
      ((sheafToPresheaf _ _).mapIso ringIso))
  have hPushPres (W : C) :
      letI := slicePost_isContinuous W
      PreservesColimitsOfSize.{u + 1, u + 1}
        (SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J_Y.over W)
          (K := J_X.over (F.obj W)) (ringIsoW W).hom) := by
    have := slicePost_isContinuous W
    have := slicePost_pushforward_isEquivalence F hTopIff ringIso W (hEqOver W)
    exact (SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J_Y.over W)
      (K := J_X.over (F.obj W)) (ringIsoW W).hom).asEquivalence.toAdjunction.leftAdjoint_preservesColimits
  let qN : N.LocalGeneratorsData.{u + 1} :=
    { I := Idx
      X := coverX
      coversTop := hCovers
      generators := fun t =>
        letI := slicePost_isContinuous t.2.1
        letI := hPushPres t.2.1
        ((qM.generators t.1).restrict t.2.2).mapIso
          (SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J_Y.over t.2.1)
            (K := J_X.over (F.obj t.2.1)) (ringIsoW t.2.1).hom)
          (pushforwardUnitIso (ringIsoW t.2.1)) (pushforwardOverIso ringIso M t.2.1) }
  have hqN_lf : qN.IsLocallyFreeData := by
    constructor
    intro t
    have := slicePost_isContinuous t.2.1
    have := hPushPres t.2.1
    have := hqM_lf.isIso t.1
    have := SheafOfModules.GeneratingSections.isIso_restrict_π (qM.generators t.1) t.2.2
    exact SheafOfModules.GeneratingSections.isIso_mapIso_π
      ((qM.generators t.1).restrict t.2.2)
      (SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J_Y.over t.2.1)
        (K := J_X.over (F.obj t.2.1)) (ringIsoW t.2.1).hom)
      (pushforwardUnitIso (ringIsoW t.2.1)) (pushforwardOverIso ringIso M t.2.1)
  have hqN_rk : ∀ t : qN.I, Nonempty ((qN.generators t).I ≃ Fin r) := fun t => by
    have := slicePost_isContinuous t.2.1
    have := hPushPres t.2.1
    have hI : (qN.generators t).I = ((qM.generators t.1).restrict t.2.2).I :=
      SheafOfModules.GeneratingSections.mapIso_I
        ((qM.generators t.1).restrict t.2.2)
        (SheafOfModules.pushforward.{u + 1} (F := Over.post F) (J := J_Y.over t.2.1)
          (K := J_X.over (F.obj t.2.1)) (ringIsoW t.2.1).hom)
        (pushforwardUnitIso (ringIsoW t.2.1)) (pushforwardOverIso ringIso M t.2.1)
    have hI2 : ((qM.generators t.1).restrict t.2.2).I = (qM.generators t.1).I :=
      SheafOfModules.GeneratingSections.restrict_I (qM.generators t.1) t.2.2
    rw [hI, hI2]
    exact hqM_rk t.1
  exact ⟨qN, hqN_lf, hqN_rk⟩

/-- Pulling back a module with constant-rank étale local frames along a representable étale
morphism between Deligne–Mumford stacks preserves constant rank and yields a finite locally
free sheaf of modules. -/
@[blueprint "smooth_virtual_class_bf_open_restriction_etale_module_pullback_rank"]
theorem etale_modulePullback_preserves_rank_and_finiteLocallyFree
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (r : ℕ)
    (hRank : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj M) r) :
    let P := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY)
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj (P.obj M)) r ∧
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
      (P.obj M) := by
  intro P
  have localGenerators_of_iso : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {R : Sheaf J RingCat.{u + 1}}
      [∀ Z, HasWeakSheafify (J.over Z) AddCommGrpCat.{u + 1}]
      [∀ Z, (J.over Z).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
      {A B : SheafOfModules.{u + 1} R} (e : A ≅ B)
      (q : A.LocalGeneratorsData.{u + 1}) (hq_lf : q.IsLocallyFreeData)
      (hq_rk : ∀ i, Nonempty ((q.generators i).I ≃ Fin r)),
      ∃ q' : B.LocalGeneratorsData.{u + 1},
        q'.IsLocallyFreeData ∧ ∀ i, Nonempty ((q'.generators i).I ≃ Fin r) := by
    intro C _ J R _ _ A B e q hq_lf hq_rk
    have hIso (i : q.I) : IsIso (e.hom.over (q.X i)) :=
      ⟨e.inv.over (q.X i),
        by ext U x; exact ConcreteCategory.congr_hom (congrArg (fun k => k.val.app _) e.hom_inv_id) x,
        by ext U x; exact ConcreteCategory.congr_hom (congrArg (fun k => k.val.app _) e.inv_hom_id) x⟩
    let q' : B.LocalGeneratorsData.{u + 1} :=
      { I := q.I
        X := q.X
        coversTop := q.coversTop
        generators := fun i =>
          letI := hIso i
          (q.generators i).ofEpi (e.hom.over (q.X i)) }
    have hq'_lf : q'.IsLocallyFreeData := by
      constructor
      intro i
      have := hIso i
      exact (q.generators i).isIso_ofEpi_π (e.hom.over (q.X i)) (hq_lf.isIso i)
    exact ⟨q', hq'_lf, fun i => hq_rk i⟩
  obtain ⟨F, hCont, hEqOver, hTopIff, ringIso, ⟨eP⟩⟩ := etalePostcomp_pullback_data hX hY g hg
  have : F.IsContinuous (etaleTopology Y.toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) := hCont
  obtain ⟨q0, hq0_lf, hq0_rk⟩ := hRank.exists_frames
  obtain ⟨q1, hq1_lf, hq1_rk⟩ :=
    transport_rank_scalars (structureSheafComparison X) _ r q0 hq0_lf hq0_rk
  let eR := structureSheafComparison X
  let eX_back : (SheafOfModules.restrictScalars.{u + 1} eR.hom).obj
      ((SheafOfModules.restrictScalars.{u + 1} eR.inv).obj M) ≅ M :=
    { hom := { val :=
        { app := fun U =>
            (ModuleCat.ofHom (R := (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj U)
              (X := ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj
                ((SheafOfModules.restrictScalars.{u + 1} eR.inv).obj M)).val.obj U)
              (Y := M.val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl,
                map_smul' := fun s m => by
                  dsimp only [id_eq, RingHom.id_apply]
                  let m' : M.val.obj U := m
                  have hc : eR.inv.hom.app U (eR.hom.hom.app U s) = s :=
                    ConcreteCategory.congr_hom
                      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eR.hom_inv_id) U) s
                  change (eR.inv.hom.app U (eR.hom.hom.app U s)) • m' = s • m'
                  exact congrArg (· • m') hc })
          naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
      inv := { val :=
        { app := fun U =>
            (ModuleCat.ofHom (R := (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj U)
              (X := M.val.obj U)
              (Y := ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj
                ((SheafOfModules.restrictScalars.{u + 1} eR.inv).obj M)).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl,
                map_smul' := fun s m => by
                  dsimp only [id_eq, RingHom.id_apply]
                  have hc : eR.inv.hom.app U (eR.hom.hom.app U s) = s :=
                    ConcreteCategory.congr_hom
                      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eR.hom_inv_id) U) s
                  change s • m = (eR.inv.hom.app U (eR.hom.hom.app U s)) • m
                  exact congrArg (· • m) hc.symm })
          naturality := fun _ => by apply ModuleCat.hom_ext; ext x; rfl } }
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl }
  obtain ⟨qM, hqM_lf, hqM_rk⟩ := localGenerators_of_iso eX_back q1 hq1_lf hq1_rk
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y.toSchPseudofunctor
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : ∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      HasSheafify ((etaleTopology Y.toSchPseudofunctor).over W) AddCommGrpCat.{u + 1} :=
    fun W => by infer_instance
  haveI : ∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      ((etaleTopology Y.toSchPseudofunctor).over W).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun W => by infer_instance
  haveI : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      HasSheafify ((etaleTopology X.toSchPseudofunctor).over W) AddCommGrpCat.{u + 1} :=
    fun W => by infer_instance
  haveI : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      ((etaleTopology X.toSchPseudofunctor).over W).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun W => by infer_instance
  haveI : ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (V : Over W),
      HasSheafify (((etaleTopology Y.toSchPseudofunctor).over W).over V) AddCommGrpCat.{u + 1} :=
    fun W V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (V : Over W),
      (((etaleTopology Y.toSchPseudofunctor).over W).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun W V => by infer_instance
  haveI : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (V : Over W),
      HasSheafify (((etaleTopology X.toSchPseudofunctor).over W).over V) AddCommGrpCat.{u + 1} :=
    fun W V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (V : Over W),
      (((etaleTopology X.toSchPseudofunctor).over W).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun W V => by infer_instance
  obtain ⟨qN, hqN_lf, hqN_rk⟩ :=
    pushforward_preserves_rank F hEqOver hTopIff ringIso M r qM hqM_lf hqM_rk
  obtain ⟨qP, hqP_lf, hqP_rk⟩ := localGenerators_of_iso (eP.app M).symm qN hqN_lf hqN_rk
  have hFin : qP.IsFiniteType := by
    constructor
    intro t
    constructor
    obtain ⟨eI⟩ := hqP_rk t
    exact Finite.of_equiv (Fin r) eI.symm
  have : qP.IsLocallyFreeData := hqP_lf
  obtain ⟨qT, hqT_lf, hqT_rk⟩ :=
    transport_rank_scalars (structureSheafComparison Y).symm (P.obj M) r qP hqP_lf hqP_rk
  exact ⟨EtaleModuleHasRank.intro qT hqT_lf hqT_rk,
    ⟨qP.isLocallyFree, qP.isFinitePresentation⟩⟩

end HodgeAtoms.Stack
