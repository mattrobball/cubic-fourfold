module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
import Mathlib.CategoryTheory.Adjunction.Mates

public noncomputable section

open TopologicalSpace CategoryTheory AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

private def liftedSheafificationIso (X : Scheme.{u}) (M : X.Modules) :
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X).obj M ≅
      (HodgeAtoms.SchemeEtaleZariski.nativeZariskiSheafLift X).obj M :=
  TauCeti.SheafOfModules.sheafificationIso
    (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
    ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiSheafLift X).obj M)

private theorem isIso_of_mate_adj_eq
    {C₁ C₂ : Type (u + 1)} {D₁ D₂ : Type (u + 2)}
    [Category.{u} C₁] [Category.{u} C₂] [Category.{u + 1} D₁] [Category.{u + 1} D₂]
    {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} (a₁ : L₁ ⊣ R₁)
    {L₂ : D₁ ⥤ D₂} {R₂ : D₂ ⥤ D₁} (a₂ : L₂ ⊣ R₂)
    (FP : C₁ ⥤ D₁) (FQ : C₂ ⥤ D₂) [FQ.Full] [FQ.Faithful]
    (β : R₁ ⋙ FP ≅ FQ ⋙ R₂)
    (X : C₁) (Y : C₂) (MP : D₁) (MQ : D₂)
    (aM : FP.obj X ≅ MP) (bM : FQ.obj Y ≅ MQ)
    (ψ : MP ⟶ R₂.obj MQ)
    (hψIso : IsIso ((a₂.homEquiv MP MQ).symm ψ))
    (hMateIso : IsIso (((CategoryTheory.mateEquiv a₁ a₂).symm β.hom).app X))
    (f : L₁.obj X ⟶ Y)
    (hAdj : FP.map (a₁.homEquiv X Y f) ≫ β.hom.app Y = aM.hom ≫ ψ ≫ R₂.map bM.inv) :
    IsIso f := by
  have : IsIso ((a₂.homEquiv MP MQ).symm ψ) := hψIso
  have : IsIso (((CategoryTheory.mateEquiv a₁ a₂).symm β.hom).app X) := hMateIso
  let e₂ := (a₂.homEquiv MP MQ).symm ψ
  have hLiftEq :
      ((CategoryTheory.mateEquiv a₁ a₂).symm β.hom).app X ≫ FQ.map f =
      L₂.map aM.hom ≫ e₂ ≫ bM.inv := by
    apply (a₂.homEquiv (FP.obj X) (FQ.obj Y)).injective
    have hLHS :
        a₂.homEquiv (FP.obj X) (FQ.obj Y)
          (((CategoryTheory.mateEquiv a₁ a₂).symm β.hom).app X ≫ FQ.map f) =
        FP.map (a₁.homEquiv X Y f) ≫ β.hom.app Y := by
      rw [a₂.homEquiv_naturality_right, a₂.homEquiv_unit]
      have hunit := (unit_mateEquiv_symm a₁ a₂ β.hom X).symm
      dsimp only [Functor.comp_obj, Functor.id_obj] at hunit
      rw [hunit, Category.assoc]
      have hnat := β.hom.naturality f
      dsimp only [Functor.comp_map] at hnat
      rw [← hnat, ← Category.assoc, ← Functor.map_comp, a₁.homEquiv_unit]
    have hRHS :
        a₂.homEquiv (FP.obj X) (FQ.obj Y) (L₂.map aM.hom ≫ e₂ ≫ bM.inv) =
        aM.hom ≫ ψ ≫ R₂.map bM.inv := by
      rw [a₂.homEquiv_naturality_left, a₂.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hLHS.trans (hAdj.trans hRHS.symm)
  have : IsIso (((CategoryTheory.mateEquiv a₁ a₂).symm β.hom).app X ≫ FQ.map f) := by
    rw [hLiftEq]
    infer_instance
  have : IsIso (FQ.map f) :=
    IsIso.of_isIso_comp_left (((CategoryTheory.mateEquiv a₁ a₂).symm β.hom).app X) _
  exact isIso_of_reflects_iso f FQ

private theorem lifted_tau_eval (X : Scheme.{u}) (M : X.Modules)
    (W : (AsSmall.{u + 1} X.Opens)ᵒᵖ)
    (t : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift X).obj M).obj W) :
    (liftedSheafificationIso X M).hom.val.app W
      ((((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj)).unit.app
          ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift X).obj M)).app W) t) = t := by
  have htri := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
    (R := ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
    (P := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift X).obj M)
    (M := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiSheafLift X).obj M)
    (CategoryStruct.id _)
  have hId := CategoryTheory.Functor.map_id
    (self := PresheafOfModules.sheafification
      (𝟙 (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj))
    (X := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift X).obj M)
  erw [hId, CategoryTheory.Category.id_comp] at htri
  exact congrArg (fun g => g t) (congrArg (fun f => f.app W) htri)

set_option cleanup.letToHave false in
private theorem lifted_dirMap_apply {P Q : Scheme.{u}} (r : Q ⟶ P)
    {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} Q).1)}
    (f : M ⟶ N)
    (W : (AsSmall.{u + 1} P.Opens)ᵒᵖ)
    (y : ((Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).obj M).val.obj W) :
    ((Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map f).val.app W y =
      f.val.app (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj (AsSmall.down.obj W.unop)))) y :=
  CategoryTheory.Sheaf.moduleDirectImage_map_app
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r) f W y

set_option cleanup.letToHave false in
private theorem lifted_adj_eq
    {P Q : Scheme.{u}} (r : Q ⟶ P)
    (M_P : SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (M_Q : SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} Q).1))
    (Ω : P.Modules) (D : Q.Modules)
    (aS : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiSheafLift P).obj Ω ≅ M_P)
    (bS : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiSheafLift Q).obj D ≅ M_Q)
    (ψ_Z : M_P ⟶ (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).obj M_Q)
    (e : (Scheme.Modules.pullback r).obj Ω ⟶ D)
    (he : ∀ (U : P.Opens) (x : Ω.val.obj (op U)),
      ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        bS.inv.val.app (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U)))
          (ψ_Z.val.app (op (AsSmall.equiv.functor.obj U))
            (aS.hom.val.app (op (AsSmall.equiv.functor.obj U)) (ULift.up x)))) :
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift P).map
        ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv Ω D e) ≫
      (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_pushforward r).choose.hom.app D =
    (liftedSheafificationIso P Ω ≪≫ aS).hom ≫ ψ_Z ≫
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map
        (liftedSheafificationIso Q D ≪≫ bS).inv := by
  let adj_r := Scheme.Modules.pullbackPushforwardAdjunction r
  let RP := ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} P).1
  let RQ := ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} Q).1
  let τP := liftedSheafificationIso P Ω
  let τQ := liftedSheafificationIso Q D
  let aM := τP ≪≫ aS
  let bM := τQ ≪≫ bS
  let β := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_pushforward r).choose
  let ηP := (PresheafOfModules.sheafificationAdjunction (𝟙 RP.obj)).unit
  let ηQ := (PresheafOfModules.sheafificationAdjunction (𝟙 RQ.obj)).unit
  apply (cancel_mono ((Sheaf.moduleDirectImage
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map τQ.hom)).mp
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 RP.obj)).homEquiv
    ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj Ω) _).injective
  erw [(PresheafOfModules.sheafificationAdjunction (𝟙 RP.obj)).homEquiv_unit,
    (PresheafOfModules.sheafificationAdjunction (𝟙 RP.obj)).homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U'
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  obtain ⟨x⟩ := s
  let U : P.Opens := AsSmall.down.obj U'.unop
  let V : Q.Opens := (Opens.map r.base).obj U
  let V' : (AsSmall.{u + 1} Q.Opens)ᵒᵖ := op (AsSmall.equiv.functor.obj V)
  have hL :
      (ηP.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj Ω) ≫
        (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift P).map (adj_r.homEquiv Ω D e) ≫
          β.hom.app D) ≫ (Sheaf.moduleDirectImage
            (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map τQ.hom).val).app
        U' (ULift.up x) =
      ULift.up ((adj_r.homEquiv Ω D e).app U x) := by
    change ((Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map τQ.hom).val.app U'
        ((β.hom.app D).val.app U'
          (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift P).map (adj_r.homEquiv Ω D e)).val.app U'
            ((ηP.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj Ω)).app U'
              (ULift.up x)))) = _
    rw [lifted_dirMap_apply r τQ.hom U']
    let s₀ : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj Ω).obj U' :=
      ULift.up x
    have hnatP :
        (ηP.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj
          ((Scheme.Modules.pushforward r).obj D))).app U'
          (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).map
            (adj_r.homEquiv Ω D e)).app U' s₀) =
        ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift P).map
          (adj_r.homEquiv Ω D e)).val.app U'
          ((ηP.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj Ω)).app U' s₀) :=
      congrArg (fun f => f.app U' s₀)
        (ηP.naturality ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).map
          (adj_r.homEquiv Ω D e)))
    rw [← hnatP]
    have hβ' : (β.hom.app D).val.app U'
        ((ηP.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj
          ((Scheme.Modules.pushforward r).obj D))).app U'
            (ULift.up ((adj_r.homEquiv Ω D e).app U x))) =
        (ηQ.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift Q).obj D)).app V'
          ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift_pushforward r).choose.hom.app
            D |>.app U' (ULift.up ((adj_r.homEquiv Ω D e).app U x))) :=
      eq_of_heq ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_pushforward r).choose_spec
        D U' (ULift.up ((adj_r.homEquiv Ω D e).app U x)))
    have hα' : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift_pushforward r).choose.hom.app
          D |>.app U' (ULift.up ((adj_r.homEquiv Ω D e).app U x))) =
        ULift.up ((adj_r.homEquiv Ω D e).app U x) :=
      eq_of_heq ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift_pushforward r).choose_spec
        D U' (ULift.up ((adj_r.homEquiv Ω D e).app U x)))
    have hlift : (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).map
        (adj_r.homEquiv Ω D e)).app U' (ULift.up x)) =
        ULift.up ((adj_r.homEquiv Ω D e).app U x) := rfl
    rw [hlift]
    refine (congrArg (fun z => τQ.hom.val.app V' z) hβ').trans ?_
    refine (congrArg (fun z => τQ.hom.val.app V'
      ((ηQ.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift Q).obj D)).app V' z)) hα').trans ?_
    exact lifted_tau_eval Q D V' (ULift.up ((adj_r.homEquiv Ω D e).app U x))
  have hR :
      (ηP.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj Ω) ≫
        ((aM.hom ≫ ψ_Z ≫ (Sheaf.moduleDirectImage
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map bM.inv) ≫
          (Sheaf.moduleDirectImage
            (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map τQ.hom).val).app
        U' (ULift.up x) =
      bS.inv.val.app V' (ψ_Z.val.app U' (aS.hom.val.app U' (ULift.up x))) := by
    have hbCancel : (Sheaf.moduleDirectImage
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map bM.inv ≫
        (Sheaf.moduleDirectImage
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map τQ.hom =
        (Sheaf.moduleDirectImage
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map bS.inv := by
      rw [← Functor.map_comp]
      congr 1
      simp only [bM, Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, Category.assoc, hbCancel]
    change ((Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).map bS.inv).val.app U'
        (ψ_Z.val.app U' (aS.hom.val.app U' (τP.hom.val.app U'
          ((ηP.app ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift P).obj Ω)).app U'
            (ULift.up x))))) = _
    rw [lifted_dirMap_apply r bS.inv U', lifted_tau_eval P Ω U' (ULift.up x)]
  exact hL.trans ((he U x).trans hR.symm)

set_option cleanup.letToHave false in
private theorem lifted_mate_isIso {P Q : Scheme.{u}} (r : Q ⟶ P) (Ω : P.Modules) :
    IsIso (((CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction r)
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r))).symm
          (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_pushforward r).choose.hom).app Ω) := by
  let adj_r := Scheme.Modules.pullbackPushforwardAdjunction r
  let adj_rZ := Sheaf.modulePullbackDirectImageAdjunction _ _
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)
  let β := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_pushforward r).choose
  have hMate : (CategoryTheory.mateEquiv adj_r adj_rZ).symm β.hom =
      nativeZariskiLift_pullback r :=
    (CategoryTheory.mateEquiv adj_r adj_rZ).symm_apply_eq.mpr
      (nativeZariskiLift_pullback_mateEquiv r).symm
  rw [hMate]
  exact NatIso.isIso_app_of_isIso (nativeZariskiLift_pullback r) Ω

set_option cleanup.letToHave false in
/-- If a morphism `e : r^* Ω ⟶ D` of native Zariski modules matches on sections a lifted
Zariski direct-image map `ψ_Z : M_P ⟶ rZ_* M_Q` (through identifications `aS`, `bS` with
the sheaf lifts of `Ω` and `D`) whose pullback adjoint along `rZ` is an isomorphism, then
`e` is an isomorphism. -/
@[blueprint "smooth_chart_absolute_derivation_m_iso.lifted_section_eq_is_iso"]
theorem isIsoOfLiftedSectionEq
    {P Q : Scheme.{u}} (r : Q ⟶ P)
    (M_P : SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (M_Q : SheafOfModules.{u + 1}
      (ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} Q).1))
    (Ω : P.Modules) (D : Q.Modules)
    (aS : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiSheafLift P).obj Ω ≅ M_P)
    (bS : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiSheafLift Q).obj D ≅ M_Q)
    (ψ_Z : M_P ⟶ (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).obj M_Q)
    (heZ : IsIso (((Sheaf.modulePullbackDirectImageAdjunction _ _
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).homEquiv
        M_P M_Q).symm ψ_Z))
    (e : (Scheme.Modules.pullback r).obj Ω ⟶ D)
    (he : ∀ (U : P.Opens) (x : Ω.val.obj (op U)),
      ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        bS.inv.val.app (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U)))
          (ψ_Z.val.app (op (AsSmall.equiv.functor.obj U))
            (aS.hom.val.app (op (AsSmall.equiv.functor.obj U)) (ULift.up x)))) :
    IsIso e := by
  have hFF := HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful Q
  have : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift Q).Full := hFF.1
  have : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift Q).Faithful := hFF.2
  exact isIso_of_mate_adj_eq
    (Scheme.Modules.pullbackPushforwardAdjunction r)
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r))
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift P)
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift Q)
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_pushforward r).choose
    Ω D M_P M_Q
    (liftedSheafificationIso P Ω ≪≫ aS)
    (liftedSheafificationIso Q D ≪≫ bS)
    ψ_Z heZ (lifted_mate_isIso r Ω) e
    (lifted_adj_eq r M_P M_Q Ω D aS bS ψ_Z e he)

end HodgeAtoms.Stack
