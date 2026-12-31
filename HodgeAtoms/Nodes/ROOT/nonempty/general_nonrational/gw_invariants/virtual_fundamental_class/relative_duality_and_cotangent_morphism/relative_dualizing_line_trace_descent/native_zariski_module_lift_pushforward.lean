module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The ordinary direct-image comparison for the native Zariski coefficient
lift, characterized by the lifted sections and the sheafification units. -/
@[blueprint "native_zariski_module_lift_pushforward"]
theorem nativeZariskiModuleLift_pushforward {X S : Scheme.{u}} (f : X ⟶ S) :
    let eX : X.Opens ≌ AsSmall.{u+1} X.Opens := AsSmall.equiv
    let eS : S.Opens ≌ AsSmall.{u+1} S.Opens := AsSmall.equiv
    let F := eS.inverse ⋙ Opens.map f.base ⋙ eX.functor
    let RX := ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1
    let RS := ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1
    let φ := zariskiLiftedRingedToposMorphism.{u,u+1} f
    let JX := nativeZariskiPresheafLift X
    let JS := nativeZariskiPresheafLift S
    let ηX := (PresheafOfModules.sheafificationAdjunction (𝟙 RX.obj)).unit
    let ηS := (PresheafOfModules.sheafificationAdjunction (𝟙 RS.obj)).unit
    let α := (nativeZariskiPresheafLift_pushforward f).choose
    ∃ β : Scheme.Modules.pushforward f ⋙ nativeZariskiModuleLift S ≅
        nativeZariskiModuleLift X ⋙ moduleDirectImage φ,
      ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
        (s : (JS.obj ((Scheme.Modules.pushforward f).obj M)).obj U),
        HEq ((β.hom.app M).val.app U
          ((ηS.app (JS.obj ((Scheme.Modules.pushforward f).obj M))).app U s))
          ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s)) := by
  intro eX eS F RX RS φ JX JS ηX ηS α
  have hα : ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
      (s : (JS.obj ((Scheme.Modules.pushforward f).obj M)).obj U),
      HEq ((α.hom.app M).app U s) s :=
    (nativeZariskiPresheafLift_pushforward f).choose_spec
  let τX : JX ⋙ PresheafOfModules.sheafification (𝟙 RX.obj) ≅
      nativeZariskiSheafLift X :=
    NatIso.ofComponents
      (fun M => TauCeti.SheafOfModules.sheafificationIso RX
        ((nativeZariskiSheafLift X).obj M))
      (by
        intro M N h
        exact TauCeti.SheafOfModules.sheafificationIso_hom_naturality
          ((nativeZariskiSheafLift X).map h))
  let τS : JS ⋙ PresheafOfModules.sheafification (𝟙 RS.obj) ≅
      nativeZariskiSheafLift S :=
    NatIso.ofComponents
      (fun N => TauCeti.SheafOfModules.sheafificationIso RS
        ((nativeZariskiSheafLift S).obj N))
      (by
        intro M N h
        exact TauCeti.SheafOfModules.sheafificationIso_hom_naturality
          ((nativeZariskiSheafLift S).map h))
  obtain ⟨γ, hγ⟩ := nativeZariskiSheafLift_pushforward f
  refine ⟨(Functor.isoWhiskerLeft (Scheme.Modules.pushforward f) τS) ≪≫ γ ≪≫
    (Functor.isoWhiskerRight τX (moduleDirectImage φ)).symm, ?_⟩
  intro M U s
  have h1 : (((Functor.isoWhiskerLeft (Scheme.Modules.pushforward f) τS).hom.app M).val.app U
      ((ηS.app (JS.obj ((Scheme.Modules.pushforward f).obj M))).app U s)) = s := by
    have htri := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := RS) (P := JS.obj ((Scheme.Modules.pushforward f).obj M))
      (M := (nativeZariskiSheafLift S).obj ((Scheme.Modules.pushforward f).obj M))
      (CategoryStruct.id _)
    have hId := CategoryTheory.Functor.map_id
      (self := PresheafOfModules.sheafification (𝟙 RS.obj))
      (X := JS.obj ((Scheme.Modules.pushforward f).obj M))
    erw [hId, CategoryTheory.Category.id_comp] at htri
    have happ := congrArg (fun f => f.app U) htri
    have hElem := congrArg (fun g => g s) happ
    exact hElem
  have h2 : ((γ.hom.app M).val.app U s) = ((α.hom.app M).app U s) := by
    exact eq_of_heq (hγ M U s)
  have h3 : (((Functor.isoWhiskerRight τX (moduleDirectImage φ)).symm.hom.app M).val.app U
      ((α.hom.app M).app U s)) =
    ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s)) := by
    have htriX := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := RX) (P := JX.obj M)
      (M := (nativeZariskiSheafLift X).obj M)
      (CategoryStruct.id _)
    have hIdX := CategoryTheory.Functor.map_id
      (self := PresheafOfModules.sheafification (𝟙 RX.obj))
      (X := JX.obj M)
    erw [hIdX, CategoryTheory.Category.id_comp] at htriX
    have happX := congrArg (fun f => f.app (F.op.obj U)) htriX
    have hElemX := congrArg (fun g => g ((α.hom.app M).app U s)) happX
    have hHom : (((τX.hom.app M).val.app (F.op.obj U))
        ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s))) =
        ((α.hom.app M).app U s) := hElemX
    have hMap : (((moduleDirectImage φ).map (τX.hom.app M)).val.app U
        ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s))) =
        ((α.hom.app M).app U s) := by
      show (((τX.hom.app M).val.app (F.op.obj U))
          ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s))) = _
      exact hHom
    have hInv := Iso.hom_inv_id (Functor.isoWhiskerRight τX (moduleDirectImage φ))
    have happM := congrArg (fun f => f.app M) hInv
    have hValInv := congrArg (fun f => f.val) happM
    have happInv := congrArg (fun f => f.app U) hValInv
    have hElemInv := congrArg (fun g => g ((ηX.app (JX.obj M)).app (F.op.obj U)
      ((α.hom.app M).app U s))) happInv
    -- cancel hom with its inverse to isolate the summand
    have hCancel : (((Functor.isoWhiskerRight τX (moduleDirectImage φ)).symm.hom.app M).val.app U
        (((moduleDirectImage φ).map (τX.hom.app M)).val.app U
          ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s)))) =
        ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s)) := by
      exact hElemInv
    rw [hMap] at hCancel
    exact hCancel
  show HEq (((Functor.isoWhiskerRight τX (moduleDirectImage φ)).symm.hom.app M).val.app U
      ((γ.hom.app M).val.app U
        (((Functor.isoWhiskerLeft (Scheme.Modules.pushforward f) τS).hom.app M).val.app U
          ((ηS.app (JS.obj ((Scheme.Modules.pushforward f).obj M))).app U s)))) _
  rw [h1, h2, h3]
  exact HEq.rfl

end HodgeAtoms.SchemeEtaleZariski
