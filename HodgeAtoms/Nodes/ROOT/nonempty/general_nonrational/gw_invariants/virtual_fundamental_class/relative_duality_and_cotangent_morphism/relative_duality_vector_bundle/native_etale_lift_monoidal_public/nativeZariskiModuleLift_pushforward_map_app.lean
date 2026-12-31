module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_pushforward

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The ordinary direct-image comparison for the native Zariski module lift commutes
with unit sections in a morphism `c : A ⟶ f_* M` on the source scheme. -/
theorem nativeZariskiModuleLift_pushforward_map_app {X S : Scheme.{u}} (f : X ⟶ S)
    (A : S.Modules) (M : X.Modules)
    (c : A ⟶ (Scheme.Modules.pushforward f).obj M)
    (U : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift S).obj A).obj U) :
    let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
    let F := eS.inverse ⋙ Opens.map f.base ⋙ eX.functor
    let RX := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    let RS := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    let JX := nativeZariskiPresheafLift X
    let JS := nativeZariskiPresheafLift S
    let ηX := (PresheafOfModules.sheafificationAdjunction (𝟙 RX.obj)).unit
    let ηS := (PresheafOfModules.sheafificationAdjunction (𝟙 RS.obj)).unit
    let β := (nativeZariskiModuleLift_pushforward f).choose
    ((((nativeZariskiModuleLift S).map c ≫ β.hom.app M).val.app U)
      ((ηS.app (JS.obj A)).app U s)) =
    (ηX.app (JX.obj M)).app (F.op.obj U) ((JS.map c).app U s) := by
  intro eX eS F RX RS JX JS ηX ηS β
  let α := (nativeZariskiPresheafLift_pushforward f).choose
  have hα : ∀ (M' : X.Modules) (U' : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
      (s' : ((nativeZariskiPresheafLift S).obj ((Scheme.Modules.pushforward f).obj M')).obj U'),
      HEq ((α.hom.app M').app U' s') s' :=
    (nativeZariskiPresheafLift_pushforward f).choose_spec
  have hβ := (nativeZariskiModuleLift_pushforward f).choose_spec
  dsimp only at hβ
  have hstep2 :
      ((nativeZariskiModuleLift S).map c).val.app U ((ηS.app (JS.obj A)).app U s) =
        (ηS.app (JS.obj ((Scheme.Modules.pushforward f).obj M))).app U
          ((JS.map c).app U s) := by
    have hnat := ηS.naturality (JS.map c)
    have happ := congrArg (fun φ => φ.app U s) hnat
    simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply,
      Functor.id_map, Functor.id_obj] at happ
    exact happ.symm
  have hβapp :
      (β.hom.app M).val.app U
        ((ηS.app (JS.obj ((Scheme.Modules.pushforward f).obj M))).app U
          ((JS.map c).app U s)) =
      (ηX.app (JX.obj M)).app (F.op.obj U)
        ((α.hom.app M).app U ((JS.map c).app U s)) :=
    eq_of_heq (hβ M U ((JS.map c).app U s))
  have hαapp :
      (α.hom.app M).app U ((JS.map c).app U s) = (JS.map c).app U s :=
    eq_of_heq (hα M U ((JS.map c).app U s))
  have hcomp :
      ((((nativeZariskiModuleLift S).map c ≫ β.hom.app M).val.app U)
        ((ηS.app (JS.obj A)).app U s)) =
      (β.hom.app M).val.app U
        (((nativeZariskiModuleLift S).map c).val.app U
          ((ηS.app (JS.obj A)).app U s)) := by
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app]
    exact ModuleCat.comp_apply _ _ _
  have hstep12 :
      (β.hom.app M).val.app U
        (((nativeZariskiModuleLift S).map c).val.app U
          ((ηS.app (JS.obj A)).app U s)) =
      (β.hom.app M).val.app U
        ((ηS.app (JS.obj ((Scheme.Modules.pushforward f).obj M))).app U
          ((JS.map c).app U s)) := by
    rw [hstep2]
  have hfinal :
      (ηX.app (JX.obj M)).app (F.op.obj U)
        ((α.hom.app M).app U ((JS.map c).app U s)) =
      (ηX.app (JX.obj M)).app (F.op.obj U) ((JS.map c).app U s) := by
    rw [hαapp]
  exact hcomp.trans (hstep12.trans (hβapp.trans hfinal))

end HodgeAtoms.SchemeEtaleZariski
