module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLiftTensor_tmul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_pushforward_map_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.moduleDirectImage_μ_map_tmul.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3.api

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

private theorem sheafTensorHom_forget_tmul {T : Scheme.{u}}
    {A B C D E Z : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} T).1)}
    (p : A ⟶ C) (q : B ⟶ D) (c : C ⊗ D ⟶ E) (d : E ⟶ Z) (U : (AsSmall.{u+1} T.Opens)ᵒᵖ)
    (x : A.val.obj U) (y : B.val.obj U) :
    let R := (zariskiLiftedCommRingSheaf.{u,u+1} T).1
    let G := SheafOfModules.forget (ringCatSheaf R)
    ((p ⊗ₘ q) ≫ c ≫ d).val.app U ((Functor.LaxMonoidal.μ G A B).app U (x ⊗ₜ[R.obj.obj U] y)) =
      (c.val.app U ≫ d.val.app U) ((Functor.LaxMonoidal.μ G C D).app U
        ((p.val.app U x) ⊗ₜ[R.obj.obj U] (q.val.app U y))) := by
  intro R G
  have hn := Functor.LaxMonoidal.μ_natural (F := G) p q
  have he := congrArg (fun f => (f.app U) (x ⊗ₜ[R.obj.obj U] y)) hn
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at he
  rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
    SheafOfModules.comp_val, PresheafOfModules.comp_app]
  exact congrArg (fun z => (c.val.app U ≫ d.val.app U) z) he.symm

attribute [local irreducible] moduleDirectImage zariskiLiftedRingedToposMorphism

/-- On sections over a lifted open `U` of `T`, the direct-image side of the
pushforward comparison for a morphism `g : C ⟶ T` sends the tensor of sheafification
unit sections of `x` and `y` to the sheafification unit of the lifted forgetful
tensor comparison on `C` at the inverse-image open. -/
theorem nativeZariskiModuleLift_pushforward_tensor_right_tmul
    {C T : Scheme.{u}} (g : C ⟶ T) (M N : C.Modules)
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (x : ((Scheme.Modules.pushforward g).obj M).val.presheaf.obj
      (AsSmall.equiv.inverse.op.obj U))
    (y : ((Scheme.Modules.pushforward g).obj N).val.presheaf.obj
      (AsSmall.equiv.inverse.op.obj U)) :
    let eC : C.Opens ≌ AsSmall.{u + 1} C.Opens := AsSmall.equiv
    let eT : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    let F := eT.inverse ⋙ Opens.map g.base ⋙ eC.functor
    let RT := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let RC := (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
    let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
    let β := (nativeZariskiModuleLift_pushforward g).choose.hom
    let JT := nativeZariskiPresheafLift T
    let JC := nativeZariskiPresheafLift C
    let ηT := (TauCeti.SheafOfModules.sheafificationForgetAdjunction RT).unit
    let ηC := (TauCeti.SheafOfModules.sheafificationForgetAdjunction RC).unit
    ((((β.app M ⊗ₘ β.app N) ≫
        moduleDirectImageLaxMonoidalMu φ
          ((nativeZariskiModuleLift C).obj M)
          ((nativeZariskiModuleLift C).obj N) ≫
        (moduleDirectImage φ).map (nativeZariskiModuleLiftTensor C M N)).val.app U)
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf RT))
          ((nativeZariskiModuleLift T).obj ((Scheme.Modules.pushforward g).obj M))
          ((nativeZariskiModuleLift T).obj ((Scheme.Modules.pushforward g).obj N))).app U
        (((ηT.app (JT.obj ((Scheme.Modules.pushforward g).obj M))).app U (ULift.up x)) ⊗ₜ[
            RT.obj.obj U]
          ((ηT.app (JT.obj ((Scheme.Modules.pushforward g).obj N))).app U (ULift.up y))))) =
    (by with_unfolding_all exact ((ηC.app (JC.obj (M ⊗ N))).app (F.op.obj U)
      (ULift.up ((Functor.LaxMonoidal.μ (SheafOfModules.forget C.ringCatSheaf) M N).app
        (AsSmall.equiv.inverse.op.obj (F.op.obj U))
        (x ⊗ₜ[C.sheaf.obj.obj (AsSmall.equiv.inverse.op.obj (F.op.obj U))] y))))) := by
  intro eC eT F RT RC φ β JT JC ηT ηC
  let M_T : T.Modules := (Scheme.Modules.pushforward g).obj M
  let N_T : T.Modules := (Scheme.Modules.pushforward g).obj N
  let L_M : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
    (nativeZariskiModuleLift C).obj M
  let L_N : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
    (nativeZariskiModuleLift C).obj N
  let L_MN : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
    (nativeZariskiModuleLift C).obj (M ⊗ N)
  let c : L_M ⊗ L_N ⟶ L_MN := nativeZariskiModuleLiftTensor C M N
  let a : ((nativeZariskiModuleLift T).obj M_T).val.obj U :=
    (ηT.app (JT.obj M_T)).app U (ULift.up x)
  let b : ((nativeZariskiModuleLift T).obj N_T).val.obj U :=
    (ηT.app (JT.obj N_T)).app U (ULift.up y)
  have hnat := sheafTensorHom_forget_tmul (T := T)
    (A := (nativeZariskiModuleLift T).obj M_T)
    (B := (nativeZariskiModuleLift T).obj N_T)
    (C := (moduleDirectImage φ).obj L_M) (D := (moduleDirectImage φ).obj L_N)
    (E := (moduleDirectImage φ).obj (L_M ⊗ L_N)) (Z := (moduleDirectImage φ).obj L_MN)
    (β.app M) (β.app N)
    (moduleDirectImageLaxMonoidalMu φ L_M L_N) ((moduleDirectImage φ).map c) U a b
  have hmu := moduleDirectImage_μ_map_tmul g c U ((β.app M).val.app U a) ((β.app N).val.app U b)
  have hm := nativeZariskiModuleLift_pushforward_map_app g M_T M (𝟙 _) U (ULift.up x)
  have hn' := nativeZariskiModuleLift_pushforward_map_app g N_T N (𝟙 _) U (ULift.up y)
  dsimp only at hm hn'
  rw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, PresheafOfModules.id_app,
    ModuleCat.id_apply] at hm hn'
  rw [← TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app (R := RT) (P := JT.obj M_T),
    ← TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app (R := RC) (P := JC.obj M)] at hm
  rw [← TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app (R := RT) (P := JT.obj N_T),
    ← TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app (R := RC) (P := JC.obj N)] at hn'
  dsimp only [CategoryTheory.Functor.comp_obj, φ, M_T, N_T, L_M, L_N, L_MN, c, a, b, RT] at hnat ⊢
  with_unfolding_all refine hnat.trans ?_
  dsimp only [CategoryTheory.Functor.comp_obj, φ, M_T, N_T, L_M, L_N, L_MN, c, a, b, RT] at hmu
  with_unfolding_all refine hmu.trans ?_
  have he := nativeZariskiModuleLiftTensor_tmul M N (F.op.obj U) x y
  with_unfolding_all refine Eq.trans ?_ he
  with_unfolding_all apply congrArg
  with_unfolding_all apply congrArg
  with_unfolding_all exact congrArg₂ (TensorProduct.tmul (RC.obj.obj (F.op.obj U))) hm hn'

end HodgeAtoms
