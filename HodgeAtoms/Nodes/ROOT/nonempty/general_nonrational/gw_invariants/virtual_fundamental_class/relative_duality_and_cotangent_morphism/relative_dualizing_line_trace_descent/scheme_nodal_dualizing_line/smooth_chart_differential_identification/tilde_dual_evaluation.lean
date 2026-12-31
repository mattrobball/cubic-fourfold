module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.monoidal_dual_evaluation
public import TauCeti.AlgebraicGeometry.Modules.Tilde.InternalHom
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_tilde_tensor_sections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.tilde_dual_eval_map"]
theorem tilde_dual_eval_map {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    [Module.FinitePresentation R M] :
    let T := tilde.functor R
    let j : ModuleCat.of R (Module.Dual R M) ≅ (ihom M).obj (𝟙_ (ModuleCat R)) :=
      (ModuleCat.homLinearEquiv (R := R) (S := R) (M := M)
      (N := 𝟙_ (ModuleCat R))).toModuleIso.symm
    let e := T.mapIso j ≪≫ (TauCeti.AlgebraicGeometry.tildeIhomIso M).app (𝟙_ (ModuleCat R)) ≪≫
      (ihom (T.obj M)).mapIso (Functor.Monoidal.εIso T).symm
    (T.obj M ◁ e.hom) ≫ (ihom.ev (T.obj M)).app (𝟙_ (Spec R).Modules) =
      Functor.LaxMonoidal.μ T M (ModuleCat.of R (Module.Dual R M)) ≫
        T.map (M ◁ j.hom ≫ (ihom.ev M).app (𝟙_ (ModuleCat R))) ≫
        Functor.OplaxMonoidal.η T := by
  intro T j e
  have h := functor_dual_eval_transport T M (ModuleCat.of R (Module.Dual R M)) j.hom
  have hcomp : ((TauCeti.AlgebraicGeometry.tildeIhomIso M).app (𝟙_ (ModuleCat R))).hom =
      (T.ihomComparison M).app (𝟙_ (ModuleCat R)) := by
    exact congrArg (fun η => η.app (𝟙_ (ModuleCat R))) (TauCeti.AlgebraicGeometry.tildeIhomIso_hom M)
  dsimp only [e, Iso.trans_hom, Functor.mapIso_hom]
  rw [hcomp]
  simpa only [Iso.symm_hom, Functor.Monoidal.εIso_inv] using h
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.tilde_dual_eval_tmul"]
theorem tilde_dual_eval_tmul {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    [Module.FinitePresentation R M] (x : M) (ψ : Module.Dual R M) :
    let T := tilde.functor R
    let D := ModuleCat.of R (Module.Dual R M)
    let j : D ≅ (ihom M).obj (𝟙_ (ModuleCat R)) :=
      (ModuleCat.homLinearEquiv (R := R) (S := R) (M := M)
        (N := 𝟙_ (ModuleCat R))).toModuleIso.symm
    let e := T.mapIso j ≪≫ (TauCeti.AlgebraicGeometry.tildeIhomIso M).app (𝟙_ (ModuleCat R)) ≪≫
      (ihom (T.obj M)).mapIso (Functor.Monoidal.εIso T).symm
    Scheme.Modules.Hom.app ((ihom.ev (T.obj M)).app (𝟙_ (Spec R).Modules)) ⊤
      (Scheme.Modules.tmulRight (T.obj M) (e.hom.app ⊤ (tilde.toOpen D ⊤ ψ))
        (tilde.toOpen M ⊤ x)) =
    (Functor.OplaxMonoidal.η T).app ⊤ (tilde.toOpen (𝟙_ (ModuleCat R)) ⊤ (ψ x)) := by
  intro T D j e
  let μ := Functor.Monoidal.μIso T M D
  let t := Scheme.Modules.tmulRight (T.obj M) (tilde.toOpen D ⊤ ψ) (tilde.toOpen M ⊤ x)
  let p := tilde.toOpen (ModuleCat.of R (M ⊗[R] D)) ⊤ (x ⊗ₜ[R] ψ)
  have hμinv : μ.inv.app ⊤ p = t := tilde_tensor_delta_tmul M D x ψ
  have hμ : μ.hom.app ⊤ t = p := by
    rw [← hμinv]
    exact Stacks.SheafOfModules.iso_inv_hom_app_apply μ.symm (op ⊤) _
  have heval : (M ◁ j.hom ≫ (ihom.ev M).app (𝟙_ (ModuleCat R))) (x ⊗ₜ[R] ψ) = ψ x := by
    change ((ihom.ev M).app (𝟙_ (ModuleCat R)))
      (x ⊗ₜ[R] ((ModuleCat.homLinearEquiv (R := R) (S := R) (M := M)
        (N := 𝟙_ (ModuleCat R))).symm ψ)) = ψ x
    rw [ModuleCat.ihom_ev_app]
    rfl
  have h := tilde_dual_eval_map (R := R) M
  change (T.obj M ◁ e.hom) ≫ (ihom.ev (T.obj M)).app (𝟙_ (Spec R).Modules) = _ at h
  have hs := congrArg (fun k : T.obj M ⊗ T.obj D ⟶ 𝟙_ (Spec R).Modules => k.app ⊤ t) h
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hs
  rw [← MonoidalCategory.id_tensorHom] at hs
  erw [sheafTensorHom_app_tmulRight ⊤ (𝟙 (T.obj M)) e.hom _ _] at hs
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hs
  change _ = (Functor.OplaxMonoidal.η T).app ⊤
    ((T.map (M ◁ j.hom ≫ (ihom.ev M).app (𝟙_ (ModuleCat R)))).app ⊤ (μ.hom.app ⊤ t)) at hs
  rw [hμ] at hs
  have hmap := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
    (M ◁ j.hom ≫ (ihom.ev M).app (𝟙_ (ModuleCat R))) ⊤ (x ⊗ₜ[R] ψ)
  change (T.map (M ◁ j.hom ≫ (ihom.ev M).app (𝟙_ (ModuleCat R)))).app ⊤ p = _ at hmap
  rw [hmap, heval] at hs
  exact hs
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.tilde_rightUnitor_tmul"]
theorem tilde_rightUnitor_tmul {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (x : M) (r : R) :
    let T := tilde.functor R
    (ρ_ (T.obj M)).hom.app ⊤ (Scheme.Modules.tmulRight (T.obj M)
      ((Functor.OplaxMonoidal.η T).app ⊤ (tilde.toOpen (𝟙_ (ModuleCat R)) ⊤ r))
      (tilde.toOpen M ⊤ x)) = tilde.toOpen M ⊤ (r • x) := by
  intro T
  let I : ModuleCat R := 𝟙_ (ModuleCat R)
  let p := tilde.toOpen (ModuleCat.of R (M ⊗[R] I)) ⊤ (x ⊗ₜ[R] r)
  let t := Scheme.Modules.tmulRight (T.obj M) (tilde.toOpen I ⊤ r) (tilde.toOpen M ⊤ x)
  have hδ : (Functor.OplaxMonoidal.δ T M I).app ⊤ p = t :=
    tilde_tensor_delta_tmul M I x r
  have h := Functor.Monoidal.map_rightUnitor T M
  have hs := congrArg (fun k : T.obj (M ⊗ I) ⟶ T.obj M => k.app ⊤ p) h
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hs
  rw [hδ] at hs
  rw [← MonoidalCategory.id_tensorHom] at hs
  erw [sheafTensorHom_app_tmulRight ⊤ (𝟙 (T.obj M)) (Functor.OplaxMonoidal.η T)
    (tilde.toOpen I ⊤ r) (tilde.toOpen M ⊤ x)] at hs
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hs
  have hm := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (ρ_ M).hom ⊤ (x ⊗ₜ[R] r)
  change (T.map (ρ_ M).hom).app ⊤ p = _ at hm
  rw [hm, ModuleCat.MonoidalCategory.rightUnitor_hom_apply] at hs
  exact hs.symm
end HodgeAtoms
