module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_tilde_tensor_sections
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.tilde_tensor_square_on_sections"]
theorem tilde_tensor_square_on_sections {R : CommRingCat.{u}}
    (A B E : (Spec R).Modules) (M N P : ModuleCat.{u} R)
    (eA : A ≅ tilde M) (eB : B ≅ tilde N) (eE : E ≅ tilde P)
    (w : A ⊗ B ⟶ E) (e : M ⊗[R] N →ₗ[R] P)
    (hw : w ≫ eE.hom = (eA.hom ⊗ₘ eB.hom) ≫
      (Functor.Monoidal.μIso (tilde.functor R) M N).hom ≫ (tilde.functor R).map (ModuleCat.ofHom e))
    (a : Γ(A,⊤)) (b : Γ(B,⊤)) (x : M) (y : N)
    (ha : eA.hom.app ⊤ a = tilde.toOpen M ⊤ x)
    (hb : eB.hom.app ⊤ b = tilde.toOpen N ⊤ y) :
    eE.hom.app ⊤ (w.app ⊤ (Scheme.Modules.tmulRight A b a)) = tilde.toOpen P ⊤ (e (x ⊗ₜ[R] y)) := by
  let T := tilde.functor R
  let μ := Functor.Monoidal.μIso T M N
  let p := tilde.toOpen (ModuleCat.of R (M ⊗[R] N)) ⊤ (x ⊗ₜ[R] y)
  let t := Scheme.Modules.tmulRight (T.obj M) (tilde.toOpen N ⊤ y) (tilde.toOpen M ⊤ x)
  have hinv : μ.inv.app ⊤ p = t := tilde_tensor_delta_tmul M N x y
  have hμ : μ.hom.app ⊤ t = p := by
    rw [← hinv]
    exact Stacks.SheafOfModules.iso_inv_hom_app_apply μ.symm (op ⊤) _
  have hw' := congrArg (fun k : A ⊗ B ⟶ T.obj P => k.app ⊤ (Scheme.Modules.tmulRight A b a)) hw
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hw'
  erw [sheafTensorHom_app_tmulRight ⊤ eA.hom eB.hom b a] at hw'
  rw [ha, hb] at hw'
  change _ = (T.map (ModuleCat.ofHom e)).app ⊤ (μ.hom.app ⊤ t) at hw'
  have h1 : (T.map (ModuleCat.ofHom e)).app ⊤ (μ.hom.app ⊤ t) =
      (T.map (ModuleCat.ofHom e)).app ⊤ p := congrArg ((T.map (ModuleCat.ofHom e)).app ⊤) hμ
  have h2 : (T.map (ModuleCat.ofHom e)).app ⊤ p = tilde.toOpen P ⊤ (e (x ⊗ₜ[R] y)) :=
    TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (R := R) (M := ModuleCat.of R (M ⊗[R] N)) (N := P)
      (ModuleCat.ofHom e) ⊤ (x ⊗ₜ[R] y)
  exact hw'.trans (h1.trans h2)

end HodgeAtoms
