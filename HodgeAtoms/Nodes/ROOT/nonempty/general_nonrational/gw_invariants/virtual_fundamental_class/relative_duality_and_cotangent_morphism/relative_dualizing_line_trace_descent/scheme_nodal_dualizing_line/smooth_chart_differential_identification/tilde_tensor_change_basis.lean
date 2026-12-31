module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.tensor_comparison_transport
public section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.tilde_tensor_square_change_basis"]
theorem tilde_tensor_square_change_basis {R : CommRingCat.{u}}
    (A B E : (Spec R).Modules) (M N P M' P' : ModuleCat.{u} R)
    (a : A ≅ tilde M) (b : B ≅ tilde N) (c : E ≅ tilde P)
    (em : M ≃ₗ[R] M') (ep : P ≃ₗ[R] P')
    (w : A ⊗ B ⟶ E) (s : M ⊗[R] N ≃ₗ[R] P)
    (h : w ≫ c.hom = (a.hom ⊗ₘ b.hom) ≫
      (Functor.Monoidal.μIso (tilde.functor R) M N).hom ≫
        (tilde.functor R).map (ModuleCat.ofHom s.toLinearMap)) :
    let T := tilde.functor R
    let em' := em.toModuleIso
    let ep' := ep.toModuleIso
    let s' := TensorProduct.congr em.symm (LinearEquiv.refl R N) ≪≫ₗ s ≪≫ₗ ep
    w ≫ (c ≪≫ T.mapIso ep').hom =
      ((a ≪≫ T.mapIso em').hom ⊗ₘ b.hom) ≫
        (Functor.Monoidal.μIso T M' N).hom ≫ T.map (ModuleCat.ofHom s'.toLinearMap) := by
  intro T em' ep' s'
  have hmap : (em'.inv ⊗ₘ 𝟙 N) ≫ ModuleCat.ofHom s.toLinearMap ≫ ep'.hom =
      ModuleCat.ofHom s'.toLinearMap := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.comp_apply,
      ModuleCat.id_apply, TensorProduct.congr_tmul, LinearEquiv.trans_apply]
    rfl
  have h' := tensor_square_change_basis T a b c em' (Iso.refl N) ep' w
    (ModuleCat.ofHom s.toLinearMap) h
  simp only [Iso.refl_hom, Iso.refl_inv, Functor.mapIso_hom, Functor.map_id,
    Iso.trans_hom, Category.comp_id] at h'
  rw [hmap] at h'
  have hid : T.map (𝟙 N) = 𝟙 (T.obj N) := T.map_id N
  rw [hid, Category.comp_id] at h'
  change w ≫ c.hom ≫ T.map ep'.hom =
    ((a.hom ≫ T.map em'.hom) ⊗ₘ b.hom) ≫
      (Functor.Monoidal.μIso T M' N).hom ≫ T.map (ModuleCat.ofHom s'.toLinearMap)
  exact h'
end HodgeAtoms
