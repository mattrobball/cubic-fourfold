module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_wedge_formula
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
/-- A tensor product of morphisms acts on a tensor of sections factorwise. -/
theorem sheafTensorHom_app_tmulRight {Y : Scheme.{u}} {F L F' L' : Y.Modules} (U : Y.Opens)
    (φ : F ⟶ F') (ψ : L ⟶ L') (e : Γ(L, U)) (t : Γ(F, U)) :
    AlgebraicGeometry.Scheme.Modules.Hom.app (φ ⊗ₘ ψ) U
        (AlgebraicGeometry.Scheme.Modules.tmulRight F e t) =
      AlgebraicGeometry.Scheme.Modules.tmulRight F'
        (AlgebraicGeometry.Scheme.Modules.Hom.app ψ U e)
        (AlgebraicGeometry.Scheme.Modules.Hom.app φ U t) := by
  have hWhiskerRightApp : ∀ {F F' L : Y.Modules} (φ : F ⟶ F') (e : Γ(L, U)) (t : Γ(F, U)),
      AlgebraicGeometry.Scheme.Modules.Hom.app (φ ▷ L) U
          (AlgebraicGeometry.Scheme.Modules.tmulRight F e t) =
        AlgebraicGeometry.Scheme.Modules.tmulRight F' e
          (AlgebraicGeometry.Scheme.Modules.Hom.app φ U t) := by
    intro F F' L φ e t
    rw [AlgebraicGeometry.Scheme.Modules.tmulRight_apply,
      AlgebraicGeometry.Scheme.Modules.tmulRight_apply]
    have h := congrArg (fun θ => θ.hom (t ⊗ₜ e))
      (Functor.LaxMonoidal.μ_natural_left
        (AlgebraicGeometry.Scheme.Modules.sectionsFunctor U) φ L)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    simp [AlgebraicGeometry.Scheme.Modules.Hom.app_apply] at h ⊢
    exact h.symm
  rw [CategoryTheory.MonoidalCategory.tensorHom_def, AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, hWhiskerRightApp,
    AlgebraicGeometry.Scheme.Modules.whiskerLeft_app_tmulRight]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.sheaf_contraction_on_wedge"]
theorem sheaf_contraction_on_wedge {X : Scheme.{u}} (N Q E : X.Modules)
    (w : N ⊗ Q ≅ E) (U : X.Opens) (x : Γ(N,U)) (y : Γ(Q,U))
    (ψ : Γ((ihom N).obj (𝟙_ X.Modules), U)) :
    let D := (ihom N).obj (𝟙_ X.Modules)
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ X.Modules)) ≫ (ρ_ Q).hom
    σ.app U (Scheme.Modules.tmulRight E ψ (w.hom.app U (Scheme.Modules.tmulRight N y x))) =
      (ρ_ Q).hom.app U (Scheme.Modules.tmulRight Q
        (((ihom.ev N).app (𝟙_ X.Modules)).app U (Scheme.Modules.tmulRight N ψ x)) y) := by
  intro D σ
  dsimp only [σ]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [sheafTensorHom_app_tmulRight U w.inv (𝟙 D) ψ _]
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have hc : w.inv.app U (w.hom.app U (Scheme.Modules.tmulRight N y x)) =
      Scheme.Modules.tmulRight N y x := Stacks.SheafOfModules.iso_inv_hom_app_apply w (op U) _
  rw [hc]
  erw [sheafTensorHom_app_tmulRight U (β_ N Q).hom (𝟙 D) ψ _]
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [scheme_braiding_tmulRight N Q U x y]
  rw [Scheme.Modules.associator_hom_app_tmulRight]
  erw [sheafTensorHom_app_tmulRight U (𝟙 Q) ((ihom.ev N).app (𝟙_ X.Modules)) _ _]
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rfl
set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.sheaf_contraction_change_target"]
theorem sheaf_contraction_change_target {X : Scheme.{u}}
    (N Q E E' : X.Modules) (w : N ⊗ Q ≅ E) (e : E ≅ E') :
    let D := (ihom N).obj (𝟙_ X.Modules)
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ X.Modules)) ≫ (ρ_ Q).hom
    let σ' : E' ⊗ D ⟶ Q := ((w ≪≫ e).inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ X.Modules)) ≫ (ρ_ Q).hom
    σ' = (e.inv ⊗ₘ 𝟙 D) ≫ σ := by
  intro D σ σ'
  dsimp only [σ, σ', Iso.trans_inv]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
end HodgeAtoms
