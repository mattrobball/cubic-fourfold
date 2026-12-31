module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_surj_det_contraction
public import Mathlib.Algebra.Homology.Double
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public section
open CategoryTheory TensorProduct
open scoped TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.double_baseChange_self_terms"]
theorem double_baseChange_self_terms {A : Type u} [CommRing A]
    (M N Z Q : ModuleCat.{u} A) (d : M →ₗ[A] N) (q : Z ⟶ Q) (b : N →ₗ[A] Q) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (d.baseChange A)
    let P := HomologicalComplex.double dP hRel
    let T := HomologicalComplex.double q hRel
    let eM : M ≃ₗ[A] P.X (-1) := (TensorProduct.lid A M).symm ≪≫ₗ
      (HomologicalComplex.doubleXIso₀ dP hRel).toLinearEquiv.symm
    let eN : N ≃ₗ[A] P.X 0 := (TensorProduct.lid A N).symm ≪≫ₗ
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).toLinearEquiv.symm
    let eQ : Q ≃ₗ[A] T.X 0 := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
    (P.d (-1) 0).hom.comp eM.toLinearMap = eN.toLinearMap.comp d ∧
    ∀ (g : P ⟶ T),
      g.f 0 ≫ (HomologicalComplex.doubleXIso₁ q hRel (by decide)).hom =
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫ ModuleCat.ofHom (b.liftBaseChange A) →
      (g.f 0).hom.comp eN.toLinearMap = eQ.toLinearMap.comp b := by
  intro hRel dP P T eM eN eQ
  let e0 := HomologicalComplex.doubleXIso₀ dP hRel
  let e1 := HomologicalComplex.doubleXIso₁ dP hRel (by decide)
  let eT := HomologicalComplex.doubleXIso₁ q hRel (by decide)
  have he0 (x : M) : e0.hom (eM x) = (1 : A) ⊗ₜ[A] x := by
    change e0.toLinearEquiv (e0.toLinearEquiv.symm ((TensorProduct.lid A M).symm x)) = _
    rw [LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply]
  have he1 (x : N) : e1.hom (eN x) = (1 : A) ⊗ₜ[A] x := by
    change e1.toLinearEquiv (e1.toLinearEquiv.symm ((TensorProduct.lid A N).symm x)) = _
    rw [LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply]
  have heT (x : Q) : eT.hom (eQ x) = x := eT.toLinearEquiv.apply_symm_apply x
  constructor
  · ext x
    apply e1.toLinearEquiv.injective
    have hd := HomologicalComplex.double_d dP hRel (by decide)
    have hd' := congrArg (fun k : P.X (-1) ⟶ P.X 0 => k (eM x)) hd
    simp only [ModuleCat.comp_apply] at hd'
    calc
      e1.hom ((P.d (-1) 0).hom (eM x)) = dP (e0.hom (eM x)) := by
        rw [hd']
        exact e1.toLinearEquiv.apply_symm_apply _
      _ = (1 : A) ⊗ₜ[A] d x := by
        rw [he0]
        change (d.baseChange A) ((1 : A) ⊗ₜ[A] x) = _
        exact LinearMap.baseChange_tmul d (1 : A) x
      _ = e1.hom (eN (d x)) := (he1 _).symm
  · intro g hg
    ext x
    apply eT.toLinearEquiv.injective
    have hg' := congrArg (fun k : P.X 0 ⟶ Q => k (eN x)) hg
    simp only [ModuleCat.comp_apply] at hg'
    change eT.hom ((g.f 0).hom (eN x)) = b.liftBaseChange A (e1.hom (eN x)) at hg'
    rw [he1, LinearMap.liftBaseChange_one_tmul] at hg'
    exact hg'.trans (heT (b x)).symm
@[blueprint "HodgeAtoms.exact_linear_conjugate"]
theorem exact_linear_conjugate {A N E Q N' E' Q' : Type u} [CommRing A]
    [AddCommGroup N] [Module A N] [AddCommGroup E] [Module A E] [AddCommGroup Q] [Module A Q]
    [AddCommGroup N'] [Module A N'] [AddCommGroup E'] [Module A E'] [AddCommGroup Q'] [Module A Q']
    (a : N →ₗ[A] E) (b : E →ₗ[A] Q) (a' : N' →ₗ[A] E') (b' : E' →ₗ[A] Q')
    (eN : N ≃ₗ[A] N') (eE : E ≃ₗ[A] E') (eQ : Q ≃ₗ[A] Q')
    (h1 : a'.comp eN.toLinearMap = eE.toLinearMap.comp a)
    (h2 : b'.comp eE.toLinearMap = eQ.toLinearMap.comp b)
    (ha : Function.Injective a) (hab : Function.Exact a b) :
    Function.Injective a' ∧ Function.Exact a' b' := by
  have h1x (x : N) : a' (eN x) = eE (a x) := LinearMap.congr_fun h1 x
  have h2x (x : E) : b' (eE x) = eQ (b x) := LinearMap.congr_fun h2 x
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := eN.surjective x
    obtain ⟨y, rfl⟩ := eN.surjective y
    apply congrArg eN
    apply ha
    apply eE.injective
    rw [← h1x, ← h1x]
    exact hxy
  · intro x
    obtain ⟨y, rfl⟩ := eE.surjective x
    constructor
    · intro hy
      have hby : b y = 0 := by
        apply eQ.injective
        rw [← h2x, hy, map_zero]
      obtain ⟨z, hz⟩ := (hab y).1 hby
      exact ⟨eN z, (h1x z).trans (congrArg eE hz)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨v, rfl⟩ := eN.surjective z
      have hv : b (a v) = 0 := (hab (a v)).2 ⟨v, rfl⟩
      rw [← hz, h1x, h2x, hv, map_zero]
end HodgeAtoms
