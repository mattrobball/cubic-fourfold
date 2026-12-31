module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.PullbackCoherence

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- The inverse of the pullback congruence for `f = g` at a sheaf is the pullback
congruence for `g = f`. -/
theorem pullbackCongr_app_symm {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (E : Y.Modules) :
    ((Scheme.Modules.pullbackCongr h).app E).symm = (Scheme.Modules.pullbackCongr h.symm).app E := by
  subst h
  have hrefl : (Scheme.Modules.pullbackCongr (rfl : f = f)).app E = Iso.refl _ := by
    apply Iso.ext
    rw [Iso.app_hom, Stacks.PolarizedAlgebraization.pullbackCongr_hom_app_eq_eqToHom,
      eqToHom_refl, Iso.refl_hom]
  rw [hrefl, Iso.refl_symm]

/-- Abstract assembly of a base-changed comparison. If `α'` and `β'` are canonical
identifications `cA₁' ≫ cA₂`, `cD₁' ≫ cD₂` followed by `G α₀`, `G β₀` and transport
isomorphisms, with `cA₁' = cA₁` and `cD₁' = cD₁`, and the transported middle isomorphisms
are compatible with `G δ₀`, then `cA₁ ≫ cA₂`, `G (α₀ ≫ δ₀ ≫ β₀⁻¹)` and `(cD₁ ≫ cD₂)⁻¹`
compose to `α' ≫ δ' ≫ β'⁻¹`. -/
theorem iso_baseChange_assembly {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {X₁ X₂ Y₁ Y₂ : C} {A' A'' B' B'' P₁ Z₁ Z₂ Z₃ Q₁ Z₄ : D}
    (α₀ : X₁ ≅ Y₁) (δ₀ : Y₁ ≅ Y₂) (β₀ : X₂ ≅ Y₂)
    (cA₁ cA₁' : A' ≅ A'') (cA₂ : A'' ≅ G.obj X₁) (cD₁ cD₁' : B' ≅ B'') (cD₂ : B'' ≅ G.obj X₂)
    (tP : G.obj Y₁ ≅ P₁) (mP : P₁ ≅ Z₁) (dW : Z₁ ≅ Z₂) (δ' : Z₂ ≅ Z₃)
    (tQ : G.obj Y₂ ≅ Q₁) (mQ : Q₁ ≅ Z₄) (dV : Z₄ ≅ Z₃)
    (α' : A' ≅ Z₂) (β' : B' ≅ Z₃)
    (hα : α' = cA₁' ≪≫ cA₂ ≪≫ G.mapIso α₀ ≪≫ tP ≪≫ mP ≪≫ dW)
    (hβ : β' = cD₁' ≪≫ cD₂ ≪≫ G.mapIso β₀ ≪≫ tQ ≪≫ mQ ≪≫ dV)
    (hcA : cA₁' = cA₁) (hcD : cD₁' = cD₁)
    (hmid : (tP ≪≫ mP).hom ≫ dW.hom ≫ δ'.hom = G.map δ₀.hom ≫ (tQ ≪≫ mQ).hom ≫ dV.hom) :
    (cA₁ ≪≫ cA₂) ≪≫ G.mapIso (α₀ ≪≫ δ₀ ≪≫ β₀.symm) ≪≫ (cD₁ ≪≫ cD₂).symm =
      α' ≪≫ δ' ≪≫ β'.symm := by
  subst hα hβ hcA hcD
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.trans_inv,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc] at hmid ⊢
  rw [reassoc_of% hmid]
  simp

set_option backward.isDefEq.respectTransparency.types false in
/-- Middle compatibility for the base change of an associated-sheaf determinant
isomorphism. Let `D₀ : X₀ ≃ Y₀` be `L`-linear and let `bcX`, `bcY` identify the base
changes to `L'` with `P₁`, `Q₁`. If (for `L'` nontrivial) the base change of `D₀`,
conjugated by `bcX`, `bcY`, is `dW ≫ D' ≫ dV⁻¹`, then the base-change identification of
associated sheaves at `X₀`, followed by `dW` and `D'`, equals the pullback along
`Spec(L → L')` of the associated sheaf of `D₀`, followed by the base-change
identification at `Y₀` and `dV`. -/
theorem tildeDet_baseChange_mid {L L' : Type u} [CommRing L] [CommRing L'] [Algebra L L']
    {X₀ Y₀ : Type u} [AddCommGroup X₀] [Module L X₀] [AddCommGroup Y₀] [Module L Y₀]
    {P₁ P₂ Q₁ Q₂ : Type u} [AddCommGroup P₁] [Module L' P₁] [AddCommGroup P₂] [Module L' P₂]
    [AddCommGroup Q₁] [Module L' Q₁] [AddCommGroup Q₂] [Module L' Q₂]
    (D₀ : X₀ ≃ₗ[L] Y₀) (bcX : L' ⊗[L] X₀ ≃ₗ[L'] P₁) (bcY : L' ⊗[L] Y₀ ≃ₗ[L'] Q₁)
    (dW : P₁ ≃ₗ[L'] P₂) (dV : Q₁ ≃ₗ[L'] Q₂) (D' : P₂ ≃ₗ[L'] Q₂)
    (h : Nontrivial L' →
      bcX.symm ≪≫ₗ D₀.baseChange L L' X₀ Y₀ ≪≫ₗ bcY = dW ≪≫ₗ D' ≪≫ₗ dV.symm) :
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap L L'))).app (ModuleCat.of L X₀) ≪≫
      (tilde.functor (CommRingCat.of L')).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := L') (ModuleCat.of L X₀) ≪≫
          bcX.toModuleIso)).hom ≫
      ((tilde.functor (CommRingCat.of L')).mapIso dW.toModuleIso).hom ≫
      ((tilde.functor (CommRingCat.of L')).mapIso D'.toModuleIso).hom =
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L L')))).map
        ((tilde.functor (CommRingCat.of L)).mapIso D₀.toModuleIso).hom ≫
      ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap L L'))).app (ModuleCat.of L Y₀) ≪≫
        (tilde.functor (CommRingCat.of L')).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L') (ModuleCat.of L Y₀) ≪≫
            bcY.toModuleIso)).hom ≫
      ((tilde.functor (CommRingCat.of L')).mapIso dV.toModuleIso).hom := by
  have hmod : (ModuleCat.extendScalarsAlgebraMapIso (S := L') (ModuleCat.of L X₀)).hom ≫
      bcX.toModuleIso.hom ≫ dW.toModuleIso.hom ≫ D'.toModuleIso.hom =
      (ModuleCat.extendScalars (algebraMap L L')).map D₀.toModuleIso.hom ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := L') (ModuleCat.of L Y₀)).hom ≫
        bcY.toModuleIso.hom ≫ dV.toModuleIso.hom := by
    rw [ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rcases subsingleton_or_nontrivial L' with hL' | hL'
    · have : Subsingleton Q₂ := Module.subsingleton L' Q₂
      exact Subsingleton.elim _ _
    · have hx := LinearEquiv.congr_fun (h hL') (bcX x)
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hx
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      rw [show (LinearMap.baseChange L' D₀.toLinearMap) x =
        LinearEquiv.baseChange L L' X₀ Y₀ D₀ x from rfl, hx, LinearEquiv.apply_symm_apply]
  have hnat := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
    (CommRingCat.ofHom (algebraMap L L'))).hom.naturality D₀.toModuleIso.hom
  simp only [Functor.comp_map] at hnat
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% hnat]
  simp only [← Functor.map_comp]
  congr 2

end HodgeAtoms
