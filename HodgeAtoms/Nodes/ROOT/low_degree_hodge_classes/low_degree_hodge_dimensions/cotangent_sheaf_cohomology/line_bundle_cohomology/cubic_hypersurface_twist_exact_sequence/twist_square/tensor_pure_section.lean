module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor.api

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

namespace HodgeAtoms

/-- Inserting a global section in the first factor sends a local section to the
canonical pure tensor section of the sheaf tensor product. -/
@[blueprint "twist_square_tensor_pure_section"]
theorem twistSquareTensorPureSection (X : Scheme) (M N : X.Modules)
    (U : X.Opens) (s : M.sections) (t : Γ(N, U)) :
    Scheme.Modules.Hom.app
      ((λ_ N).inv ≫
        (M.unitHomEquiv.symm s ⊗ₘ 𝟙 N) ≫
        (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫
          (M.tensorUnderlyingIso N).symm).inv) U t =
      («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        X M N).2 U (s.eval (op U)) t := by
  have hRHS : («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        X M N).2 U (s.eval (op U)) t =
      Scheme.Modules.Hom.app (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N).inv U
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 X.ringCatSheaf.obj)).unit.app (M.val ⊗ N.val)).app (op U))
          (TensorProduct.tmul Γ(X, U) (s.eval (op U)) t)) :=
    HodgeAtoms.moduleTensor_apply X M N U (s.eval (op U)) t
  have hA : (λ_ N).inv.app U t =
      AlgebraicGeometry.Scheme.Modules.tmulRight (𝟙_ X.Modules) t (1 : Γ(X, U)) := by
    have h := AlgebraicGeometry.Scheme.Modules.leftUnitor_hom_app_tmulRight
      (L := N) (U := U) (1 : Γ(X, U)) t
    rw [one_smul] at h
    conv_lhs => rw [← h]
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app]
    rfl
  have hB : Scheme.Modules.Hom.app (M.unitHomEquiv.symm s ⊗ₘ 𝟙 N) U
        (AlgebraicGeometry.Scheme.Modules.tmulRight (𝟙_ X.Modules) t (1 : Γ(X, U))) =
      AlgebraicGeometry.Scheme.Modules.tmulRight M t
        (Scheme.Modules.Hom.app (M.unitHomEquiv.symm s) U (1 : Γ(X, U))) := by
    have h1 : AlgebraicGeometry.Scheme.Modules.tmulRight (𝟙_ X.Modules) t (1 : Γ(X, U)) =
        CategoryTheory.Functor.LaxMonoidal.μ
          (AlgebraicGeometry.Scheme.Modules.sectionsFunctor U) (𝟙_ X.Modules) N
          (TensorProduct.tmul Γ(X, U) (1 : Γ(X, U)) t) :=
      AlgebraicGeometry.Scheme.Modules.tmulRight_apply _ _ _
    have h2 : AlgebraicGeometry.Scheme.Modules.tmulRight M t
          (Scheme.Modules.Hom.app (M.unitHomEquiv.symm s) U (1 : Γ(X, U))) =
        CategoryTheory.Functor.LaxMonoidal.μ
          (AlgebraicGeometry.Scheme.Modules.sectionsFunctor U) M N
          (TensorProduct.tmul Γ(X, U)
            (Scheme.Modules.Hom.app (M.unitHomEquiv.symm s) U (1 : Γ(X, U))) t) :=
      AlgebraicGeometry.Scheme.Modules.tmulRight_apply _ _ _
    rw [h1, h2]
    have h := congrArg
      (fun φ ↦ φ.hom (TensorProduct.tmul Γ(X, U) (1 : Γ(X, U)) t))
      (CategoryTheory.Functor.LaxMonoidal.μ_natural
        (AlgebraicGeometry.Scheme.Modules.sectionsFunctor U) (M.unitHomEquiv.symm s) (𝟙 N))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      CategoryTheory.Functor.map_id] at h
    exact h.symm
  have hC : Scheme.Modules.Hom.app (M.unitHomEquiv.symm s) U (1 : Γ(X, U)) =
      s.eval (op U) := by
    have h := TauCeti.SheafOfModules.unitHomEquiv_symm_val_app s (op U) (1 : Γ(X, U))
    rw [one_smul] at h
    exact h
  have hD : Scheme.Modules.Hom.app
        ((TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫
          (M.tensorUnderlyingIso N).symm).inv) U
        (AlgebraicGeometry.Scheme.Modules.tmulRight M t (s.eval (op U))) =
      Scheme.Modules.Hom.app (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N).inv U
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 X.ringCatSheaf.obj)).unit.app (M.val ⊗ N.val)).app (op U))
          (TensorProduct.tmul Γ(X, U) (s.eval (op U)) t)) := by
    have hinv : (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫
          (M.tensorUnderlyingIso N).symm).inv =
        (M.tensorUnderlyingIso N).hom ≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N).inv := by
      rw [Iso.trans_inv, Iso.symm_inv]
    rw [hinv]
    exact AlgebraicGeometry.Scheme.Modules.tensorUnderlyingIso_hom_comp_app_tmulRight
      M _ t (s.eval (op U))
  have hcomp : Scheme.Modules.Hom.app
        ((λ_ N).inv ≫ (M.unitHomEquiv.symm s ⊗ₘ 𝟙 N) ≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫
            (M.tensorUnderlyingIso N).symm).inv) U t =
      Scheme.Modules.Hom.app
        ((TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫
          (M.tensorUnderlyingIso N).symm).inv) U
        (Scheme.Modules.Hom.app (M.unitHomEquiv.symm s ⊗ₘ 𝟙 N) U
          (Scheme.Modules.Hom.app (λ_ N).inv U t)) :=
    (AlgebraicGeometry.Scheme.Modules.Hom.comp_val_app_apply
      ((λ_ N).inv ≫ (M.unitHomEquiv.symm s ⊗ₘ 𝟙 N))
      ((TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫
        (M.tensorUnderlyingIso N).symm).inv) U t).trans
      (congrArg (fun y : Γ(M ⊗ N, U) ↦ Scheme.Modules.Hom.app
          ((TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫
            (M.tensorUnderlyingIso N).symm).inv) U y)
        (AlgebraicGeometry.Scheme.Modules.Hom.comp_val_app_apply (λ_ N).inv
          (M.unitHomEquiv.symm s ⊗ₘ 𝟙 N) U t))
  rw [hcomp, hA, hB, hC]
  exact hD.trans hRHS.symm

end HodgeAtoms
