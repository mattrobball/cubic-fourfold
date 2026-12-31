module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesClosedEmbedding

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Any linear map from scalar extension to the pullback stalk that has the pullback-unit
formula on local section germs is an isomorphism, with inverse carrying those germs to the
corresponding pure tensors. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.pullback_iso.exists.exterior_unit_is_iso.pullback_stalk.child2"]
theorem modulePullbackStalkTensorMapEquiv
    {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (x : X)
    : letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
        (f.stalkMap x).hom.toAlgebra
      letI : Module (Y.presheaf.stalk (f x)) (E.presheaf.stalk (f x)) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := Y.presheaf) E.val (f x)
      letI : Module (X.presheaf.stalk x)
          (((Scheme.Modules.pullback f).obj E).presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) ((Scheme.Modules.pullback f).obj E).val x
      ∀ (c : TensorProduct (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
          (E.presheaf.stalk (f x)) →ₗ[X.presheaf.stalk x]
          ((Scheme.Modules.pullback f).obj E).presheaf.stalk x),
        (∀ (U : Y.Opens) (hx : f x ∈ U) (s : E.val.obj (.op U)),
          c (TensorProduct.tmul (Y.presheaf.stalk (f x)) (1 : X.presheaf.stalk x)
              (E.presheaf.germ U (f x) hx s)) =
            ((Scheme.Modules.pullback f).obj E).presheaf.germ (f ⁻¹ᵁ U) x hx
              ((Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E) U) s)) →
          ∃ e : ((Scheme.Modules.pullback f).obj E).presheaf.stalk x
              ≃ₗ[X.presheaf.stalk x]
              TensorProduct (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
                (E.presheaf.stalk (f x)),
            e.symm.toLinearMap = c ∧
            ∀ (U : Y.Opens) (hx : f x ∈ U) (s : E.val.obj (.op U)),
              e (((Scheme.Modules.pullback f).obj E).presheaf.germ (f ⁻¹ᵁ U) x hx
                ((Scheme.Modules.Hom.app
                  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E) U) s)) =
              TensorProduct.tmul (Y.presheaf.stalk (f x)) (1 : X.presheaf.stalk x)
                  (E.presheaf.germ U (f x) hx s) := by
  intro c hc
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  letI : Module (Y.presheaf.stalk (f x)) (E.presheaf.stalk (f x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Y.presheaf) E.val (f x)
  letI : Module (X.presheaf.stalk x)
      (((Scheme.Modules.pullback f).obj E).presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) ((Scheme.Modules.pullback f).obj E).val x
  let fL := Scheme.Hom.toLRSHom f
  let iso := AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackModulesStalkIso fL x
  set_option backward.isDefEq.respectTransparency.types false in
  let e₀ : ((Scheme.Modules.pullback f).obj E).presheaf.stalk x
      ≃ₗ[X.presheaf.stalk x]
        TensorProduct (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
          (E.presheaf.stalk (f x)) :=
    LinearEquiv.ofBijective
      (ConcreteCategory.hom (C := ModuleCat (X.presheaf.stalk x)) (iso.hom.app E))
      (ConcreteCategory.bijective_of_isIso (iso.hom.app E))
  set_option backward.isDefEq.respectTransparency false in
  have h_formula (U : Y.Opens) (hx : f x ∈ U) (s : E.val.obj (.op U)) :
      e₀ (((Scheme.Modules.pullback f).obj E).presheaf.germ (f ⁻¹ᵁ U) x hx
        ((Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E) U) s)) =
        TensorProduct.tmul (Y.presheaf.stalk (f x)) (1 : X.presheaf.stalk x)
          (E.presheaf.germ U (f x) hx s) := by
    have h := AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackModulesStalkIso_hom_app_germ_unit
      fL E U x hx s
    rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at h
    convert h using 1 <;> rfl
  have h_inv (U : Y.Opens) (hx : f x ∈ U) (s : E.val.obj (.op U)) :
      e₀.symm (TensorProduct.tmul (Y.presheaf.stalk (f x)) (1 : X.presheaf.stalk x)
        (E.presheaf.germ U (f x) hx s)) =
        ((Scheme.Modules.pullback f).obj E).presheaf.germ (f ⁻¹ᵁ U) x hx
          ((Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E) U) s) := by
    rw [← h_formula U hx s]
    simp
  have h_eq : c = e₀.symm.toLinearMap := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a m =>
      obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq E.val.presheaf m
      calc
        c (a ⊗ₜ[Y.presheaf.stalk (f x)] E.presheaf.germ U (f x) hx s) =
            c (a • (1 ⊗ₜ[Y.presheaf.stalk (f x)]
              E.presheaf.germ U (f x) hx s)) := by
                congr 1 <;> simp [TensorProduct.smul_tmul', smul_eq_mul]
        _ = a • c (1 ⊗ₜ[Y.presheaf.stalk (f x)]
            E.presheaf.germ U (f x) hx s) := by rw [map_smul]
        _ = a • e₀.symm (1 ⊗ₜ[Y.presheaf.stalk (f x)]
            E.presheaf.germ U (f x) hx s) := by rw [hc U hx s, h_inv U hx s]
        _ = e₀.symm (a • (1 ⊗ₜ[Y.presheaf.stalk (f x)]
            E.presheaf.germ U (f x) hx s)) := by rw [map_smul]
        _ = e₀.symm (a ⊗ₜ[Y.presheaf.stalk (f x)]
            E.presheaf.germ U (f x) hx s) := by
                congr 1 <;> simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add u v hu hv => simp [hu, hv]
  refine ⟨e₀, ?_, ?_⟩
  · exact h_eq.symm
  · exact h_formula

end HodgeAtoms
