module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import Oka.Algebra.Category.ModuleCat.Sheaf.PullbackStalk

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The stalk map from scalar extension sends each pure tensor with scalar one to the
pullback-adjunction-unit image of the corresponding section germ. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.pullback_iso.exists.exterior_unit_is_iso.pullback_stalk.child1"]
theorem modulePullbackStalkTensorMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (x : X) :
    letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    letI : Module (Y.presheaf.stalk (f x)) (E.presheaf.stalk (f x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := Y.presheaf) E.val (f x)
    letI : Module (X.presheaf.stalk x)
        (((Scheme.Modules.pullback f).obj E).presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) ((Scheme.Modules.pullback f).obj E).val x
    ∃ c : TensorProduct (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
        (E.presheaf.stalk (f x)) →ₗ[X.presheaf.stalk x]
        ((Scheme.Modules.pullback f).obj E).presheaf.stalk x,
      ∀ (U : Y.Opens) (hx : f x ∈ U) (s : E.val.obj (.op U)),
        c (TensorProduct.tmul (Y.presheaf.stalk (f x)) (1 : X.presheaf.stalk x)
            (E.presheaf.germ U (f x) hx s)) =
          ((Scheme.Modules.pullback f).obj E).presheaf.germ (f ⁻¹ᵁ U) x hx
            ((Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E) U) s) := by
  classical
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  letI : Module (Y.presheaf.stalk (f x)) (E.presheaf.stalk (f x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Y.presheaf) E.val (f x)
  letI : Module (X.presheaf.stalk x)
      (((Scheme.Modules.pullback f).obj E).presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) ((Scheme.Modules.pullback f).obj E).val x
  let F := (Scheme.Modules.pullback f).obj E
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E
  -- The stalk functors on each side, at the sheaf level (modules over the structure sheaves).
  let stY := SheafOfModules.stalkFunctor (R := Y.presheaf) (hR := Y.ringCatSheaf.property) (f x)
  let h1 : stY.obj E ⟶ stY.obj ((Scheme.Modules.pushforward f).obj F) := stY.map η
  let h2 : (f.base _* F.presheaf).stalk (f x) ⟶ F.presheaf.stalk x :=
    TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base F.presheaf x
  -- The additive part of the candidate map.
  let L0 : E.presheaf.stalk (f x) →+ F.presheaf.stalk x :=
    { toFun := fun m ↦ h2 (h1 m)
      map_zero' := by erw [map_zero (ConcreteCategory.hom h1), map_zero (ConcreteCategory.hom h2)]
      map_add' := fun a b ↦ by erw [map_add (ConcreteCategory.hom h1), map_add (ConcreteCategory.hom h2)] }
  -- The value of `L0` on a germ.
  have L0_germ (U : Y.Opens) (hx : f x ∈ U) (s : E.val.obj (.op U)) :
      L0 (E.presheaf.germ U (f x) hx s) =
        F.presheaf.germ (f ⁻¹ᵁ U) x hx ((Scheme.Modules.Hom.app η U) s) := by
    have e1 : h1 (E.presheaf.germ U (f x) hx s) =
        TopCat.Presheaf.germ (((Scheme.Modules.pushforward f).obj F).presheaf) U (f x) hx
          ((Scheme.Modules.Hom.app η U) s) := by
      have h := PresheafOfModules.stalkFunctor_map_germ (f x) E.val
        ((Scheme.Modules.pushforward f).obj F).val η.val U hx s
      have h1' : h1 =
          (PresheafOfModules.stalkFunctor (R := Y.presheaf) (x := f x)).map η.val := rfl
      rw [h1']
      refine h.trans ?_
      rfl
    show h2 (h1 (E.presheaf.germ U (f x) hx s)) = _
    rw [e1]
    exact TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat f.base F.presheaf U x hx _
  -- The R-action on the target via the stalk map, and the tower it makes.
  let σ : Y.presheaf.stalk (f x) →+* X.presheaf.stalk x := (f.stalkMap x).hom
  letI : Module (Y.presheaf.stalk (f x)) ↑(F.presheaf.stalk x) := Module.compHom _ σ
  haveI : IsScalarTower (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) ↑(F.presheaf.stalk x) := by
    refine ⟨fun r s n ↦ ?_⟩
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact mul_smul _ _ _
  -- `L` is R-linear.
  have L_map_smul (r : Y.presheaf.stalk (f x)) (m : E.presheaf.stalk (f x)) :
      L0 (r • m) = r • L0 m := by
    obtain ⟨U, hxU, r', rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf r
    obtain ⟨V, hxV, m', rfl⟩ := TopCat.Presheaf.exists_germ_eq E.val.presheaf m
    have hxW : f x ∈ U ⊓ V := ⟨hxU, hxV⟩
    have hxW' : x ∈ f ⁻¹ᵁ (U ⊓ V) := hxW
    erw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (inf_le_left : U ⊓ V ≤ U))
          (f x) hxW r',
        ← TopCat.Presheaf.germ_res_apply E.val.presheaf (homOfLE (inf_le_right : U ⊓ V ≤ V))
          (f x) hxW m',
        ← PresheafOfModules.germ_smul E.val (f x) (U ⊓ V) hxW _ _]
    erw [L0_germ, L0_germ, Scheme.Modules.Hom.app_smul]
    erw [PresheafOfModules.germ_smul F.val x (f ⁻¹ᵁ (U ⊓ V)) hxW'
          (f.app (U ⊓ V) ((Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) r'))
          ((Scheme.Modules.Hom.app η (U ⊓ V))
            ((E.val.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) m')),
        ← Scheme.Hom.germ_stalkMap_apply f (U ⊓ V) x hxW
          ((Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) r')]
    rfl
  let L : E.presheaf.stalk (f x) →ₗ[Y.presheaf.stalk (f x)] F.presheaf.stalk x :=
    { toFun := L0, map_add' := L0.map_add', map_smul' := L_map_smul }
  -- The tower R < S < S for the X-stalk acting on itself.
  haveI : IsScalarTower (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) (X.presheaf.stalk x) := by
    refine ⟨fun r s₁ s₂ ↦ ?_⟩
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact mul_assoc _ _ _
  -- The X-stalk acts on the linear maps M →ₗ[R] N by scaling the output.
  let f' : X.presheaf.stalk x →ₗ[X.presheaf.stalk x]
      (E.presheaf.stalk (f x) →ₗ[Y.presheaf.stalk (f x)] F.presheaf.stalk x) :=
    { toFun := fun s ↦
        { toFun := fun m ↦ s • L m
          map_add' := fun a b ↦ by
            show s • L (a + b) = s • L a + s • L b
            rw [map_add]; exact smul_add s _ _
          map_smul' := fun r m ↦ by
            show s • L (r • m) = r • s • L m
            rw [LinearMap.map_smul]
            show s • σ r • L m = σ r • s • L m
            rw [smul_smul, smul_smul, mul_comm s (σ r)] }
      map_add' := fun s t ↦ by
        refine LinearMap.ext fun m ↦ ?_
        show (s + t) • L m = s • L m + t • L m
        rw [add_smul]
      map_smul' := fun t s ↦ by
        refine LinearMap.ext fun m ↦ ?_
        show (t • s) • L m = t • s • L m
        rw [smul_eq_mul, mul_smul] }
  refine ⟨TensorProduct.AlgebraTensorModule.lift f', fun U hx s ↦ ?_⟩
  erw [TensorProduct.AlgebraTensorModule.lift_tmul]
  show (1 : X.presheaf.stalk x) • L (E.presheaf.germ U (f x) hx s) = _
  rw [one_smul]
  exact L0_germ U hx s

end HodgeAtoms
