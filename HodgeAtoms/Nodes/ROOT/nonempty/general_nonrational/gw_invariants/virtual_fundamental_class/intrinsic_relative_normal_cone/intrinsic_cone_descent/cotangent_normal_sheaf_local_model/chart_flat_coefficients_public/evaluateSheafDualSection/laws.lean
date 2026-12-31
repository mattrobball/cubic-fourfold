module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api

/-!
# Laws of the evaluation of sections of the dual of a sheaf of modules
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {M M' : SheafOfModules.{w} (ringCatSheaf R)} {W : C}

/-- The value of the pullback of a dual section along a map `f` at a section `s` is the value of the dual
section at the image of `s` under `f`. -/
theorem evaluateSheafDualSection_pre (f : M' ⟶ M) (s : M'.val.obj (op W))
    (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M' W s
        (((pre f).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).val.app (op W) x) =
      evaluateSheafDualSection R M W (f.val.app (op W) s) x := by
  rw [evaluateSheafDualSection_eq, evaluateSheafDualSection_eq]
  exact congrArg (fun k => k.val.app (op (Over.mk (𝟙 W))) s)
    (SheafOfModules.ihomObjEquiv_pre_app_app M (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) f W x)

/-- Evaluation commutes with restriction. -/
theorem evaluateSheafDualSection_map {W' : C} (g : W' ⟶ W) (s : M.val.obj (op W))
    (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M W' (M.val.map g.op s) ((SheafOfModules.dual M).val.map g.op x) =
      (ringCatSheaf R).obj.map g.op (evaluateSheafDualSection R M W s x) := by
  refine (evaluateSheafDualSection_eq M W' (M.val.map g.op s)
    ((SheafOfModules.dual M).val.map g.op x)).trans ?_
  refine Eq.trans ?_ (congrArg ((ringCatSheaf R).obj.map g.op) (evaluateSheafDualSection_eq M W s x)).symm
  refine (SheafOfModules.ihomObjEquiv_map_app M (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) x g (𝟙 W')
    (M.val.map g.op s)).trans ?_
  have h := PresheafOfModules.naturality_apply
    (SheafOfModules.ihomObjEquiv M (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) W x).val
    (Over.homMk g (by simp) : Over.mk (𝟙 W' ≫ g) ⟶ Over.mk (𝟙 W)).op s
  exact h

/-- Evaluation is additive in the dual section. -/
theorem evaluateSheafDualSection_add (s : M.val.obj (op W))
    (x y : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M W s (x + y) =
      evaluateSheafDualSection R M W s x + evaluateSheafDualSection R M W s y := by
  rw [evaluateSheafDualSection_eq, evaluateSheafDualSection_eq, evaluateSheafDualSection_eq]
  exact SheafOfModules.ihomObjEquiv_add_app M (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) W x y (𝟙 W) s

/-- Evaluation is additive in the section of the module. -/
theorem evaluateSheafDualSection_add_left (s t : M.val.obj (op W))
    (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M W (s + t) x =
      evaluateSheafDualSection R M W s x + evaluateSheafDualSection R M W t x := by
  rw [evaluateSheafDualSection_eq, evaluateSheafDualSection_eq, evaluateSheafDualSection_eq]
  exact map_add ((SheafOfModules.ihomObjEquiv M (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) W x).val.app
    (op (Over.mk (𝟙 W)))).hom s t

/-- Evaluation is linear in the section of the module. -/
theorem evaluateSheafDualSection_smul_left (r : (ringCatSheaf R).obj.obj (op W)) (s : M.val.obj (op W))
    (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M W (r • s) x = r * evaluateSheafDualSection R M W s x := by
  rw [evaluateSheafDualSection_eq, evaluateSheafDualSection_eq]
  exact ((SheafOfModules.ihomObjEquiv M (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) W x).val.app
    (op (Over.mk (𝟙 W)))).hom.map_smul r s

/-- Evaluation is linear in the dual section. -/
theorem evaluateSheafDualSection_smul (r : (ringCatSheaf R).obj.obj (op W)) (s : M.val.obj (op W))
    (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M W s (r • x) = r * evaluateSheafDualSection R M W s x := by
  rw [evaluateSheafDualSection_eq, evaluateSheafDualSection_eq]
  refine (SheafOfModules.ihomObjEquiv_smul_app M (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) W r x (𝟙 W)
    s).trans ?_
  exact congrArg (fun q => q • (SheafOfModules.ihomObjEquiv M
    (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) W x).val.app (op (Over.mk (𝟙 W))) s)
    (congrArg (fun k => k r) ((ringCatSheaf R).obj.map_id (op W)))

/-- Two dual sections with the same values on all sections over all further objects are equal. -/
theorem evaluateSheafDualSection_ext (x y : (SheafOfModules.dual M).val.obj (op W))
    (h : ∀ (W' : C) (g : W' ⟶ W) (s : M.val.obj (op W')),
      evaluateSheafDualSection R M W' s ((SheafOfModules.dual M).val.map g.op x) =
        evaluateSheafDualSection R M W' s ((SheafOfModules.dual M).val.map g.op y)) : x = y := by
  let O := 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))
  apply (SheafOfModules.ihomObjEquiv M O W).injective
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  intro V
  ext s
  have hv (z : (SheafOfModules.dual M).val.obj (op W)) :
      evaluateSheafDualSection R M V.unop.left s ((SheafOfModules.dual M).val.map V.unop.hom.op z) =
        (SheafOfModules.ihomObjEquiv M O W z).val.app (op (Over.mk (𝟙 V.unop.left ≫ V.unop.hom))) s := by
    refine (evaluateSheafDualSection_eq M V.unop.left s
      ((SheafOfModules.dual M).val.map V.unop.hom.op z)).trans ?_
    exact SheafOfModules.ihomObjEquiv_map_app M O z V.unop.hom (𝟙 V.unop.left) s
  have h' := (hv x).symm.trans ((h V.unop.left V.unop.hom s).trans (hv y))
  have key : ∀ f : V.unop.left ⟶ W, f = V.unop.hom →
      (SheafOfModules.ihomObjEquiv M O W x).val.app (op (Over.mk f)) s =
        (SheafOfModules.ihomObjEquiv M O W y).val.app (op (Over.mk f)) s →
      (SheafOfModules.ihomObjEquiv M O W x).val.app (op (Over.mk V.unop.hom)) s =
        (SheafOfModules.ihomObjEquiv M O W y).val.app (op (Over.mk V.unop.hom)) s := by
    rintro _ rfl h₁
    exact h₁
  exact key _ (Category.id_comp _) h'

end HodgeAtoms.Stack
