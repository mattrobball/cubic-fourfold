module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import StacksFrontier.CategoryTheory.Sites.Modules.UnitComplexMapsOverAnObject

public section

open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {M : SheafOfModules.{w} (ringCatSheaf R)} {W : C}
  {I : Type*} [Fintype I]

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
set_option backward.isDefEq.respectTransparency false in
/-- A splitting on a slice gives a dual basis of the sections over its top object. -/
theorem regularSpecialization_sliceBasis
    (ι : I → (SheafOfModules.unit ((ringCatSheaf R).over W) ⟶ M.over W))
    (π : I → (M.over W ⟶ SheafOfModules.unit ((ringCatSheaf R).over W)))
    (h : ∑ i, π i ≫ ι i = 𝟙 _) (s : M.val.obj (op W)) :
    let V := op (Over.mk (𝟙 W))
    ∑ i, (show R.obj.obj (op W) from (π i).val.app V s) •
      (show M.val.obj (op W) from (ι i).val.app V (1 : R.obj.obj (op W))) = s := by
  intro V
  let l : (M.over W ⟶ M.over W) →+ M.val.obj (op W) :=
    AddMonoidHom.mk' (fun g => (g.val.app V).hom s) (fun _ _ => rfl)
  refine Eq.trans ?_ (show ∑ i, l (π i ≫ ι i) = s by rw [← map_sum, h]; rfl)
  refine Finset.sum_congr rfl fun i _ => ?_
  let r : R.obj.obj (op W) := (π i).val.app V s
  exact ((ι i).val.app V).hom.map_smul r (1 : R.obj.obj (op W)) |>.symm.trans
    (congrArg (fun x : R.obj.obj (op W) => (ι i).val.app V x) (mul_one r))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation identifies sections of the internal dual with linear forms
on sections whenever a finite splitting exists over the slice. -/
theorem regularSpecialization_sliceDual
    (ι : I → (SheafOfModules.unit ((ringCatSheaf R).over W) ⟶ M.over W))
    (π : I → (M.over W ⟶ SheafOfModules.unit ((ringCatSheaf R).over W)))
    (h : ∑ i, π i ≫ ι i = 𝟙 _) :
    ∃ e : (SheafOfModules.dual M).val.obj (op W) ≃ₗ[R.obj.obj (op W)]
        Module.Dual (R.obj.obj (op W)) (M.val.obj (op W)),
      ∀ x s, e x s = evaluateSheafDualSection R M W s x := by
  let l : (SheafOfModules.dual M).val.obj (op W) →ₗ[R.obj.obj (op W)]
      Module.Dual (R.obj.obj (op W)) (M.val.obj (op W)) :=
    { toFun := fun x =>
        { toFun := fun s => evaluateSheafDualSection R M W s x
          map_add' := fun s t => evaluateSheafDualSection_add_left s t x
          map_smul' := fun r s => evaluateSheafDualSection_smul_left r s x }
      map_add' := fun x y => LinearMap.ext fun s => evaluateSheafDualSection_add s x y
      map_smul' := fun r x => LinearMap.ext fun s => evaluateSheafDualSection_smul r s x }
  suffices Function.Bijective l from ⟨LinearEquiv.ofBijective l this, fun _ _ => rfl⟩
  let O := 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))
  let E := M.ihomObjEquiv O W
  let V := op (Over.mk (𝟙 W))
  have val (x) (s) : l x s = (E x).val.app V s := evaluateSheafDualSection_eq M W s x
  constructor
  · intro x y hxy
    apply E.injective
    have he : ∀ i, ι i ≫ E x = ι i ≫ E y := by
      intro i
      apply Stacks.SheafOfModules.unitHom_ext_over (ringCatSheaf R) (M := O) (U := W)
      let s : M.val.obj (op W) := (ι i).val.app V (1 : R.obj.obj (op W))
      exact (val x s).symm.trans ((DFunLike.congr_fun hxy s).trans (val y s))
    calc
      E x = (∑ i, π i ≫ ι i) ≫ E x := by rw [h, Category.id_comp]
      _ = (∑ i, π i ≫ ι i) ≫ E y := by simp only [Preadditive.sum_comp, Category.assoc, he]
      _ = E y := by rw [h, Category.id_comp]
  · intro f
    let t : I → (SheafOfModules.dual M).val.obj (op W) := fun i => E.symm (π i)
    let s : I → M.val.obj (op W) := fun i => (ι i).val.app V (1 : R.obj.obj (op W))
    have ht (i) (x) : l (t i) x = (π i).val.app V x := by
      exact (val (t i) x).trans (congrArg (fun g : M.over W ⟶ O.over W => g.val.app V x) (E.apply_symm_apply (π i)))
    refine ⟨∑ i, f (s i) • t i, LinearMap.ext fun x => ?_⟩
    rw [map_sum, LinearMap.sum_apply]
    conv_rhs => rw [← regularSpecialization_sliceBasis ι π h x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, ht, map_smul]
    exact mul_comm _ _

end HodgeAtoms.Stack
