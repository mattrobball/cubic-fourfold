module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Vanishing of a morphism of sheaves of modules on the values of local generators
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v₁ u₁

namespace HodgeAtoms

/-- Let `σ` generate `M` over `X`.  A morphism `g : M ⟶ Z` which kills the restrictions of the
generators along `d : W ⟶ X` vanishes on every object over `W`. -/
theorem app_eq_zero_of_generatingSections_of_hom {C : Type u₁} [Category.{v₁} C]
    [HasPullbacks C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M Z : SheafOfModules.{u} R} {X W : C} (σ : (M.over X).GeneratingSections) (g : M ⟶ Z)
    (d : W ⟶ X)
    (h : ∀ i, g.val.app (op W) ((σ.s i).val (op (Over.mk d))) = 0)
    {V : C} (e : V ⟶ W) (x : M.val.obj (op V)) : g.val.app (op V) x = 0 := by
  let a : R.over W ⟶
      ((Over.map d).sheafPushforwardContinuous RingCat.{u} (J.over W) (J.over X)).obj (R.over X) :=
    (Sheaf.pushforwardOverMapIso R d).inv
  let F := SheafOfModules.pushforward.{u} a
  have : (Over.map d).IsLeftAdjoint := (Over.mapPullbackAdj d).isLeftAdjoint
  have : F.IsLeftAdjoint := SheafOfModules.isLeftAdjoint_pushforward_of_isIso a
  let gX := (SheafOfModules.overFunctor R X).map g
  have hj : ∀ i, F.map (SheafOfModules.ιFree i ≫ σ.π ≫ gX) = 0 := by
    intro i
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Y
    let Y' : Over X := (Over.map d).obj Y.unop
    let t := SheafOfModules.ιFree i ≫ σ.π ≫ gX
    let one : (SheafOfModules.unit (R.over X)).val.obj (op Y') :=
      (1 : (R.over X).obj.obj (op Y'))
    have h1 : t.val.app (op Y') one = 0 := by
      have ht : (M.over X).unitHomEquiv (SheafOfModules.ιFree i ≫ σ.π) = σ.s i := by
        change (M.over X).freeHomEquiv σ.π i = σ.s i
        rw [SheafOfModules.GeneratingSections.π, Equiv.apply_symm_apply]
      have h2 : (SheafOfModules.ιFree i ≫ σ.π).val.app (op Y') one = (σ.s i).val (op Y') := by
        rw [← ht]
        rfl
      change gX.val.app (op Y') ((SheafOfModules.ιFree i ≫ σ.π).val.app (op Y') one) = 0
      rw [h2]
      have hs := (σ.s i).property
        (Over.homMk Y.unop.hom : Y' ⟶ Over.mk d).op
      change g.val.app (op Y.unop.left) ((σ.s i).val (op Y')) = 0
      rw [← hs]
      change g.val.app (op Y.unop.left)
        (M.val.map Y.unop.hom.op ((σ.s i).val (op (Over.mk d)))) = 0
      refine (PresheafOfModules.naturality_apply g.val Y.unop.hom.op _).trans ?_
      exact (congrArg (Z.val.map Y.unop.hom.op) (h i)).trans (map_zero _)
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change t.val.app (op Y') r = 0
    let r' : (R.over X).obj.obj (op Y') := r
    have hr : r = r' • one := (mul_one r').symm
    rw [hr, map_smul, h1, smul_zero]
  have hπ : F.map (σ.π ≫ gX) = 0 := by
    have : PreservesColimitsOfSize.{u, u} F := inferInstance
    refine (isColimitOfPreserves F (SheafOfModules.isColimitFreeCofan (R := R.over X) σ.I)).hom_ext
      fun i => ?_
    exact (F.map_comp _ _).symm.trans ((hj i.as).trans comp_zero.symm)
  have hg : F.map gX = 0 := by
    have : Epi (F.map σ.π) := inferInstance
    rw [← cancel_epi (F.map σ.π), comp_zero, ← F.map_comp]
    exact hπ
  exact congrArg (fun φ => φ.val.app (op (Over.mk e)) x) hg

end HodgeAtoms
