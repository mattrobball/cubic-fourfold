module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.LinearAlgebra.Basis.Defs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeConstSheafification

/-!
# A sheaf of modules with a frame over an object is free over it

If finitely many sections of a sheaf of modules over an object `V` restrict to a basis of the
sections over every object above `V`, then the sheaf of modules is free over `V`.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u

/-- A linear map which sends a basis to a family of vectors whose linear combinations are unique
and exhaust the target is bijective. -/
theorem bijective_of_basis_of_combinations {A : Type u} [Ring A]
    {P Q : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] {I : Type u}
    [Fintype I] (g : P →ₗ[A] Q) (e : Module.Basis I A P) (t : I → Q) (ht : ∀ i, g (e i) = t i)
    (hb : Function.Bijective fun c : I → A => ∑ i, c i • t i) : Function.Bijective g := by
  have h : (fun c : I → A => ∑ i, c i • t i) = g ∘ e.equivFun.symm := by
    funext c
    simp only [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum, map_smul, ht]
  rw [h] at hb
  exact (Function.Bijective.of_comp_iff g e.equivFun.symm.bijective).1 hb

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- If finitely many sections `s` of `N` over `V` have, over every object above `V`, unique linear
combinations which exhaust the sections of `N`, then `N` is free over `V`. -/
theorem nonempty_over_iso_free_of_combinations (N : SheafOfModules.{u} R) (V : C) {I : Type u}
    [Fintype I] (s : I → N.val.obj (op V))
    (hs : ∀ (W : C) (a : W ⟶ V), Function.Bijective
      fun c : I → R.obj.obj (op W) => ∑ i, c i • (show N.val.obj (op W) from N.val.map a.op (s i))) :
    Nonempty (N.over V ≅ SheafOfModules.free I) := by
  let σ : I → (N.over V).sections := fun i =>
    PresheafOfModules.sectionsMk (fun W => N.val.map W.unop.hom.op (s i)) (by
      intro W W' g
      change N.val.map ((Over.forget V).map g.unop).op (N.val.map W.unop.hom.op (s i)) =
        N.val.map W'.unop.hom.op (s i)
      rw [← PresheafOfModules.map_comp_apply]
      exact N.val.congr_map_apply
        (by rw [← op_comp]; exact congrArg Quiver.Hom.op (Over.w g.unop)) _)
  have hbij : ∀ W, Function.Bijective ((Stacks.PresheafOfModules.freeConstDesc σ).app W) :=
    fun W => bijective_of_basis_of_combinations
      ((Stacks.PresheafOfModules.freeConstDesc σ).app W).hom
      (Stacks.PresheafOfModules.freeConstBasis I W)
      (fun i => N.val.map W.unop.hom.op (s i))
      (fun i => Stacks.PresheafOfModules.freeConstDesc_app_basis σ W i) (hs W.unop.left W.unop.hom)
  haveI := Stacks.SheafOfModules.isIso_freeHomEquiv_symm_of_isLocallyBijective
    (N := N.over V) σ
    (Presheaf.isLocallyInjective_of_injective _ _ fun W => (hbij W).1)
    (Presheaf.isLocallySurjective_of_surjective _ _ fun W => (hbij W).2)
  exact ⟨(asIso ((SheafOfModules.freeHomEquiv (N.over V)).symm σ)).symm⟩

end HodgeAtoms.Stack
