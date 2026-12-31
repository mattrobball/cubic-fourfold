module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped CommRingObj MonObj

namespace HodgeAtoms.Cones

universe u

open RepresentedCone

/-- The pointwise scaling formula agrees with the internal action on relative points. -/
@[blueprint "cone_scale_point_as_action"]
theorem scalePointAsAction {U : Scheme.{u}} (C : Over U)
    [scaling : ModObj ((AffineSpace PUnit.{u + 1} U).asOver U) C]
    (P : Over U) (s : Γ(P.left, ⊤)) (x : P ⟶ C) :
    scalePoint C scaling.smul P.left s x.left =
      ((AffineSpace.homAsOverRingEquiv (n := PUnit.{u + 1}) P).symm (fun _ => s) • x).left := by
  let P' := Over.mk (x.left ≫ C.hom)
  let i : P' ⟶ P := Over.homMk (U := P') (V := P) (𝟙 _) (by
    change (𝟙 P.left) ≫ P.hom = x.left ≫ C.hom
    rw [Category.id_comp, Over.w x])
  let x' : P' ⟶ C := Over.homMk (U := P') (V := C) x.left rfl
  let a := (AffineSpace.homAsOverEquiv (n := PUnit.{u + 1}) P).symm (fun _ => s)
  have ha : i ≫ a =
      (AffineSpace.homAsOverEquiv P').symm (fun _ => s) := by
    apply (AffineSpace.homAsOverEquiv _).injective
    funext j
    rw [AffineSpace.homAsOverEquiv_comp]
    simp only [a, Equiv.apply_symm_apply] <;> rfl
  have hx : i ≫ x = x' := by
    apply Over.OverMorphism.ext
    change (𝟙 _) ≫ x.left = x.left
    exact Category.id_comp _
  rw [AffineSpace.homAsOverRingEquiv_symm_apply]
  change (lift ((AffineSpace.homAsOverEquiv (n := PUnit.{u + 1}) P').symm
    (fun _ => s)) x' ≫ scaling.smul).left = (lift a x ≫ scaling.smul).left
  rw [← ha, ← hx, ← comp_lift_assoc]
  exact Category.id_comp _

end HodgeAtoms.Cones
