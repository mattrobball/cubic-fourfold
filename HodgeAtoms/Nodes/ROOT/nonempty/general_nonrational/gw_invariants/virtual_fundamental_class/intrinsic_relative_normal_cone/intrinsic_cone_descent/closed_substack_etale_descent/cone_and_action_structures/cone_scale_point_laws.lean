module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_scale_point_as_action
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.Functor
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped CommRingObj MonObj

namespace HodgeAtoms.Cones

universe u

open RepresentedCone

/-- Relative points satisfy the unit, zero, and multiplication laws for scaling. -/
@[blueprint "cone_scale_point_laws"]
theorem scalePointLaws {U T : Scheme.{u}} (C : Over U)
    (vertex : Over.mk (𝟙 U) ⟶ C)
    (scaling : ModObj ((AffineSpace PUnit.{u + 1} U).asOver U) C)
    (scalingZero :
      lift (0 : C ⟶ (AffineSpace PUnit.{u + 1} U).asOver U) (𝟙 C) ≫ scaling.smul =
        Over.homMk C.hom (Category.comp_id _) ≫ vertex)
    (c : T ⟶ C.left) :
    scalePoint C scaling.smul T 1 c = c ∧
    scalePoint C scaling.smul T 0 c = (c ≫ C.hom) ≫ vertex.left ∧
    ∀ s t : Γ(T, ⊤), scalePoint C scaling.smul T (s * t) c =
      scalePoint C scaling.smul T s (scalePoint C scaling.smul T t c) := by
  let L := (AffineSpace PUnit.{u + 1} U).asOver U
  let : ModObj L C := scaling
  let P := Over.mk (c ≫ C.hom)
  let x : P ⟶ C := Over.homMk c rfl
  let e := AffineSpace.homAsOverRingEquiv (n := PUnit.{u + 1}) P
  refine ⟨?_, ?_, ?_⟩
  · change scalePoint C scaling.smul P.left 1 x.left = x.left
    calc
      _ = (e.symm 1 • x).left := scalePointAsAction C P 1 x
      _ = x.left := by rw [map_one, one_smul]
  · change scalePoint C scaling.smul P.left 0 x.left = (x.left ≫ C.hom) ≫ vertex.left
    calc
      _ = (e.symm 0 • x).left := scalePointAsAction C P 0 x
      _ = x.left ≫ C.hom ≫ vertex.left := by
        rw [map_zero]
        change (lift (0 : P ⟶ L) x ≫ scaling.smul).left = _
        simpa only [comp_lift_assoc, AddMonObj.comp_zero, Category.comp_id, Over.comp_left,
          Over.homMk_left] using
          congrArg (fun k : C ⟶ C => (x ≫ k).left) scalingZero
      _ = _ := (Category.assoc _ _ _).symm
  · intro s t
    let a : P ⟶ L := e.symm (fun _ => s)
    let b : P ⟶ L := e.symm (fun _ => t)
    let y : P ⟶ C := b • x
    have hab : e.symm (fun _ => s * t) = a * b :=
      e.symm.map_mul (fun _ => s) (fun _ => t)
    have hAction : (a * b) • x = a • y := mul_smul a b x
    change scalePoint C scaling.smul P.left (s * t) x.left =
      scalePoint C scaling.smul P.left s (scalePoint C scaling.smul P.left t x.left)
    calc
      _ = (e.symm (fun _ => s * t) • x).left := scalePointAsAction C P (s * t) x
      _ = (a • y).left := congrArg (fun k : P ⟶ C => k.left)
        ((congrArg (fun m : P ⟶ L => m • x) hab).trans hAction)
      _ = scalePoint C scaling.smul P.left s y.left := (scalePointAsAction C P s y).symm
      _ = _ := congrArg (scalePoint C scaling.smul P.left s) (scalePointAsAction C P t x).symm

end HodgeAtoms.Cones
