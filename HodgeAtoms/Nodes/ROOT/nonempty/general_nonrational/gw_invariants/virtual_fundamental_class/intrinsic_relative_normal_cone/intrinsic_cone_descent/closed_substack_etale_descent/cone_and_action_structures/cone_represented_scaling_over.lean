module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_public.stackScaling
import Mathlib.CategoryTheory.Subobject.Lattice

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CartesianMonoidalCategory MonoidalCategory CategoricalPullback
open scoped CommRingObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

attribute [local instance] CategoryTheory.uliftCategory

open RepresentedCone

/-- The morphism induced by relative scaling lies over the base of the cone. -/
@[blueprint "cone_represented_scaling_over"]
theorem representedScalingOver {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
    (γ : (AffineSpace PUnit.{u + 1} U).asOver U ⊗ C ⟶ C) :
    Nonempty (stackScaling sU C γ ≫ HodgeAtoms.schemeStackMap C.hom ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S))
          (HodgeAtoms.schemeStackMap sU)) (HodgeAtoms.schemeStackMap C.hom) ≫
        HodgeAtoms.schemeStackMap C.hom) := by
  refine ⟨?_⟩
  refine Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk
    (schemePointNatIso (W := U) (T := T.as.unop) (fun x => ?_))) ?_
  · let c : T.as.unop ⟶ C.left := x.snd.down.as
    let s := x.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit)
    let a := (AffineSpace.homAsOverEquiv (n := PUnit.{u + 1})
      (Over.mk (c ≫ C.hom))).symm (fun _ => s)
    change (lift a (Over.homMk c rfl) ≫ γ).left ≫ C.hom = c ≫ C.hom
    exact Over.w (lift a (Over.homMk c rfl) ≫ γ)
  · intros
    apply Cat.Hom₂.ext
    ext1
    funext x
    exact Discrete.hom_eq

end HodgeAtoms.Cones
