module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

@[expose] public noncomputable section

open AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- A base-compatible morphism of stacks over `S` that is an equivalence on every fibre
groupoid transfers smoothness over `S` from its source to its target. -/
@[blueprint "smooth_over_fiberwise_equiv"]
theorem IsSmoothOver.ofFiberwiseEquiv {S : Scheme.{u}} {X Y : StackOver S}
    (e : StackOver.Hom X Y) (he : e.left.IsFiberwiseEquiv)
    (hX : IsSmoothOver X) : IsSmoothOver Y := by
  classical
  obtain ⟨A, hA⟩ := hX
  have he' : ∀ T : Scheme.{u},
      (e.left.app (.mk (Opposite.op T))).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he
  letI : ∀ a : CategoryTheory.LocallyDiscrete (Scheme.{u})ᵒᵖ,
      (e.left.app a).toFunctor.IsEquivalence := by
    intro a
    cases a with
    | mk b =>
      cases b with
      | op T => exact he' T
  let E : CategoryTheory.Bicategory.Equivalence X.X.toSchPseudofunctor Y.X.toSchPseudofunctor :=
    e.left.equivalenceOfIsEquivalence
  have hRepresentability :=
    HodgeAtoms.Stack.representability_for_artin_clauses_transport E A.U A.map
  let B : SmoothAtlas Y.X.toSchPseudofunctor :=
    { U := A.U
      map := A.map.vcomp e.left
      isSmooth := hRepresentability.2.1.mp A.isSmooth
      isSurjective := hRepresentability.2.2.mp A.isSurjective }
  refine ⟨B, ?_⟩
  have hstr :
      Y.str ((B.map.app (.mk (Opposite.op B.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (B.U ⟶ B.U)) from ⟨⟨𝟙 B.U⟩⟩)) =
      X.str ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) := by
    change Y.str ((e.left.app (.mk (Opposite.op A.U))).toFunctor.obj
      ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) = _
    exact e.str_app A.U
      ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
  simpa only [hstr] using hA

end HodgeAtoms
