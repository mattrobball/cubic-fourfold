module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # Generic-point evaluation for stack rational functions

For a representative of a stack point over the function field of an integral scheme, evaluate
the rational function at that representative and identify global sections of the spectrum with
the function field.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Evaluation of stack rational functions at a generic-point representative of an integral
scheme. -/
@[blueprint "HodgeAtoms.Stack.genericPointEvaluation"]
noncomputable def genericPointEvaluation (X : StackInGroupoids.{u})
    (ξ : StackPoints X) (W : Scheme.{u}) [IsIntegral W]
    (p : StackInGroupoids.Hom (schemeStack W) X)
    (hξ : ∀ t : Spec W.functionField,
      StackPoints.ofObj
        ((p.app (.mk (op (Spec W.functionField)))).toFunctor.obj
          (show (schemeStack W).toSchPseudofunctor.obj (.mk (op (Spec W.functionField))) from
            ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩)) t = ξ) :
    functionField X ξ →+* W.functionField := by
  classical
  let a : {a : (T : Scheme.{u}) ×
      X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨Spec W.functionField,
      (p.app (.mk (op (Spec W.functionField)))).toFunctor.obj
        (show (schemeStack W).toSchPseudofunctor.obj (.mk (op (Spec W.functionField))) from
          ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩)⟩,
      inferInstance, hξ⟩
  exact (Scheme.ΓSpecIso W.functionField).hom.hom.comp
    ((Pi.evalRingHom _ a).comp (functionField X ξ).subtype)

end HodgeAtoms.Stack
