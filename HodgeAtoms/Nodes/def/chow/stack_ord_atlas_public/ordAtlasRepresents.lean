module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u


open Classical in
/-- A fraction on the reduced support represents the chart pullback when its values
on the generic fields through the stalk agree with the values used by the chart order. -/
noncomputable def ordAtlasRepresents {X : StackInGroupoids.{u}} {ξ : StackPoints X}
    {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
    (f : functionField X ξ) (z : reducedClosedSubscheme (ordAtlasSupport ξ p))
    (r : nonZeroDivisors ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z) ×
      nonZeroDivisors ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z)) : Prop :=
  let V := reducedClosedSubscheme (ordAtlasSupport ξ p)
  let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ p)
  ∀ (y : V) (w : cycleComponent V y),
    closure {y} ∈ irreducibleComponents V →
    let C := cycleComponent V y
    let K := C.functionField
    let t := (p.app (.mk (op (Spec K)))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec K ⟶ U)) from
        ⟨⟨C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y ≫ i⟩⟩)
    let v : K :=
      if StackPoints.ofScheme p (i y) = ξ then
        if h : IsReduced (Spec K) ∧ ∀ a : Spec K, StackPoints.ofObj t a = ξ then
          (Scheme.ΓSpecIso K).hom (f.1 ⟨⟨Spec K, t⟩, h⟩)
        else 0
      else 1
    let g := (algebraMap (C.presheaf.stalk w) K).comp
      ((cycleComponentι V y).stalkMap w).hom
    ∀ h : cycleComponentι V y w = z,
      g (h.symm ▸ r.1.val) = v * g (h.symm ▸ r.2.val)





end HodgeAtoms.Stack
