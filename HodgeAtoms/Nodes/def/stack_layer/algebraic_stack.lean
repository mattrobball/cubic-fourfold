module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas

/-! # Algebraic stacks

An algebraic (Artin) stack over all schemes of a universe `u`: a stack in groupoids for the fppf
topology (TauCeti's `StackInGroupoids`) every map to which from the stack of a scheme is
representable by algebraic spaces, and which has a smooth atlas (Stacks Project, Tag 026O, with
base `Spec ℤ`; the diagonal condition in the form of Tag 04XS). Name: TauCeti's planned
`IsAlgebraicStack`, in this project's namespace.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

open Stack in
/-- A stack in groupoids `X` over all schemes is an algebraic stack: every strong transformation
`h_U ⟶ X` from the stack of a scheme `U` is representable by algebraic spaces (equivalently, the
diagonal of `X` is), and `X` has a smooth atlas. -/
@[blueprint "def.stack_layer.algebraic_stack"]
structure IsAlgebraicStack (X : StackInGroupoids.{u}) : Prop where
  /-- Every map from the stack of a scheme is representable by algebraic spaces. -/
  diagonal : ∀ (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) X),
    IsRepresentableWith (fun _ _ _ => True) a
  /-- `X` has a smooth atlas. -/
  nonempty_smoothAtlas : Nonempty (SmoothAtlas X.toSchPseudofunctor)

end HodgeAtoms
