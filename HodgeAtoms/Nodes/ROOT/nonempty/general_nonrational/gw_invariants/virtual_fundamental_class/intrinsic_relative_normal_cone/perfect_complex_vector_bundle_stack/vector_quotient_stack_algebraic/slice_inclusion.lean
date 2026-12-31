module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u v w w'

/-- The canonical comparison of the slice fibres with their inclusions into the absolute
fibres, including its naturality cells. -/
@[blueprint "vector_quotient_canonical_slice_inclusion"]
def IsSliceInclusion {C : Type u} [Category.{v} C] {B : C}
    (Q : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{max v w, max u v w'})
    (i : Q ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension Q)) : Prop :=
  ∃ hi : ∀ U : Over B, (i.app ⟨op U⟩).toFunctor =
      inclFibre (F := Q) U.left U.hom,
    ∀ {S S' : C} {c : S ⟶ B} {c' : S' ⟶ B}
        (f : Over.mk c' ⟶ Over.mk c) (q : Q.obj ⟨op (Over.mk c)⟩),
      let r := (Q.map f.op.toLoc).toFunctor
      let rAbs := ((sliceExtension Q).map f.left.op.toLoc).toFunctor
      (i.naturality f.op.toLoc).hom.toNatTrans.app q =
        eqToHom (congrArg (fun F => F.obj (r.obj q)) (hi (Over.mk c'))) ≫
          (isoP f q).hom ≫
          rAbs.map (eqToHom (congrArg (fun F => F.obj q) (hi (Over.mk c)).symm))

end HodgeAtoms.Stack
