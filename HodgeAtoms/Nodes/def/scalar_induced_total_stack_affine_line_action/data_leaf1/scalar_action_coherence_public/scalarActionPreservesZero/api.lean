module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionPreservesZero
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionPreservesZero

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false in
/-- The forward map of `scalarActionPreservesZero` is the image of the monoidal
unit comparison `η` of the scalar functor. -/
theorem scalarActionPreservesZero_hom (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (x : X.obj T) :
    letI := L.monoidal ((ι X T.as.unop).obj x)
    letI := L.scalarMonoidal ((ι X T.as.unop).obj x) s
    (scalarActionPreservesZero L T s x).hom =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
        (Functor.OplaxMonoidal.η (L.scalar ((ι X T.as.unop).obj x) s)) := by
  rfl

end HodgeAtoms.Stack
