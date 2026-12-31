module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_functoriality
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_data

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option backward.isDefEq.respectTransparency false in
theorem scalarZeroSection_map (T : LocallyDiscrete Cᵒᵖ) {a b : X.obj T} (k : a ⟶ b) :
    ((scalarZeroSection L).app T).toFunctor.map k =
      letI := L.monoidal
      letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ} (f : c ⟶ d),
        (P.map f).toFunctor.Monoidal)
      Pseudofunctor.CoGrothendieck.Hom.mk (F := (ι X T.as.unop).op.toPseudofunctor.comp P)
        (X := ((scalarZeroSection L).app T).toFunctor.obj a)
        (Y := ((scalarZeroSection L).app T).toFunctor.obj b) k
        (Functor.LaxMonoidal.ε (P.map ((ι X T.as.unop).map k).op.toLoc).toFunctor) := by
  rfl

end HodgeAtoms.Stack
