module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

@[blueprint "HodgeAtoms.Stack.totalStackZeroComparisonApp_hom"]
theorem totalStackZeroComparisonApp_hom (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T) :
    let c := (ι X T.as.unop).obj x
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := F.braided ⟨op c⟩
    (totalStackZeroComparisonApp LP LQ F T x).hom =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((Functor.Monoidal.εIso (F.toStrongTrans.app ⟨op c⟩).toFunctor).inv) := by
  let c := (ι X T.as.unop).obj x
  letI := LP.monoidal c
  letI := LQ.monoidal c
  letI := LP.symmetric c
  letI := LQ.symmetric c
  letI := F.braided ⟨op c⟩
  rfl

variable (K : PicardStackScalarCompatibility LP LQ F)

@[blueprint "HodgeAtoms.Stack.totalStackZeroComparison_val_component"]
theorem totalStackZeroComparison_val_component
    (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T) :
    ((totalStackZeroComparison LP LQ F K).val.hom.as.app T).toNatTrans.app x =
      (totalStackZeroComparisonApp LP LQ F T x).hom := by
  let c := (ι X T.as.unop).obj x
  letI := LP.monoidal c
  letI := LQ.monoidal c
  letI := LP.symmetric c
  letI := LQ.symmetric c
  letI := F.braided ⟨op c⟩
  rfl

end HodgeAtoms.Stack
