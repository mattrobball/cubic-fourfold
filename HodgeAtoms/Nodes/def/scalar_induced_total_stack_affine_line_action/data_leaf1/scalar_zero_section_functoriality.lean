module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_data
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_id_law
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_comp_law

@[expose] public noncomputable section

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
  {O : Sheaf J CommRingCat.{w}}
  (L : StructureSheafLinearPicardStack J O P)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_zero_section_functoriality"]
theorem scalarZeroMap_functorial (T : C) :
    (∀ x, scalarZeroMap L T (𝟙 x) = 𝟙 (scalarZeroObj L T x)) ∧
    (∀ {x y z} (k : x ⟶ y) (l : y ⟶ z),
      scalarZeroMap L T (k ≫ l) = scalarZeroMap L T k ≫ scalarZeroMap L T l) :=
  ⟨scalarZeroIdLaw L T, scalarZeroCompLaw L T⟩

set_option backward.isDefEq.respectTransparency false in
def scalarZeroApp {O : Sheaf J CommRingCat.{w}}
    (L : StructureSheafLinearPicardStack J O P) (T : C) :
    X.obj ⟨op T⟩ ⥤ (totalStack P).obj ⟨op T⟩ where
  obj := scalarZeroObj L T
  map := scalarZeroMap L T
  map_id := (scalarZeroMap_functorial L T).1
  map_comp := (scalarZeroMap_functorial L T).2

set_option backward.isDefEq.respectTransparency false in
/-- The unit comparison of the strong monoidal restriction along the canonical
cartesian lift identifies the zero-section object of `f^* x` with the
restriction of the zero-section object of `x`. -/
def scalarZeroRestrictionApp {O : Sheaf J CommRingCat.{w}}
    (L : StructureSheafLinearPicardStack J O P) {T T' : C} (f : T' ⟶ T)
    (x : X.obj ⟨op T⟩) :
    ((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').obj x ≅
      (scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).obj x :=
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ} (f : c ⟶ d),
    (P.map f).toFunctor.Monoidal)
  (ι ((ι X T').op.toPseudofunctor.comp P) ((X.map f.op.toLoc).toFunctor.obj x)).mapIso
    (Functor.Monoidal.εIso (P.map (cartesianLift (F := X) x f).op.toLoc).toFunctor)

end HodgeAtoms.Stack
