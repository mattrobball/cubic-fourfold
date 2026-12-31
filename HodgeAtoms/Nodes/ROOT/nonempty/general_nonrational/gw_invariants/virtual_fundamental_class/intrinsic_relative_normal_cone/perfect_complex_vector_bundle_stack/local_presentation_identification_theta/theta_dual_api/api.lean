module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.dual_frames_local
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.dual_frames_local

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

local instance sliceMonoidalCategoryApi (R : Sheaf J CommRingCat.{u}) (X : C) :
    MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.monoidalCategory (R.over X)

local instance sliceSymmetricCategoryApi (R : Sheaf J CommRingCat.{u}) (X : C) :
    SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.symmetricCategory (R.over X)

local instance sliceMonoidalClosedApi (R : Sheaf J CommRingCat.{u}) (X : C) :
    MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.monoidalClosed (R.over X)

/-- The slice pairing is the inverse tensor comparison, followed by restriction of the
pairing, followed by the unit comparison. -/
theorem overPairing_def
    (R : Sheaf J CommRingCat.{u})
    {E E' : SheafOfModules.{u} (ringCatSheaf R)}
    (P : E' ⊗ E ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    (X : C) :
    overPairing (R := R) P X =
      (E'.overTensorIso E X).inv ≫
        (SheafOfModules.overFunctor (ringCatSheaf R) X).map P ≫
        (SheafOfModules.overUnitIso (R := R) X).hom := by
  rfl

end HodgeAtoms.Stack
