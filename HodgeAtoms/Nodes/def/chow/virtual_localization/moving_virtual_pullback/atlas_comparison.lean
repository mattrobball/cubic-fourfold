module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label

/-! # The atlas of an action quotient and the marked map -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

attribute [local irreducible] stackActionQuotientSlicePresentation

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the atlas of an action quotient with the marked map into its presentation,
over the identity of the bases. -/
theorem atlas_marked_comparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val) :
    ∃ d : Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap G F A).left ⋙
          sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1 ≅
        sliceExtensionTotalComparison F.val ⋙ Pseudofunctor.CoGrothendieck.map
          (stackActionQuotient_unit_marked_exists G F A).choose,
      ∀ z, (∃ h, (d.hom.app z).base = eqToHom h) ∧ ∃ h, (d.inv.app z).base = eqToHom h := by
  have hP := stackActionQuotient_isStack G F A (stackActionQuotientSlicePresentation G F A).1
    (stackActionQuotientSlicePresentation G F A).2.val
    (stackActionQuotientSlicePresentation G F A).2.property
  exact (StackOver.ofSlice_map_exists F.property.1 hP.1 F.property.2 hP.2
    (stackActionQuotient_unit_marked_exists G F A).choose).choose_spec.elim
    fun d hd => ⟨d, fun z => vertical_iso_base (d.app z) (hd z)⟩

end HodgeAtoms.Stack
