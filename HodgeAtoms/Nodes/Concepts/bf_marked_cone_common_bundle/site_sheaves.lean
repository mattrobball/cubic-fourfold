module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_modules
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_reindex
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackOver S} (Z W : MarkedConeSlice X)

set_option quotPrecheck false
local notation "O(" Z ")" => (@StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T)) (MarkedConeSlice.site Z))
local notation "A(" Z ")" => SheafOfModules.{1} (ringCatSheaf O(Z))
local notation "b(" Z ")" =>
  (Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
    sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck))
local notation "RX(" X ")" => ringCatSheaf (commRingSheafUniverseLift.{1, 0, 0, 1}
    (StackBigFlatSite.structureSheaf (StackOver.X X).toSchPseudofunctor (StackOver.X X).isGroupoid))
local notation "P(" X ", " Z ", " h ")" => (SheafOfModules.pushforward.{1}
    (F := b(Z)) (R := ringCatSheaf O(Z)) (S := RX(X)) ⟨eqToHom h⟩)

local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing along the marked equivalence preserves the entire sheaf
category, by restriction to the common site of represented points. -/
theorem markedSiteSheaves (R : C(W) ⥤ C(Z)) [R.IsContinuous J(W) J(Z)]
    (i : b(W) ⋙ R ≅ b(Z)) :
    (R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence := by
  have hz : (Pseudofunctor.CoGrothendieck.map Z.e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence Z.e.inv (fun a => by
      rw [← Z.e.appEquivalence_inverse a]
      infer_instance)
  have hw : (Pseudofunctor.CoGrothendieck.map W.e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence W.e.inv (fun a => by
      rw [← W.e.appEquivalence_inverse a]
      infer_instance)
  have hdZ := pointsToBigFlat_isDenseSubsite Z.F Z.hF Z.site (X := X.X) Z.e.inv hz
  have hdW := pointsToBigFlat_isDenseSubsite W.F W.hF W.site (X := X.X) W.e.inv hw
  let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let P := b(Z).sheafPushforwardContinuous (Type 1) J J(Z)
  let Q := b(W).sheafPushforwardContinuous (Type 1) J J(W)
  let T := R.sheafPushforwardContinuous (Type 1) J(W) J(Z)
  let U := sheafToPresheaf J (Type 1)
  let k : P ⋙ U ≅ (T ⋙ Q) ⋙ U := CategoryTheory.Functor.isoWhiskerLeft
    (sheafToPresheaf J(Z) (Type 1))
    ((CategoryTheory.Functor.whiskeringLeft _ _ _).mapIso (NatIso.op i))
  let H := (CategoryTheory.Functor.whiskeringRight (Sheaf J(Z) (Type 1)) _ _).obj U
  let l : P ≅ T ⋙ Q := H.preimageIso k
  have : (T ⋙ Q).IsEquivalence := CategoryTheory.Functor.isEquivalence_of_iso l
  exact CategoryTheory.Functor.isEquivalence_of_comp_right T Q

end HodgeAtoms.Stack
