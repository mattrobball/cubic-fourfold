module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_modules
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.big_flat_reindex
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_ring.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.site_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_at_point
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

local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))

open Pseudofunctor.CoGrothendieck

set_option backward.isDefEq.respectTransparency false in
/-- The reindexing induced by the two markings is an equivalence. Normalize its
ring map both on the common tests and on all slice points. -/
theorem markedSiteNormalized :
    let r := W.e.hom ≫ Z.e.inv
    ∃ (R : C(W) ⥤ C(Z)) (j : u(W) ⋙ R ≅ map r ⋙ u(Z))
      (i : b(W) ⋙ R ≅ b(Z))
      (a : R.op ⋙ O(Z).obj ≅ O(W).obj),
      (∀ y, ∃ h : O(Z).obj.obj (op ((map r ⋙ u(Z)).obj y)) =
          O(W).obj.obj (op (u(W).obj y)),
        O(Z).obj.map (j.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) ∧
      (∀ x, a.hom.app (b(W).op.obj x) =
        O(Z).obj.map (i.inv.app x.unop).op ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          ((pointsToBigFlat_ring_eq Z.F Z.hF Z.site (X := X.X) Z.e.inv).trans
          (pointsToBigFlat_ring_eq W.F W.hF W.site (X := X.X) W.e.inv).symm) x)) ∧
      R.IsEquivalence ∧ R.IsContinuous J(W) J(Z) ∧ R.IsCocontinuous J(W) J(Z) ∧
      (∀ x, (Over.post (X := x) R).IsEquivalence) ∧
      (∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x))) := by
  intro r
  obtain ⟨R,j,i,a,hi,ha,rest⟩ := markedSiteReindex Z W
  refine ⟨R,j,i,a,?_,ha,rest⟩
  have H := markedRingAtPoint Z W (W.e.hom ≫ Z.e.inv)
    ((α_ W.e.inv W.e.hom Z.e.inv).symm ≪≫
      Bicategory.whiskerRightIso W.e.counit Z.e.inv ≪≫ (λ_ Z.e.inv)) R j a
  dsimp only at H
  rw [← hi] at H
  exact H ha

end HodgeAtoms.Stack
