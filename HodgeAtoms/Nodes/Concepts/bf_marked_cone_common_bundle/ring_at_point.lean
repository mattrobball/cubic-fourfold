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
/-- The ring comparison normalized on the common tests is normalized
on the total category of the slice as well. -/
theorem markedRingAtPoint
    (r : sliceExtension W.F ⟶ sliceExtension Z.F)
    (k : W.e.inv ≫ r ≅ Z.e.inv)
    (R : C(W) ⥤ C(Z)) (j : u(W) ⋙ R ≅ map r ⋙ u(Z))
    (a : R.op ⋙ O(Z).obj ≅ O(W).obj) :
    let l := (mapCompIso W.e.inv r).symm ≪≫ coGrothendieckMapIso k
    let i : b(W) ⋙ R ≅ b(Z) := CategoryTheory.Functor.isoWhiskerLeft (map W.e.inv) j ≪≫
      CategoryTheory.Functor.isoWhiskerRight l u(Z)
    (∀ x, a.hom.app (b(W).op.obj x) =
        O(Z).obj.map (i.inv.app x.unop).op ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          ((pointsToBigFlat_ring_eq Z.F Z.hF Z.site (X := X.X) Z.e.inv).trans
          (pointsToBigFlat_ring_eq W.F W.hF W.site (X := X.X) W.e.inv).symm) x)) →
    ∀ y, ∃ h : O(Z).obj.obj (op ((map r ⋙ u(Z)).obj y)) =
        O(W).obj.obj (op (u(W).obj y)),
      O(Z).obj.map (j.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h := by
  intro l i ha
  let P := (map r ⋙ u(Z)).op ⋙ O(Z).obj
  let Q := u(W).op ⋙ O(W).obj
  let t : P ⟶ Q := CategoryTheory.Functor.whiskerRight (NatIso.op j).hom O(Z).obj ≫
    CategoryTheory.Functor.whiskerLeft u(W).op a.hom
  have h : P = Q := by
    change (map r).op ⋙ (u(Z).op ⋙ O(Z).obj) = u(W).op ⋙ O(W).obj
    rw [markedSliceRing Z.F Z.hF Z.site, markedSliceRing W.F W.hF W.site]
    rfl
  have hm : (map W.e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence W.e.inv (fun x => by
      rw [← W.e.appEquivalence_inverse x]
      infer_instance)
  have ht : t = eqToHom h := by
    apply ((CategoryTheory.Functor.whiskeringLeft _ _ CommRingCat.{1}).obj
      (map W.e.inv).op).map_injective
    ext x : 2
    let y := (map W.e.inv).obj x.unop
    have hb : (l.hom.app x.unop).base = 𝟙 x.unop.base := by
      change ((mapCompIso W.e.inv r).inv.app x.unop).base ≫
        ((coGrothendieckMapIso k).hom.app x.unop).base = _
      rw [coGrothendieckMapIso_hom_app]
      exact Category.id_comp _
    obtain ⟨q,hq⟩ := markedVerticalRing Z.F Z.hF Z.site (l.hom.app x.unop) rfl hb
    have he : O(Z).obj.map (i.hom.app x.unop).op ≫ a.hom.app (b(W).op.obj x) =
        eqToHom (CategoryTheory.Functor.congr_obj
          ((pointsToBigFlat_ring_eq Z.F Z.hF Z.site (X := X.X) Z.e.inv).trans
          (pointsToBigFlat_ring_eq W.F W.hF W.site (X := X.X) W.e.inv).symm) x) := by
      rw [ha, ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp,
        i.inv_hom_id_app, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
    change O(Z).obj.map (j.hom.app y ≫ u(Z).map (l.hom.app x.unop)).op ≫ _ = _ at he
    rw [op_comp, CategoryTheory.Functor.map_comp, Category.assoc] at he
    change O(Z).obj.map (u(Z).map (l.hom.app x.unop)).op = eqToHom q at hq
    rw [hq] at he
    change t.app (op y) = (eqToHom h).app (op y)
    rw [eqToHom_app, ← cancel_epi (eqToHom q), eqToHom_trans]
    exact he
  intro y
  exact ⟨CategoryTheory.Functor.congr_obj h (op y),
    (NatTrans.congr_app ht (op y)).trans (eqToHom_app h (op y))⟩

end HodgeAtoms.Stack
