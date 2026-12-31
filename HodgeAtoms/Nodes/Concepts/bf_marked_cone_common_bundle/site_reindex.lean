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
/-- The reindexing induced by the two markings is an equivalence. Normalize its
ring map by restriction to the common test category. -/
theorem markedSiteReindex :
    let r := W.e.hom ≫ Z.e.inv
    ∃ (R : C(W) ⥤ C(Z)) (j : u(W) ⋙ R ≅ map r ⋙ u(Z))
      (i : b(W) ⋙ R ≅ b(Z))
      (a : R.op ⋙ O(Z).obj ≅ O(W).obj),
      (i = CategoryTheory.Functor.isoWhiskerLeft (map W.e.inv) j ≪≫
        CategoryTheory.Functor.isoWhiskerRight
          ((mapCompIso W.e.inv r).symm ≪≫ coGrothendieckMapIso
            ((α_ W.e.inv W.e.hom Z.e.inv).symm ≪≫
              Bicategory.whiskerRightIso W.e.counit Z.e.inv ≪≫ (λ_ Z.e.inv))) u(Z)) ∧
      (∀ x, a.hom.app (b(W).op.obj x) =
        O(Z).obj.map (i.inv.app x.unop).op ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          ((pointsToBigFlat_ring_eq Z.F Z.hF Z.site (X := X.X) Z.e.inv).trans
          (pointsToBigFlat_ring_eq W.F W.hF W.site (X := X.X) W.e.inv).symm) x)) ∧
      R.IsEquivalence ∧ R.IsContinuous J(W) J(Z) ∧ R.IsCocontinuous J(W) J(Z) ∧
      (∀ x, (Over.post (X := x) R).IsEquivalence) ∧
      (∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x))) := by
  intro r
  obtain ⟨R,⟨j⟩,_,ho,hd,hc,hcc⟩ := exists_bigFlatReindex Z.F W.F Z.hF W.hF Z.hStk W.hStk
    Z.site W.site r
  let k : W.e.inv ≫ r ≅ Z.e.inv :=
    (α_ W.e.inv W.e.hom Z.e.inv).symm ≪≫
      Bicategory.whiskerRightIso W.e.counit Z.e.inv ≪≫ (λ_ Z.e.inv)
  let i : b(W) ⋙ R ≅ b(Z) :=
    CategoryTheory.Functor.isoWhiskerLeft (map W.e.inv) j ≪≫
      CategoryTheory.Functor.isoWhiskerRight
        ((mapCompIso W.e.inv r).symm ≪≫ coGrothendieckMapIso k) u(Z)
  have hp (Y : MarkedConeSlice X) : b(Y).IsEquivalence :=
    pointsToBigFlat_isEquivalence Y.F (X := X.X) Y.e.inv
      (coGrothendieckMap_isEquivalence Y.e.inv (fun u => by
        rw [← Y.e.appEquivalence_inverse u]
        infer_instance))
  have hz := hp Z
  have hw := hp W
  have : (b(W) ⋙ R).IsEquivalence := CategoryTheory.Functor.isEquivalence_of_iso i.symm
  let D := (CategoryTheory.Functor.whiskeringLeft _ _ CommRingCat.{1}).obj b(W).op
  let e : D.obj (R.op ⋙ O(Z).obj) ≅ D.obj O(W).obj :=
    CategoryTheory.Functor.isoWhiskerRight (NatIso.op i.symm) O(Z).obj ≪≫
      eqToIso ((pointsToBigFlat_ring_eq Z.F Z.hF Z.site (X := X.X) Z.e.inv).trans
        (pointsToBigFlat_ring_eq W.F W.hF W.site (X := X.X) W.e.inv).symm)
  refine ⟨R,j,i,D.preimageIso e,rfl,?_,CategoryTheory.Functor.isEquivalence_of_comp_left b(W) R,
    hc,hcc,ho,hd⟩
  intro x
  have h : D.map (D.preimageIso e).hom = e.hom := by simp
  refine (NatTrans.congr_app h x).trans ?_
  simp only [e, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  rfl

end HodgeAtoms.Stack
