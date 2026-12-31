module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.local_on_points
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.target_projection.api

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1
local notation "Jf(" Z ")" => (AsSmall.down : AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ _ (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z))

variable {k : Type} [Field k] {X : StackOver (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency false in
/-- Let a condition on the sections over the points of `X` be the restriction of a condition on all sections over the
big flat site of a slice of `X` which is stable under restriction. A section satisfies it flat locally on points
exactly when it satisfies it after restriction to a covering of the site. -/
theorem markedLocally_iff_covering (Z : MarkedConeSlice X) (Y : DerivedCategory (mods(Z)))
    (R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x)) → Prop)
    (T : ∀ W : AsSmall.{1} Z.F.CoGrothendieck, ((hOne(Z)).obj Y).val.obj (op W) → Prop)
    (hT : ∀ (W' W : AsSmall.{1} Z.F.CoGrothendieck) (g : W' ⟶ W) (m : ((hOne(Z)).obj Y).val.obj (op W)),
      T W m → T W' (((hOne(Z)).obj Y).val.presheaf.map g.op m))
    (hR : ∀ x m, R x m ↔ T ((pt(Z)).obj x) m) (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x))) :
    markedLocally Z Y R x m ↔
      ∃ U ∈ Jf(Z) ((pt(Z)).obj x), ∀ ⦃W : AsSmall.{1} Z.F.CoGrothendieck⦄ (g : W ⟶ (pt(Z)).obj x), U g →
        T W (((hOne(Z)).obj Y).val.presheaf.map g.op m) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  have : (Pseudofunctor.CoGrothendieck.map Z.e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence Z.e.inv (fun a => by
      rw [← Z.e.appEquivalence_inverse a]
      infer_instance)
  have : (pt(Z)).IsEquivalence := pointsToBigFlat_isEquivalence Z.F (X := X.X) Z.e.inv (by infer_instance)
  have over : (pt(Z)) ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget Z.F ⋙ Over.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor :=
    (congrArg (fun H => Pseudofunctor.CoGrothendieck.map Z.e.inv ⋙ H)
      (HodgeAtoms.sliceComparison_forget_test Z.F)).trans (Pseudofunctor.CoGrothendieck.map_comp_forget Z.e.inv)
  exact (markedLocally_iff Z Y R x m).trans
    (local_on_points_iff Z.site (pt(Z)) (eqToIso over) ((hOne(Z)).obj Y).val.presheaf R T hT hR x m)

end HodgeAtoms.Stack
