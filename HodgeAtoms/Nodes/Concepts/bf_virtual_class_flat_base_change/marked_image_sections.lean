module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cone_data
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_point_image
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.closed_substack_covering
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_covering
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.module_homology_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.picard_ambient_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.target_projection.api

public section

set_option cleanup.letToHave false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "ob(" Z "," h "," E ")" => (dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).obj
  (DerivedCategory.Q.obj (RelativePerfectObstructionTheory.resolution E))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "cot(" A "," h "," g ")" => (RelativeDmCotangentPresentation.cotangentObject (h).1 (g).1 A)

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option backward.isDefEq.respectTransparency false in
/-- A section of a term of a marked two-term complex representing the obstruction dual gives a class in degree one. This
class lies in the marked image exactly when it does so flat locally. -/
theorem markedImageLocalOnSections {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (Z : MarkedConeSlice X) (P) (hP : IsMarkedImage hX hB p E Z P)
    {M : StackFiniteLocallyFreeModule X.X} {r : ℕ}
    (d : MarkedDoubleChart Z M r dualF(Z,hX,E))
    (x : X.X.toSchPseudofunctor.CoGrothendieck) (s : M.carrier.val.obj (op x)) :
    P x (markedClassOfSection d x s) ↔
      markedLocally Z dualF(Z,hX,E) P x (markedClassOfSection d x s) := by
  constructor
  · intro h
    exact (markedLocally_iff Z _ P x _).mpr
      ⟨⊤, Scheme.fppfTopology.top_mem _, fun y f _ => ⟨x, f, _, h, rfl⟩⟩
  intro h
  obtain ⟨a, A, hr⟩ := hP.realizes
  let : ∀ V : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op V⟩) := fun V => Z.hF (op V)
  let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
  let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
  let Y := dualF(Z,hX,E)
  let O := U.mapDerivedCategory.obj Y
  let H := DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1
  let η := (U.mapDerivedCategoryCompHomologyFunctorIso 1).inv
  obtain ⟨-, -, -, -, -, -, -, -, -, Ecal, image, model, -, -, -, -, -, -, ⟨hm⟩, -, -, -, -, -, -, hT, ht⟩ :=
    markedConeData Z.F Z.hF Z.hStk Z.site hB.1 (Z.e.hom ≫ p.left) Z.hM.1 a A _ _ hr
  have hover : model.functor ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget Z.F ⋙ Over.forget _ ≅
        Pseudofunctor.CoGrothendieck.forget Ecal.toSchPseudofunctor :=
    CategoryTheory.Functor.isoWhiskerRight hm (Pseudofunctor.CoGrothendieck.forget Z.F ⋙ Over.forget _) ≪≫
      eqToIso ((congrArg (fun K => Pseudofunctor.CoGrothendieck.map image.p ⋙ K)
        (HodgeAtoms.sliceComparison_forget_test Z.F)).trans (Pseudofunctor.CoGrothendieck.map_comp_forget image.p))
  let T := fun (W : AsSmall.{1} Z.F.CoGrothendieck) (n : ((hOne(Z)).obj Y).val.obj (op W)) =>
    ∃ y : Ecal.toSchPseudofunctor.CoGrothendieck, image.subcone.objects.prop ⟨op y.base⟩ y.fiber ∧
      ∃ ρ : (model.functor.obj y).base ≅ W, picardPointClass O hT (model.functor.obj y) =
        (H.obj O).obj.map ρ.hom.op ((η.app Y).hom.app (op W) n)
  have stable : ∀ (W' W : AsSmall.{1} Z.F.CoGrothendieck) (g : W' ⟶ W) (n : ((hOne(Z)).obj Y).val.obj (op W)),
      T W n → T W' (((hOne(Z)).obj Y).val.presheaf.map g.op n) := fun W' W g n hn => by
    obtain ⟨y, hy, ρ, e⟩ := image.subcone.exists_pointClass_restrict Z.site rfl O hT model.functor hover g _ hn
    exact ⟨y, hy, ρ, e.trans (congrArg _ (moduleHomologyComparison_restrict U Y g n).symm)⟩
  obtain ⟨R, hR, hloc⟩ := (markedLocally_iff_covering Z Y P T stable ht x _).mp h
  have := d.ge
  have := d.le
  obtain ⟨z, hz⟩ := exists_picardPointClass_of_section U d.C
    ((d.C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) d.i hT ((pt(Z)).obj x)
      (d.s₁.hom.app (op x) (ULift.up s))
  obtain ⟨ρ, hρ⟩ := markedPicardValue O hT _ _ (model.functor.obj (model.functor.objPreimage z)) z
    (model.functor.objObjPreimageIso z) hz
  refine (ht x _).mpr ⟨model.functor.objPreimage z, ?_, ρ, ?_⟩
  · refine image.subcone.prop_of_covering Z.site rfl O hT model.functor hover _ R hR (fun W' g hg => ?_) _ ρ hρ
    obtain ⟨y, hy, ρ', e⟩ := hloc g hg
    refine ⟨y, hy, ρ', e.trans (congrArg _ ?_)⟩
    rw [markedClassOfSection_eq]
    exact moduleHomologyComparison_restrict U Y g _
  · rw [markedClassOfSection_eq]
    exact hρ

end HodgeAtoms.Stack
