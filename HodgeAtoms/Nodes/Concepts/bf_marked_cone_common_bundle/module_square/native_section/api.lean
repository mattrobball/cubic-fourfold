module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_sections

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_value
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_membership
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_orbit
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_cell_reverse
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.pair_orbit
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.square_evaluation

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.over_modules
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_tests
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.scalar_pullback
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_base_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_normalized
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.class_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.normalized_pasting
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.mate_open
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.endpoint_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.normalized_projection
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.conormal_class
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_point_transport
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_ringed
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.open_test_pair
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_descent
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_immersion
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindex.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual.compatibility
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.iso_mate.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.conormal_sections.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.open_model.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.restriction_adj.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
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
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

local notation "chartOf(" Z "," p ")" =>
  RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) ((MarkedConeSlice.e Z).hom ≫ (p).left)
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))
open CategoryTheory.Sheaf CategoryTheory.Limits HodgeAtoms.SchemeEtaleZariski
attribute [local irreducible] modulePullback ringedToposTotalLeftPullback modulePullbackDirectImageAdjunction
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option synthInstance.maxSize 512

/-- Read a section of the Zariski realization at its corresponding slice object. -/
noncomputable abbrev markedChartOpenValue {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    {U : Scheme.{0}} (l : (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l) :
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,e⟩
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opens := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    ∀ (M : SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V)))
      (O : U.Opens), (schemeEtaleZariskiModulePresheaf U ((normalChartSliceModules hY V).obj M)).obj (op O) →
      M.val.obj (op ((sliceChartFunctor hY V).obj (opens.obj O))) :=
  fun _ _ v => v

seal structureSheafCommRing StackBigFlatSite.structureSheafAsSmall RingedToposMorphism.ringedInverseDirectAdjunction in
theorem markedNativeSectionWitness (Z : MarkedConeSlice X) :
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l)
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left),
    let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let E := normalSheafChartEtaleObject c
    let q : C(Z) := ((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj E
    let hq : (AsSmall.down.obj q).base.left = U :=
      (E.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let R₁ := structureSheafCommRing (sl(Z)).X.toSchPseudofunctor
    let X₁ : AlgebraicSpaceEtaleObject (sl(Z)).X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,e⟩
    let S₁ := R₁.over X₁
    let T₁ := ringF(Z).over q
    let J₁ := (etaleTopology (sl(Z)).X.toSchPseudofunctor).over X₁
    let K₁ := J(Z).over q
    let A₁ := flatSlice_vectorModuleRealization Z.F Z.site q
    let L := m.conormal
    let F₁ : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf T₁) := hq ▸ A₁.choose_spec.choose
    let M₁ := F₁.obj L
    ∀ (r₁ : RingedToposMorphism R₁ S₁) (l₁ : RingedToposMorphism ringF(Z) T₁)
      (er₁ : r₁.geometric.L ≅ (etaleTopology (sl(Z)).X.toSchPseudofunctor).overPullback (Type 1) X₁)
      (el₁ : l₁.geometric.L ≅ J(Z).overPullback (Type 1) q)
      (w₁ : RingedToposMorphism S₁ T₁)
      (c₁ : RingedToposMorphism.Iso (r₁.comp w₁) (topos(Z).comp l₁)),
    let B₁ := (moduleDirectImage w₁).obj M₁
    let H₁ := normalChartSliceModules Z.hM.1 X₁
    let fixes₁ := isChartFlatModuleModel Z.F Z.hF Z.hStk Z.site Z.hM.1 c L topos(Z)
      (bigFlatToSmallEtaleRingedTopos_spec Z.F Z.hF Z.hStk Z.site Z.hM.1).choose r₁ l₁ w₁ c₁ er₁ el₁ hq M₁ rfl
    let P₀ := Over.post (X := q) (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget Z.F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q).base
    ∀ (u : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (H₁.obj B₁)), fixes₁ u →
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opens := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    ∀ (O : U.Opens) (v : L.obj.val.obj (op O)),
      let X := (sliceChartFunctor Z.hM.1 X₁).obj (opens.obj O)
      let x := markedChartOpenValue Z.hM.1 l e B₁ O (u.hom.app (op O) (ULift.up v))
      ∃ (Y : Over q) (rel : w₁.geometric.L.obj ((presheafToSheaf J₁ (Type 1)).obj (yoneda.obj X)) ≅
        (presheafToSheaf K₁ (Type 1)).obj (yoneda.obj Y))
        (o : IsOpenImmersion (P₀.obj Y).hom) (ho : HEq (P₀.obj Y).hom.opensRange O),
        let z := chartFlatModuleSection S₁ T₁ w₁ X Y rel M₁ x
        (A₁.choose_spec.choose_spec.2.choose.hom.app (hq.symm ▸ L)).app (op Y)
          ((eqToHom (congrArg (fun T => T.val.obj (op Y))
            (chartTransportModuleObj hq A₁.choose_spec.choose L))) z) =
            ULift.up (chartNativeFlatOpenSection hq (P₀.obj Y) L O o ho v) := by
  intro U P l e g s m o d c _ E q hq R₁ X₁ S₁ T₁ J₁ K₁ A₁ L F₁ M₁ r₁ l₁ er₁ el₁ w₁ c₁ B₁ H₁ fixes₁ P₀ u hu tr opens O v
  exact markedOpenSectionModel Z.F Z.hF Z.hStk Z.site Z.hM.1 c L topos(Z)
    (bigFlatToSmallEtaleRingedTopos_spec Z.F Z.hF Z.hStk Z.site Z.hM.1).choose
    r₁ l₁ w₁ c₁ er₁ el₁ hq M₁ rfl u hu O v
end HodgeAtoms.Stack
