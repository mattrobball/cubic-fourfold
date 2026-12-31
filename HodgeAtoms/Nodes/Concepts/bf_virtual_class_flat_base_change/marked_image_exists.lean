module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_slice_base
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.obstruction
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.gradingHypotheses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.realizes_obstruction_theory_cone_embedding_of_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding.model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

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
local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1
local notation "Jf(" Z ")" => (AsSmall.down : AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ _ (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z))
local notation "ab(" Z ")" => (SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) : (mods(Z)) ⥤ Sheaf Jf(Z) AddCommGrpCat.{1})

variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}

set_option backward.isDefEq.respectTransparency false in
/-- On every slice of `X` there is an image of the intrinsic normal cone in the obstruction dual of a perfect obstruction
theory. -/
theorem exists_isMarkedImage (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ} (hR : E.HasRanks r₁ r₀)
    (Z : MarkedConeSlice X) : ∃ P, IsMarkedImage hX hB p E Z P := by
  let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  obtain ⟨a⟩ := hB.1.nonempty_smoothAtlas
  let f : StackInGroupoids.Hom (sl(Z)).X B.X := Z.e.hom ≫ p.left
  let A : RelativeDmCotangentPresentation f := RelativeDmCotangentPresentation.ofSmoothAtlas Z.hM.1 hB.1 a
  obtain ⟨hbase, finiteX⟩ := Z.baseChange p hB.1
  obtain ⟨h0, hm1, hperf⟩ :=
    sliceModel_pulledObstructionArrow hX hB p E hR Z.hM Z.e Z.isFiberwiseEquiv (Z.toBase_eq p) A
  have R := realizesObstructionTheoryConeEmbedding_of_perfect.{0, 0} (Base := Spec (CommRingCat.of k)) B hB.1
    hB.2.1 (smoothAlgebraicStackOfDimension_isLocallyOfFiniteTypeStack hB) Z.F Z.hF Z.hStk Z.site
    f (eqToIso (Z.toBase_eq p)) hbase finiteX
    (dmToArtin_relativeConeEmbeddingCharts Z.hM.1 hB.1 f (fun T t => (hbase T t).2)) Z.hM.1 a A _ hperf _ h0 hm1
  obtain ⟨Ecal, image, model, -, -, -, hall⟩ := R.exists_model
  have hP : IsPicardStackOf ((ab(Z)).mapDerivedCategory.obj dualF(Z,hX,E))
      (dmStackDualPicard Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) ob(Z,hX,E)) :=
    isPicardStackOf_of_eq _ (dmStackDualPicard_eq Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) ob(Z,hX,E))
  exact ⟨_, ⟨⟨a, A, hall _ ⟨hP, fun _ _ => Iff.rfl⟩⟩⟩⟩

end HodgeAtoms.Stack
