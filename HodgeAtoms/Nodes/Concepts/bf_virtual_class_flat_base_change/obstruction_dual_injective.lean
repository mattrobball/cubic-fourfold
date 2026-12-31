module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import TauCeti.CategoryTheory.Sites.EpiMono
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_slice_base
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.obstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_map_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_bound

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
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "Jf(" Z ")" => (AsSmall.down : AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ _ (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z))
local notation "ab(" Z ")" => (SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) : (mods(Z)) ⥤ Sheaf Jf(Z) AddCommGrpCat.{1})

variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}

set_option backward.isDefEq.respectTransparency false in
/-- The dual of the obstruction arrow of a perfect obstruction theory, pulled back to a slice of `X`, is injective on
sections of the first cohomology. -/
theorem obstructionDual_injective (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ} (hR : E.HasRanks r₁ r₀)
    (Z : MarkedConeSlice X) (A : RelativeDmCotangentPresentation (X := (sl(Z)).X) (S := B.X) (Z.e.hom ≫ p.left))
    (W : AsSmall.{1} Z.F.CoGrothendieck) :
    Function.Injective (((DerivedCategory.homologyFunctor (Sheaf Jf(Z) AddCommGrpCat.{1}) 1).map
      ((ab(Z)).mapDerivedCategory.map ((du(Z)).map
        ((dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1).map E.morphism ≫
          (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left (Z.e.hom ≫ p.left) Z.e.hom
            (𝟙 B.X.toSchPseudofunctor)
            (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
              (b := B.X.toSchPseudofunctor) (Z.e.hom ≫ p.left)).symm E.presentation A).val).op))).hom.app (op W)) := by
  obtain ⟨h0, hm1, hperf⟩ :=
    sliceModel_pulledObstructionArrow hX hB p E hR Z.hM Z.e Z.isFiberwiseEquiv (Z.toBase_eq p) A
  have : (A.cotangentObject Z.hM.1 hB.1).IsLE 0 := relativeDmCotangentDescentBound A Z.hM.1 hB.1
  have := (HodgeAtoms.dualPicardCriterionDualMapCohomology Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) _ hperf
    (A.cotangentObject Z.hM.1 hB.1) (fun i hi => (A.cotangentObject Z.hM.1 hB.1).isZero_of_isLE 0 i hi) _ h0 hm1).2
  exact CategoryTheory.Sheaf.injective_app_of_mono _ (op W)

end HodgeAtoms.Stack
