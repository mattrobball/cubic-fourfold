module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.obstructionConeEmbeddingData
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.obstructionConeEmbeddingData
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import Mathlib.Analysis.Complex.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- The total comparison for extension from a slice preserves the underlying scheme. -/
theorem sliceComparison_forget_test {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1}) :
    sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget (sliceExtension F) := by
  symm
  refine CategoryTheory.Functor.ext (fun x : (sliceExtension F).CoGrothendieck => x.fiber.2.symm) ?_
  intro x y f
  exact (HodgeAtoms.sliceExtensionTotalComparison_map_base_left F f).symm

/-- The chosen algebraic target equivalence has an underlying projection to the
original stack, and its comparison preserves test schemes up to isomorphism. -/
theorem obstructionTargetComparison_over {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E) :
    let Y := obstructionTargetEcal F hF hStk site hX E hE
    let P := dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E
    ∃ (w : Y.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck)
      (π : StackInGroupoids.Hom Y (StackOver.ofSlice F hF hStk).X),
      w.functor = sliceExtensionTotalComparison (obstructionTargetG F hF hStk site hX E hE) ⋙
        (obstructionTargetModel F hF hStk site hX E hE).functor ∧
      Nonempty (w.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F) ∧
      Nonempty (w.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base ≅
        Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor) := by
  intro Y P
  let G := obstructionTargetG F hF hStk site hX E hE
  let V := obstructionTargetModel F hF hStk site hX E hE
  let H := obstructionTargetAlgebraic F hF hStk site hX E hE
  let q : G ⟶ F := H.choose_spec.choose_spec.choose_spec.choose
  let e : V.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map q :=
    H.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.some
  obtain ⟨f, i, -⟩ := StackOver.ofSlice_map_exists
    (obstructionTargetHGroupoid F hF hStk site hX E hE) hF
    (obstructionTargetHStack F hF hStk site hX E hE) hStk q
  have := sliceExtensionTotalComparison_isEquivalence G
  let w := (sliceExtensionTotalComparison G).asEquivalence.trans V
  let j : w.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison F :=
    CategoryTheory.Functor.isoWhiskerLeft (sliceExtensionTotalComparison G) e ≪≫ i.symm
  refine ⟨w, f.left, rfl, ⟨j⟩, ⟨?_⟩⟩
  refine CategoryTheory.Functor.isoWhiskerRight j (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base) ≪≫ eqToIso ?_
  refine (congrArg (fun H => Pseudofunctor.CoGrothendieck.map f.left ⋙ H)
    (sliceComparison_forget_test F)).trans ?_
  exact Pseudofunctor.CoGrothendieck.map_comp_forget f.left

end HodgeAtoms
