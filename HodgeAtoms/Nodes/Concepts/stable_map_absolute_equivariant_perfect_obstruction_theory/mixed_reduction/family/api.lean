module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.reflect
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.joint.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.charts
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.charts
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.natural.cartesian
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import all HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed
import all HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
import all HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.slice_data
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Over
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace Stack

/-- The forgetful map and prestable stack data over the base of the associated target. -/
theorem mixedFamilyForgetful {B : Scheme.{0}} (Y : Over B) (n : ℕ) :
    ∃ (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
      (_ : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
      (_ : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
      (_ : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
      (_ : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩)),
      ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B) := by
  let ζ := forgetfulMorphism Y.hom n ≫ familiesToMarkedLift n B
  refine ⟨unliftStrongTrans ζ, ?_, fun T => (universalPrestableCurve.{0} n).data.base_isGroupoid T.unop.left,
    ?_, fun T => (universalPrestableCurve.{0} n).data.isGroupoid T.unop.left, ?_⟩
  · have hη : ζ ≅ liftStrongTrans (unliftStrongTrans ζ) :=
      Pseudofunctor.StrongTrans.isoMk (liftUnliftStrongTransAppIso ζ)
        (fun f => liftUnliftStrongTransAppIso_naturality _ f)
    exact Bicategory.whiskerRightIso hη.symm (markedCurveStackLiftToFamilies n B) ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (familiesToMarkedLift_comp_marked n B) ≪≫
      Bicategory.rightUnitor _
  · haveI := markedCurveStack_isStack n
    show ((markedCurveStack.{0} n).over B).IsStack (Scheme.fppfTopology.over B)
    exact Pseudofunctor.isStack_over _ _ _
  · haveI := (universalPrestableCurve.{0} n).isStack
    show (((universalPrestableCurve.{0} n).data.curve).over B).IsStack (Scheme.fppfTopology.over B)
    exact Pseudofunctor.isStack_over _ _ _
end Stack

section
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The natural family with its Cartesian chart can be chosen at every stable index. -/
theorem relativeMixedStageGeometry (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.torsorObject.act
    let U := a.pair.torsorObject.E
    let N := StackOver.ofSlice M.stack.val M.stack.property.1 M.stack.property.2
    let w : (a.principalCover q).X.toSchPseudofunctor ⟶ (schemeStack U.left).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := U))
      ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Y cover →
    Smooth Y.hom ∧
    ∃ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd q a.classifying).left) ∧
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ ∧
      ∃ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension M.stack.val,
        IsTwoCartesian (A := (a.principalCover q).X) (B := N.X) (C := schemeStack U.left)
          (D := schemeStack S) p w N.toBase (schemeStackMap U.hom) ∧
        mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
          (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ := by
  intro M q U N w ha
  refine ⟨?_, ?_⟩
  · have ht := a.pair.torsorObject.isTorsor
    have hpb : IsPullback cover.left (SemiCartesianMonoidalCategory.fst U X.over).left Y.hom
        a.pair.torsorObject.π.left :=
      ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp ha).1.map (Over.forget S)
    have : MorphismProperty.DescendsAlong (@Smooth.{0})
        (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
      MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) hpb.flip
      ⟨⟨ht.isSurjective, ht.isFlat⟩, ht.locallyOfFinitePresentation⟩
      (inferInstanceAs (Smooth (pullback.fst U.hom X.over.hom)))
  · let a₀ : EdidinGrahamStablePair (K := ℂ) r 1 0 :=
      ⟨a.codim, by omega, a.pair, a.classifying, a.classifies⟩
    exact naturalMixedStableMap_exists_cartesian X T hT ρ n β a₀ Y cover ha

end
end HodgeAtoms
