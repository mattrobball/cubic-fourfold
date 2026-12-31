module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.hasStableMapForgettingGeometry.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_contracted_point_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_section_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_evaluation_at_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_restriction.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_contraction_atlas_unit
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.hasStableMapForgettingGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.stable_map_forgetting_selected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_map_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_projection_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_cone_components
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgettingCone_insert
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_atlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_coherent_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_square_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_etale_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_canonical_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_atlas_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_prescribed_cells.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_absolute_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.comparison_elim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.prestable_stack_contraction_over
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.with_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.extra_on_comparison
@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Bicategory TauCeti.Stack.twoFiberProduct
attribute [local irreducible] sliceExtensionTotalComparison sliceExtension actualStabilizationStableRange
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
  /-- For the stable-range pair with n target markings and n + 1 source markings, the
  first-marking contraction compares the actual stable-map obstruction morphisms over the
  intermediate universal prestable curve. The old and new relative theories use the absolute
  lifts of their respective canonical universal evaluation maps as target-lift predicates.
  The intermediate theory `E` is directedly the pullback of the old theory along
  `(g, π, e)` and the pullback of the new theory along `(𝟙, i, e')`, with the actual
  obstruction morphisms intertwining through the canonical cotangent comparisons. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.compatibility_given_geometry"]
theorem stableMapForgettingObstructionMorphismOfGeometry
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (hGeometry : hasStableMapForgettingGeometry Y n β hStable) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let S := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let abs := (Over.forget S).op.toPseudofunctor
    let M₀' := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let C₀ := (universalPrestableCurve.{0} n).over S
    let B₀' := prestableCurveStack (n + 1) S
    let stabilization := (actualStabilizationStableRange Y n β hStable).2.val
    let g : StackOver.Hom M' M := stabilization.2.1
    have compAssoc
        (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
        (G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1})
        (H : Cat.{0, 1} ⥤ᵖ Cat.{1, 1}) :
        (F.comp G).comp H = F.comp (G.comp H) := by
      simp only [Pseudofunctor.comp, Pseudofunctor.mk.injEq]
      constructor
      · rfl
      · constructor <;> apply heq_of_eq <;> funext <;> apply Iso.ext <;>
          simp [PrelaxFunctor.map₂Iso] <;> rfl
    stableMapUniversalSquareWith Y n β none (some (fun {B C} p π _ iU absU =>
      let isTargetLiftOld := fun h F =>
        IsUniversalStableMapTargetAbsoluteLift Y n β p π h F
      stableMapUniversalSquareWith Y (n + 1) β (some (fun {B' C'} p' π' =>
        let isTargetLiftNew := fun h F =>
          IsUniversalStableMapTargetAbsoluteLift Y (n + 1) β p' π' h F
        ∃ (old : @StableMapRelativePOTData Y.scheme (Spec (.of ℂ)) Y.structureMap _ ((n : ℤ) - 3)
              M B C (twoFibreProductStack p π) p π
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p π) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p π)
              (twoFibreProductComm.{0, 1} p π)
              (fun h F => isTargetLiftOld h F))
          (new : @StableMapRelativePOTData Y.scheme (Spec (.of ℂ)) Y.structureMap _
              (((n + 1 : ℕ) : ℤ) - 3) M' B' C' (twoFibreProductStack p' π') p' π'
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' π') (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' π')
              (twoFibreProductComm.{0, 1} p' π')
              (fun h F => isTargetLiftNew h F))
          (hC : SmoothAlgebraicStackOfDimension
              (⟨C, old.h⟩ : StackOver (Spec (.of ℂ))) ((n : ℤ) + 1 - 3))
          (d : StackOver.Hom M' ⟨C, old.h⟩)
          (i : StackOver.Hom (⟨C, old.h⟩ : StackOver (Spec (.of ℂ))) ⟨B', new.b⟩)
          (e : (g.left ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d.left ≫ π)
          (e' : ((𝟙 M'.X : StackInGroupoids.Hom M'.X M'.X) ≫ p' :
            M'.X.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ d.left ≫ i.left)
          (square : TwoCartesianSquare p π)
          (E : RelativePerfectObstructionTheory d.left new.hM hC.1)
          (hCurve : C.toSchPseudofunctor = sliceExtension C₀)
          (hNew : B'.toSchPseudofunctor = sliceExtension B₀'),
          let iModel : sliceExtension C₀ ⟶ sliceExtension B₀' :=
            eqToHom hCurve.symm ≫ i.left ≫ eqToHom hNew
          -- Compare the whole square cone, including e, with the selected slice stabilization.
          (∃ (inc : M₀' ⟶ abs.comp (sliceExtension M₀'))
            (k : M'.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct p π)
            (leftLeg : k ≫ TauCeti.Stack.twoFiberProduct.fst p π ≅ g.left)
            (rightLeg : k ≫ TauCeti.Stack.twoFiberProduct.snd p π ≅ d.left),
            IsSliceInclusion.{1, 0, 0, 1} M₀' inc ∧
            leftLeg.hom ▷ p ≫ e.hom =
              (α_ k (TauCeti.Stack.twoFiberProduct.fst p π) p).hom ≫
                k ◁ (twoFibreProductComm p π).hom ≫
                (α_ k (TauCeti.Stack.twoFiberProduct.snd p π) π).inv ≫ rightLeg.hom ▷ π ∧
            let left := liftStrongTrans.{1}
              (inc ≫ abs.whiskerLeft
                (eqToHom (degreeForgetfulMorphism_realization Y (n + 1) β).symm ≫ k))
            let right := stabilization.2.2.1 ≫ iU ≫ abs.whiskerLeft absU
            let reassoc := eqToHom (compAssoc abs (TauCeti.Stack.twoFiberProduct p π) catULift.{1})
            Nonempty (left ≫ reassoc ≅ right)) ∧
          -- The same étale leg used in e' is prestabilization on the entire slice.
          (∃ (iSlice : C₀ ⟶ B₀')
            (a : Pseudofunctor.CoGrothendieck.map iModel ⋙ sliceExtensionTotalComparison B₀' ≅
              sliceExtensionTotalComparison C₀ ⋙ Pseudofunctor.CoGrothendieck.map iSlice),
            (∀ x, (Pseudofunctor.CoGrothendieck.forget B₀').IsHomLift
              (𝟙 ((sliceExtensionTotalComparison C₀).obj x).base) (a.hom.app x)) ∧
            IsPrestableExtraMarkMorphism iSlice) ∧
          square.apex = M'.X.toSchPseudofunctor ∧
          HEq square.fst g.left ∧ HEq square.snd d.left ∧ HEq square.comm e ∧
          IsRepresentableWith (HoldsViaSome @Etale) i.left ∧
          old.pot.IsBaseChangeCompatible E g.left π e ∧
          new.pot.IsBaseChangeCompatible E (𝟙 M'.X) i.left e')))) := by
  refine stableMapUniversalSquareWith_extraOnComparison_of_imp ?_
    (stableMapForgettingWithContraction Y n β hStable hGeometry)
  intro B C p q h iU absU data _ _
  refine stableMapUniversalSquareWith_elimComparison data ?_
  intro B' C' p' q' _ _ _ H _
  obtain ⟨old,new,hC,d,i,e,e',square,E,hCurve,hNew,cone,leg,apex,l,r,c,hi,ho,hn,_⟩ := H
  exact ⟨old,new,hC,d,i,e,e',square,E,hCurve,hNew,cone,leg,apex,l,r,c,hi,ho,hn⟩

end HodgeAtoms.Stack
