module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.hasStableMapForgettingGeometry.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_contracted_point_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_section_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_evaluation_at_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_restriction.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_contraction_atlas_unit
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.canonical_with_contraction
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Bicategory TauCeti.Stack.twoFiberProduct
attribute [local irreducible] sliceExtensionTotalComparison sliceExtension actualStabilizationStableRange
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Retain the two changed universal curves and the contraction with
invertible bundle unit in the comparison of obstruction morphisms. -/
theorem stableMapForgettingWithContraction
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
      stableMapUniversalSquareWith Y (n + 1) β none (some (fun {B' C'} p' π' _ _ _ =>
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
          new.pot.IsBaseChangeCompatible E (𝟙 M'.X) i.left e' ∧
          ∃ (P Q : StackInGroupoids.{0})
            (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q)
            (k₀ : StackInGroupoids.Hom Q (twoFibreProductStack p π))
            (k₁ : StackInGroupoids.Hom P (twoFibreProductStack p' π'))
            (t₀ : StackInGroupoids.Hom Q M'.X) (t₁ : StackInGroupoids.Hom P M'.X)
            (ρ : StackInGroupoids.Hom P Q),
            Nonempty (TwoCartesianSquareAt (Y := Q.toSchPseudofunctor)
              (fst p π) g.left k₀ t₀) ∧
            Nonempty (TwoCartesianSquareAt (Y := P.toSchPseudofunctor)
              (fst p' π') (Pseudofunctor.StrongTrans.id M'.X.toSchPseudofunctor) k₁ t₁) ∧
            Nonempty Cell(P,M'.X; t₁,ρ.vcomp t₀) ∧
            Nonempty Cell(P,schemeStack Y.scheme; k₁.vcomp new.F,ρ.vcomp (k₀.vcomp old.F)) ∧
            ∀ (W : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor))),
              SheafOfModules.isFiniteLocallyFree
                (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) W →
              ∀ j : ℤ, IsIso ((derivedPullbackDirectImageAdjunction _ _
                (inducedEtaleRingedToposMorphism ρ hQ hP)).derivedAdj.unit.app
                  ((DerivedCategory.singleFunctor _ j).obj W)))))) := by
  let g : StackOver.Hom (stableMapDMRealization Y (n + 1) β) (stableMapDMRealization Y n β) :=
    (actualStabilizationStableRange Y n β hStable).2.val.2.1
  have forgettingSlice_witness {S : Scheme.{0}} {n : ℕ} :
      let F := (universalPrestableCurve.{0} n).over S
      let H := prestableCurveStack (n+1) S
      ∀ (_hFG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
        (_hHG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨T⟩))
        (_hFS : F.IsStack (Scheme.fppfTopology.over S))
        (_hHS : H.IsStack (Scheme.fppfTopology.over S))
        (a : F ⟶ H) (P : sliceExtension F ⟶ sliceExtension H),
        IsPrestableExtraMarkMorphism a → P = sliceExtensionMap a →
        ∃ (b : F ⟶ H) (z : Pseudofunctor.CoGrothendieck.map
          (eqToHom (Eq.refl (sliceExtension F)).symm ≫ P ≫ eqToHom (Eq.refl (sliceExtension H))) ⋙ sliceExtensionTotalComparison H ≅
            sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map b),
          (∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
            (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (z.hom.app x)) ∧
          IsPrestableExtraMarkMorphism b := by
    refine fun hFG hHG hFS hHS a P ha hP => ?_
    subst P
    exact (forgettingSlice_padded hFG hHG hFS hHS a).elim fun z hz => ⟨a, z, hz, ha⟩
  refine forgettingSquareRepresentable Y n β ?_
  refine fun hBG hBS hCG hCS p q iM iB iC bc ib p₀ mp ip iq hiB hiM hiC hp hq old hb hh
    iU A eπ ep hiU hA hn hnp cell hon => ?_
  refine forgettingSquareRepresentable Y (n+1) β ?_
  refine fun hBG' hBS' hCG' hCS' p' q' iM' iB' iC' bc' ib' p₀' mp' ip' iq' hiB' hiM' hiC' hp' hq' new hb' hh'
    iU' A' eπ' ep' hiU' hA' hn' hnp' cell' hon' => ?_
  let S := Spec (.of ℂ)
  let B := StackOver.ofSlice (prestableCurveStack n S) hBG hBS
  let C := StackOver.ofSlice ((universalPrestableCurve.{0} n).over S) hCG hCS
  let B' := StackOver.ofSlice (prestableCurveStack (n+1) S) hBG' hBS'
  let pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B.X := p
  let qC : StackInGroupoids.Hom C.X B.X := q
  let r := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1}
    (degreeForgetfulMorphism Y n β)
    (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
      markedCurveStackLiftToFamilies n S)
  let abs := (Over.forget S).op.toPseudofunctor
  let st := (actualStabilizationStableRange Y n β hStable).2.val
  let Cb : StackOver S := ⟨C.X, old.h⟩
  have sel := stableMapForgettingGeometry_selected Y n β hStable
    (B := ⟨B.X, old.b⟩) (C := Cb) pM qC old.valid.2.2.1 old.valid.2.1
    iM' iM iU A eπ hiM' hiM hiU hA hn
  refine sel.elim fun d hd => hd.elim fun e hd => hd.elim fun square hd =>
    hd.elim fun k hd => hd.elim fun kl hd => hd.elim fun kr hd => ?_
  let Lk := iM' ≫ abs.whiskerLeft (𝟙 _ ≫ k)
  refine hd.2.1.elim fun K => ?_
  have kk := forgettingSliceConeComponents abs
    (st.2.2.1 ≫ iU ≫ abs.whiskerLeft A) (liftStrongTrans.{1} Lk) K
  refine kk.elim fun κ hκ => ?_
  have prC := forgettingProjectionRestriction abs Lk (snd p q) iC st.2.2.1 r
    _ iU A κ hκ ep hnp
  have prM := forgettingProjectionRestriction abs Lk (fst p q) iM st.2.2.1
    (tautologicalCurve Y n β).2 _ iU A κ hκ eπ hn
  refine prC.elim fun χC hχC => prM.elim fun χM hχM => ?_
  have wh {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (v : a ≅ b) :
      ∃ w : abs.whiskerLeft a ≅ abs.whiskerLeft b, w.hom = abs.whiskerLeft₂ v.hom := by
    refine ⟨⟨abs.whiskerLeft₂ v.hom, abs.whiskerLeft₂ v.inv, ?_, ?_⟩, rfl⟩
    · rw [← Pseudofunctor.whiskerLeft₂_comp, v.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
    · rw [← Pseudofunctor.whiskerLeft₂_comp, v.inv_hom_id, Pseudofunctor.whiskerLeft₂_id]
  refine (wh (whiskerRightIso (λ_ k) (snd p q) ≪≫ kr)).elim fun wc hwc =>
    (wh (whiskerRightIso (λ_ k) (fst p q) ≪≫ kl)).elim fun wm hwm => ?_
  let dc := (whiskerLeftIso iM' wc).symm ≪≫ (α_ iM' (abs.whiskerLeft (𝟙 _ ≫ k))
    (abs.whiskerLeft (snd p q))).symm ≪≫ χC
  let gm := (whiskerLeftIso iM' wm).symm ≪≫ (α_ iM' (abs.whiskerLeft (𝟙 _ ≫ k))
    (abs.whiskerLeft (fst p q))).symm ≪≫ χM
  refine (forgettingEtaleInsertionOfGeometry Y n β hStable hGeometry).elim fun a ha => ?_
  have hmark := ha.1
  have het := ha.2
  refine (forgettingSlice_over hCG hBG' hCS hBS' a old.h new.b hh hb').elim fun i hi₀ => ?_
  have hil := hi₀.1
  have hi : IsRepresentableWith (HoldsViaSome @Etale) i.left := by rw [hil]; exact het
  have hc := smoothAlgebraicStackOfDimension_of_representableEtale
    (Y := ⟨C.X, old.h⟩) (Z := ⟨B'.X, new.b⟩) i.left hi₀.2 hi old.hC new.hB_dim
  rw [Nat.cast_add, Nat.cast_one] at hc
  let j := unliftStrongTrans.{1} ((actualStabilizationStableRange Y n β hStable).2.val.2.2.1 ≫ r)
  have hcomp := forgettingInsertionIsoOver Y n β hStable a hmark p₀' mp' hBG'
  refine hcomp.elim fun contract hr => hr.2.2.elim fun θproj ht => ht.elim fun θ he => ?_
  refine (forgettingSliceMapRestriction hiC hiB' a).elim fun ia hia => ?_
  let ei : (show C.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor from i.left) ≅ sliceExtensionMap a := eqToIso hil
  refine (wh ei).elim fun wi hwi => ?_
  let ai := whiskerLeftIso iC wi ≪≫ ia
  let ew : iM' ≫ abs.whiskerLeft p' ≅ iM' ≫ abs.whiskerLeft (d.left ≫ i.left) :=
    ip' ≪≫ whiskerRightIso θ iB' ≪≫ (α_ j a iB') ≪≫ whiskerLeftIso j ai.symm ≪≫
      (α_ j iC (abs.whiskerLeft i.left)).symm ≪≫
      whiskerRightIso dc.symm (abs.whiskerLeft i.left) ≪≫
      (α_ iM' (abs.whiskerLeft d.left) (abs.whiskerLeft i.left))
  let e' := (λ_ p') ≪≫ strongTransIsoOfSliceRestriction hiM' ew
  have hw := forgettingSlice_witness (S := S) (n := n) hCG hBG' hCS hBS' a i.left hmark hil
  let P : RelativeDmCotangentPresentation d.left :=
    RelativeDmCotangentPresentation.ofSmoothAtlas new.hM hc.1 old.a'
  refine (
    RelativePerfectObstructionTheory.exists_compatibleBaseChange
      (p' := d.left) (hX' := new.hM) (hB' := hc.1) (E := old.pot)
      (g := g.left) (i := qC) (e := e) (square := square) (apex := hd.2.2.1)
      (first := hd.2.2.2.1) (second := hd.2.2.2.2.1) (comm := hd.2.2.2.2.2) P).elim fun E hE => ?_
  have hEold := hE.2.1
  refine ⟨old, new, hc, d, i, e, e', square, E, rfl, rfl,
    ⟨iM', k, kl, kr, hiM', hd.1, hd.2.1⟩, hw, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, hi, hEold, ?_⟩
  have hrep : IsRepresentableWith (fun _ _ _ => True) d.left := by
    refine (twoCartesianSquare_swap_exact square).elim fun sw hsw => ?_
    exact isRepresentableWith_fst_of_isTwoCartesian
      (W := C.X) (W' := (stableMapDMRealization Y (n+1) β).X)
      (X := (stableMapDMRealization Y n β).X) (C := B.X)
      (snd := g.left) (h := qC) ⟨sw, hsw.1.trans hd.2.2.1,
        hsw.2.1.trans hd.2.2.2.2.1, hsw.2.2.1.trans hd.2.2.2.1⟩ hp
  let C' := StackOver.ofSlice ((universalPrestableCurve.{0} (n+1)).over S) hCG' hCS'
  have goal := forgettingCanonicalWithContraction Y.structureMap new.hM hc.1
    (stableMapDMRealization Y (n+1) β).toBase d.left E hrep old.h
    _ (stableMapDMRealization Y n β) (B0 := B.X) (C0 := C.X)
    pM qC old g.left qC e hq (Classical.choice old.valid.2.1).symm
    _ (stableMapDMRealization Y (n+1) β) (B1 := B'.X) (C1 := C'.X)
    p' q' new (𝟙 _) i.left e' hq' (Classical.choice hi₀.2).symm hEold
  let c := (universalPrestableCurve.{0} n).projectionOver S
  let c' := (universalPrestableCurve.{0} (n+1)).projectionOver S
  refine (forgettingProjectionContraction S n a contract hr.1 hr.2.1).elim fun r₀ hv =>
    hv.elim fun pr hpoint => ?_
  have hX : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((TauCeti.Stack.twoFiberProduct c' a).obj ⟨U⟩) :=
    fun U => by have := hCG' U; have := hCG U; infer_instance
  have hY : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((TauCeti.Stack.twoFiberProduct c c).obj ⟨U⟩) :=
    fun U => by have := hCG U; infer_instance
  have sX : (TauCeti.Stack.twoFiberProduct c' a).IsStack (Scheme.fppfTopology.over S) := by
    exact @TauCeti.Stack.twoFiberProduct.isStack _ _ _ _ _ c' a _ hCS' hCS hBS'.toIsPrestack
  have sY : (TauCeti.Stack.twoFiberProduct c c).IsStack (Scheme.fppfTopology.over S) := by
    exact @TauCeti.Stack.twoFiberProduct.isStack _ _ _ _ _ c c _ hCS hCS hBS.toIsPrestack
  refine (forgettingSliceMapComparison hiC hiB c q iq).elim fun eq hEq =>
    (forgettingSliceMapComparison hiC' hiB' c' q' iq').elim fun eq' hEq' => ?_
  have hcR := forgettingPrescribedCells c a c' hBG hCG hBG' hCG' hBS hCS hBS' hCS'
    hX hY sX sY q i.left q' eq ei eq' r₀ pr
  refine hcR.elim fun R hR => ?_
  let b₁ := sliceExtensionMap c'
  let b₂ := sliceExtensionMap a
  let b₀ := sliceExtensionMap c
  let mx := sliceExtensionMap_twoFiberProduct_commIso c' a hCG' hCG hBG' hCS' hCS hBS' hX sX
  let my := sliceExtensionMap_twoFiberProduct_commIso c c hCG hCG hBG hCS hCS hBS hY sY
  let x := lift b₁ b₂ (sliceExtensionMap (fst c' a)) (sliceExtensionMap (snd c' a)) mx
  let y := lift b₀ b₀ (sliceExtensionMap (fst c c)) (sliceExtensionMap (snd c c)) my
  let mu := whiskerLeftIso (fst b₁ b₂) eq' ≪≫ TauCeti.Stack.twoFiberProduct.iso b₁ b₂ ≪≫
    whiskerLeftIso (snd b₁ b₂) ei.symm
  let mv := whiskerLeftIso (fst b₀ b₀) eq ≪≫ TauCeti.Stack.twoFiberProduct.iso b₀ b₀ ≪≫
    whiskerLeftIso (snd b₀ b₀) eq.symm
  let U := lift q' i.left (fst b₁ b₂) (snd b₁ b₂) mu
  let V := lift q q (fst b₀ b₀) (snd b₀ b₀) mv
  let L : (y ≫ V) ≫ fst q q ≅ sliceExtensionMap (fst c c) :=
    (α_ y V _) ≪≫ whiskerLeftIso y (liftCompFst q q _ _ mv) ≪≫ liftCompFst b₀ b₀ _ _ my
  let J : (x ≫ U) ≫ snd q' i.left ≅ sliceExtensionMap (snd c' a) :=
    (α_ x U _) ≪≫ whiskerLeftIso x (liftCompSnd q' i.left _ _ mu) ≪≫ liftCompSnd b₁ b₂ _ _ mx
  let H := (α_ (sliceExtensionMap r₀) (y ≫ V) (fst q q)) ≪≫ whiskerLeftIso _ L ≪≫
    sliceExtensionMap_comp_iso hCG r₀ (fst c c) ≪≫ sliceExtensionMapIso pr ≪≫ J.symm
  refine hR.elim fun h hh => (hh H).elim fun π hπ => ?_
  let R' := TauCeti.Stack.twoFiberProduct.swap i.left q' ≫ R
  let cellR := (α_ (TauCeti.Stack.twoFiberProduct.swap i.left q') R (fst q q)) ≪≫
    whiskerLeftIso _ π ≪≫ swapCompSnd i.left q'
  have hL : ∀ T z, ∃ m, (L.hom.as.app T).toNatTrans.app z = eqToHom m := by
    intro T z
    refine ⟨rfl, ?_⟩
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
    simp
  have hJ : ∀ T z, ∃ m, (J.inv.as.app T).toNatTrans.app z = eqToHom m := by
    intro T z
    refine ⟨rfl, ?_⟩
    change ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) = 𝟙 _
    simp
  have hei : ∀ (T : Over S) (o : ((universalPrestableCurve.{0} n).over S).obj ⟨op T⟩), ∃ m,
      (ei.hom.as.app ⟨op T.left⟩).toNatTrans.app ((iC.app ⟨op T⟩).toFunctor.obj o) =
        (ai.hom.as.app ⟨op T⟩).toNatTrans.app o ≫ eqToHom m := by
    intro T o
    refine (hia T o).elim fun m hm => ⟨m.symm, ?_⟩
    change _ = ((wi.hom.as.app ⟨op T⟩).toNatTrans.app ((iC.app ⟨op T⟩).toFunctor.obj o) ≫
      (ia.hom.as.app ⟨op T⟩).toNatTrans.app o) ≫ _
    rw [hm, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, hwi, Pseudofunctor.whiskerLeft₂_as_app]
    rfl
  have action := forgettingAbsolutePoint c' a hCG' hCG hBG' hCS' hCS hBS' hX sX
    hiC' hiC hiB' q' i.left iq' ai eq' ei hEq' hei c hBG hBS hY sY hiB q iq eq hEq
    r₀ pr L J hL hJ R h π hπ
  let z₀ := fst q q
  let z₁ := fst i.left q'
  let t₀ := fst d.left z₀
  let t₁ := fst d.left z₁
  let l₀ := snd d.left z₀
  let l₁ := snd d.left z₁
  let φ₀ := (α_ t₀ g.left p) ≪≫ whiskerLeftIso t₀ e ≪≫ pullbackRightPullbackFstSquareIso q q d.left
  let g₁ : (stableMapDMRealization Y (n+1) β).X.toSchPseudofunctor ⟶
    (stableMapDMRealization Y (n+1) β).X.toSchPseudofunctor := 𝟙 _
  let φ₁ := (α_ t₁ g₁ p') ≪≫ whiskerLeftIso t₁ e' ≪≫ pullbackRightPullbackFstSquareIso i.left q' d.left
  let k₀ := lift p q (t₀ ≫ g.left) (l₀ ≫ snd q q) φ₀
  let k₁ := lift p' q' (t₁ ≫ g₁) (l₁ ≫ snd i.left q') φ₁
  let θR := TauCeti.Stack.twoFiberProduct.iso d.left z₁ ≪≫
    (whiskerLeftIso l₁ cellR).symm ≪≫ (α_ l₁ R' z₀).symm
  let ρ := twoFibreProductLift d.left z₀ t₁ (l₁ ≫ R') θR
  have byPts {X : SchPseudofunctor.{0}} {a b : X ⟶ (schemeStack Y.scheme).toSchPseudofunctor}
      (hh : ∀ (U : Scheme.{0}) (z : X.obj ⟨op U⟩),
        ((a.app ⟨op U⟩).toFunctor.obj z).down.as =
          ((b.app ⟨op U⟩).toFunctor.obj z).down.as) : Nonempty (a ≅ b) := by
    have obj (t) (z : X.obj t) :
        (a.app t).toFunctor.obj z = (b.app t).toFunctor.obj z :=
      ULift.ext (Discrete.ext (hh t.as.unop z))
    have make {D H : Cat.{0, 1}} (f g : D ⟶ H)
        (e : ∀ x, f.toFunctor.obj x = g.toFunctor.obj x)
        (thin : ∀ {x y : H} (p q : x ⟶ y), p = q) : Nonempty (f ≅ g) := by
      refine ⟨Cat.Hom.isoMk (NatIso.ofComponents (F := f.toFunctor)
        (G := g.toFunctor) (fun z => eqToIso (e z)) ?_)⟩
      intro x y u
      exact thin _ _
    let comp (t) : a.app t ≅ b.app t := Classical.choice
      (make (a.app t) (b.app t) (obj t) (HodgeAtoms.schemeStack_hom_subsingleton t))
    refine ⟨Pseudofunctor.StrongTrans.isoMk comp ?_⟩
    intro u v f
    apply Cat.Hom₂.ext
    ext x
    exact HodgeAtoms.schemeStack_hom_subsingleton v _ _
  have top : k₁ ≫ new.F ≅ ρ ≫ k₀ ≫ old.F := by
    refine Classical.choice (byPts ?_)
    intro W z
    refine (exists_sliceLift iM' hiM' z.fst).elim fun base hx =>
      hx.elim fun η hk => hk.elim fun τ => ?_
    let T := Over.mk base
    let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
    let t := (⟨op W⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
    let o := (st.2.2.1.app s).toFunctor.obj η
    let b := z.iso.symm ≪≫ (d.left.app t).toFunctor.mapIso τ.symm ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp dc s)).app η
    let z' := ((TauCeti.Stack.twoFiberProduct.swap i.left q').app t).toFunctor.obj z.snd
    refine (action T o.snd z' b).elim fun a₀ hx => hx.elim fun ε hx =>
      hx.elim fun l' hnew => ?_
    have pt := hpoint T a₀ o.snd ε
    refine (hnew.2 _ rfl pt.1 pt.2.2.2.1).elim fun l₀ hold => ?_
    refine (cell T o).elim fun m hm => ?_
    let out := (r₀.app s).toFunctor.obj ⟨a₀, o.snd, ε⟩
    let θη := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ s)).app η
    let gmη := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp gm s)).app η
    let ℓ := (g.left.app t).toFunctor.mapIso τ.symm ≪≫ gmη
    have hθ : θη.hom = (θ.hom.as.app s).toNatTrans.app η := by
      simp only [θη, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have heη := he T η
    erw [← hθ] at heη
    have hs := forgettingSectionEvaluation Y n β hStable p₀ mp p₀' mp' θproj T η m
      _ θη (contract T o.snd) a₀ ε out.snd pt.2.1 hm.1 heη pt.2.2.2.2
    refine yoneda.map_injective (Eq.trans (forgettingEvaluationAtPoint Y (n+1) β
      hBG' hBS' hCG' hCS' p' q' iM' iB' iC' p₀' mp' ip' iq' iU' A' eπ' ep' cell' new.F hon'
      T ((k₁.app t).toFunctor.obj z) η a₀ (θη ≪≫ ε.symm) τ.symm l' ?_)
      (hs.trans (Eq.symm (forgettingEvaluationAtPoint Y n β
      hBG hBS hCG hCS p q iM iB iC p₀ mp ip iq iU A eπ ep cell old.F hon
      T ((k₀.app t).toFunctor.obj ((ρ.app t).toFunctor.obj z)) o.fst out.snd
        (m ≪≫ eqToIso pt.2.1.symm) ℓ l₀ ?_))))
    · have ha₁ := strongTransIsoOfSliceRestriction_hom_app hiM' ew W base η
      have ha₂ := (e'.hom.as.app t).toNatTrans.naturality τ.inv
      let I := (i.left.app t).toFunctor
      let D := (d.left.app t).toFunctor
      let Bn := (iB'.app s).toFunctor
      let δ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp dc s)).app η
      let α := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ai s)).app o.snd
      let xη := (iM'.app s).toFunctor.obj η
      have H : (e'.hom.as.app t).toNatTrans.app xη =
          (ip'.hom.as.app s).toNatTrans.app η ≫ Bn.map θη.hom ≫ α.inv ≫ I.map δ.inv := by
        change 𝟙 _ ≫ ((strongTransIsoOfSliceRestriction hiM' ew).hom.as.app t).toNatTrans.app xη = _
        erw [Category.id_comp, ha₁]
        have hiα : α.inv = (ai.inv.as.app s).toNatTrans.app o.snd := by
          simp only [α, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        have hiδ : δ.inv = (dc.inv.as.app s).toNatTrans.app η := by
          simp only [δ, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        erw [hθ, hiα, hiδ]
        change (ip'.hom.as.app s).toNatTrans.app η ≫ Bn.map ((θ.hom.as.app s).toNatTrans.app η) ≫
          𝟙 _ ≫ (ai.inv.as.app s).toNatTrans.app o.snd ≫ 𝟙 _ ≫
          I.map ((dc.inv.as.app s).toNatTrans.app η) ≫ 𝟙 _ = _
        simp only [Category.id_comp, Category.comp_id]
      have hk₁ : ((k₁.app t).toFunctor.obj z).iso.hom =
          (e'.hom.as.app t).toNatTrans.app z.fst ≫ I.map z.iso.hom ≫ z.snd.iso.hom := by
        change 𝟙 _ ≫ (e'.hom.as.app t).toNatTrans.app z.fst ≫
          ((pullbackRightPullbackFstSquareIso i.left q' d.left).hom.as.app t).toNatTrans.app z = _
        rw [Category.id_comp, pullbackRightPullbackFstSquareIso_hom_as_app_toNatTrans_app]
      have hn₁ := hnew.1
      have haα : α.hom = (ai.hom.as.app s).toNatTrans.app o.snd := by
        simp only [α, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      erw [← haα] at hn₁
      change (p'.app t).toFunctor.map τ.inv ≫ (e'.hom.as.app t).toNatTrans.app xη =
        (e'.hom.as.app t).toNatTrans.app z.fst ≫ I.map (D.map τ.inv) at ha₂
      have hnat := congrArg (fun f => f ≫ I.map δ.hom ≫ α.hom) ha₂
      erw [H] at hnat
      simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id] at hnat
      erw [I.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id] at hnat
      refine (cancel_mono (Bn.mapIso ε).hom).mp ?_
      erw [hk₁, Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
      simp only [Category.assoc, Functor.mapIso_hom, ← Functor.map_comp]
      erw [← Bn.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      erw [hn₁]
      change _ = _ ≫ I.map z.iso.hom ≫ z.snd.iso.hom ≫ z.snd.iso.inv ≫
        I.map (z.iso.inv ≫ D.map τ.inv ≫ δ.hom) ≫ α.hom
      erw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
      exact hnat
    · let P := (p.app t).toFunctor
      let Q := (q.app t).toFunctor
      let D := (d.left.app t).toFunctor
      let G := (g.left.app t).toFunctor
      let xη := (iM'.app s).toFunctor.obj η
      let δ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp dc s)).app η
      let legM := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp wm s)).app xη
      let legC := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp wc s)).app xη
      let vη := ((κ s).hom.toNatTrans.app η).down
      let yη := (k.app t).toFunctor.obj xη
      have hmleg : legM.hom = (kl.hom.as.app t).toNatTrans.app xη := by
        simp only [legM, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
          hwm, Pseudofunctor.whiskerLeft₂_as_app]
        change ((fst p q).app t).toFunctor.map (𝟙 yη) ≫ _ = _
        erw [CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      have hcleg : legC.hom = (kr.hom.as.app t).toNatTrans.app xη := by
        simp only [legC, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
          hwc, Pseudofunctor.whiskerLeft₂_as_app]
        change ((snd p q).app t).toFunctor.map (𝟙 yη) ≫ _ = _
        erw [CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      have hlm : legM.hom ≫ gmη.hom = vη.fst ≫ ((eπ s).hom.toNatTrans.app o).down := by
        have hinv : legM.inv = (wm.inv.as.app s).toNatTrans.app xη := by
          simp only [legM, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        have hgmη : gmη.hom = (gm.hom.as.app s).toNatTrans.app η := by
          simp only [gmη, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rw [hgmη]
        change legM.hom ≫ (wm.inv.as.app s).toNatTrans.app xη ≫ 𝟙 _ ≫
          (χM.hom.as.app s).toNatTrans.app η = _
        erw [← hinv, Iso.hom_inv_id_assoc, Category.id_comp]
        exact hχM s η
      have hlc : legC.hom ≫ δ.hom = vη.snd ≫ ((ep s).hom.toNatTrans.app o).down := by
        have hinv : legC.inv = (wc.inv.as.app s).toNatTrans.app xη := by
          simp only [legC, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        have hδ : δ.hom = (dc.hom.as.app s).toNatTrans.app η := by
          simp only [δ, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rw [hδ]
        change legC.hom ≫ (wc.inv.as.app s).toNatTrans.app xη ≫ 𝟙 _ ≫
          (χC.hom.as.app s).toNatTrans.app η = _
        erw [← hinv, Iso.hom_inv_id_assoc, Category.id_comp]
        exact hχC s η
      have cone : P.map legM.hom ≫ (e.hom.as.app t).toNatTrans.app xη =
          yη.iso.hom ≫ Q.map legC.hom := by
        erw [hmleg, hcleg]
        have hh := congrArg (fun u => (u.as.app t).toNatTrans.app xη) hd.1
        change _ = 𝟙 _ ≫ yη.iso.hom ≫ 𝟙 _ ≫ Q.map ((kr.hom.as.app t).toNatTrans.app xη) at hh
        erw [Category.id_comp, Category.id_comp] at hh
        exact hh
      have hbase : P.map gmη.hom ≫ (ip.hom.as.app s).toNatTrans.app o.fst ≫
          (iB.app s).toFunctor.map m.hom = (e.hom.as.app t).toNatTrans.app xη ≫
            Q.map δ.hom ≫ (iq.hom.as.app s).toNatTrans.app o.snd := by
        refine (cancel_epi (P.mapIso legM).hom).mp ?_
        erw [Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp, hlm, Functor.map_comp,
          Category.assoc, ← hm.2, ← Category.assoc (P.map legM.hom), cone, Category.assoc,
          ← Category.assoc (Q.map legC.hom), ← Functor.map_comp, hlc, Functor.map_comp, Category.assoc]
        erw [← Category.assoc, vη.w, Category.assoc]
        rfl
      let Bo := (iB.app s).toFunctor
      let Co := (iC.app s).toFunctor
      have ht (u : ((universalPrestableCurve.{0} n).over S).obj s)
          (v : (prestableCurveStack n S).obj s) (j : (c.app s).toFunctor.obj u ≅ v)
          (hu : u = o.snd) (hv : v = o.snd.obj) (hj : HEq j (Iso.refl o.snd.obj)) :
          Q.map (eqToHom (congrArg Co.obj hu.symm)) ≫
            (iq.hom.as.app s).toNatTrans.app u ≫ Bo.map j.hom =
            (iq.hom.as.app s).toNatTrans.app o.snd ≫ Bo.map (eqToHom hv.symm) := by
        subst u v
        rw [eq_of_heq hj]
        erw [eqToHom_refl, Q.map_id, Category.id_comp]
        rfl
      have ht₀ := ht out.fst out.snd.obj out.iso pt.1 pt.2.1 pt.2.2.1
      have hcontract := forgettingContractedPointCell p q g.left d.left i.left q' e R π t z
        xη τ gmη δ (eqToHom (congrArg Co.obj pt.1.symm))
        ((ip.hom.as.app s).toNatTrans.app o.fst ≫ Bo.map m.hom)
        ((iq.hom.as.app s).toNatTrans.app o.snd) (Bo.map (eqToHom pt.2.1.symm))
        ((iq.hom.as.app s).toNatTrans.app out.fst ≫ Bo.map out.iso.hom)
        (Q.map l₀.hom ≫ (iq.hom.as.app s).toNatTrans.app out.snd) hbase ht₀ hold
      erw [Category.assoc ((ip.hom.as.app s).toNatTrans.app o.fst), ← Bo.map_comp] at hcontract
      exact hcontract
  refine goal R' cellR top ?_
  refine forgettingContractionAtlasUnit Y n β hStable hBG hBS hCG hCS hBG' hBS' hCG' hCS'
    q q' i.left d.left a iM' iC iC' iB iB' bc ib bc' ib' iq iq' ai
    hiM' hiC hiC' hiB hiB' new.hM hq hq' contract hr.2.1 θproj p₀' mp' ?_ R π ?_
  · intro T η
    let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
    refine ⟨⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp dc s)).app η⟩,
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ s)).app η, ?_⟩
    simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact he T η
  · intro T o s t z b₀ w
    refine (action T o z b₀).elim fun u h => h.elim fun ε h => h.elim fun l hl => ?_
    have pt := hpoint T u o ε
    refine (hl.2 _ rfl pt.1 pt.2.2.2.1).elim fun k hk => ?_
    exact ⟨u, ε, l, hl.1, _, pt.1, k, pt.2.1, pt.2.2.1, pt.2.2.2.2, hk⟩

end HodgeAtoms.Stack
