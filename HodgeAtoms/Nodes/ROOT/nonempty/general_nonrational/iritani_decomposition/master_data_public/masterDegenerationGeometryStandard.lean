module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
public import Hironaka.Algebra.Util.JacobsonCover
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.AlgebraicGeometry.LimitsOver
import Mathlib.AlgebraicTopology.DoldKan.Compatibility
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Sigma
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Subfunctor.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations GradedCompletions
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Transport a degeneration geometry over any base scheme `S` from an arbitrary scaling model
on `ℙ¹_S` to the standard projective-line scaling action `standardProjectiveLineScalingAction S`
along its recorded group-scheme isomorphism `g.scaling_standard`. -/
noncomputable def masterDegenerationGeometryStandard
    {S : Scheme} {X : Over S} {I : X.left.IdealSheafData}
    {model : Σ T : Grp (Over S), ModObj T.X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))}
    (g : degenerationGeometry X I model) :
    degenerationGeometry X I (standardProjectiveLineScalingAction S) :=
  let PS : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let ZS : Over S := Over.mk (I.subschemeι ≫ X.hom)
  let CS : (X ⊗ PS).left.IdealSheafData := masterBlowupCentre X I
  let WS : Over S := masterBlowup X I
  let eGrp : model.1 ≅ (standardProjectiveLineScalingAction S).1 :=
    g.scaling_standard.1
  let heSmul : (eGrp.hom.hom.hom ▷ PS) ≫
      (standardProjectiveLineScalingAction S).2.smul = model.2.smul :=
    g.scaling_standard.2
  let eX : model.1.X ≅ (standardProjectiveLineScalingAction S).1.X :=
    (Grp.forget (Over S)).mapIso eGrp
  letI : IsMonHom eX.hom := show IsMonHom eGrp.hom.hom.hom from inferInstance
  let hInvId : ∀ Y : Over S, eX.inv ⊗ₘ 𝟙 Y = eX.inv ▷ Y := fun Y => by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  let stdAction : ModObj (standardProjectiveLineScalingAction S).1.X WS :=
    letI := g.action
    ModObj.ofIso eX (Iso.refl _)
  let stdExcAction : ModObj (standardProjectiveLineScalingAction S).1.X
      (Over.mk (CS.exceptionalDivisor.subschemeι ≫ CS.blowUpπ ≫ (X ⊗ PS).hom)) :=
    letI := g.exceptionalAction
    ModObj.ofIso eX (Iso.refl _)
  { scaling_standard := ⟨Iso.refl _, by simp⟩
    centerRegular := g.centerRegular
    action := stdAction
    blowdown_equivariant := by
      let : ModObj model.1.X WS := g.action
      let : ModObj (standardProjectiveLineScalingAction S).1.X WS := stdAction
      let : ModObj (standardProjectiveLineScalingAction S).1.X (X ⊗ PS) :=
        projectiveLineScalingProductAction X (standardProjectiveLineScalingAction S).2
      constructor
      have hKirHom :
          (model.1.X ◁ masterBlowupBlowdown X I) ≫
            (projectiveLineScalingProductAction X model.2).smul =
          g.action.smul ≫ masterBlowupBlowdown X I := by
        let : ModObj model.1.X WS := g.action
        let : ModObj model.1.X (X ⊗ PS) := projectiveLineScalingProductAction X model.2
        exact g.blowdown_equivariant.smul_hom.symm
      have hProd :
          (eX.inv ▷ (X ⊗ PS)) ≫ (projectiveLineScalingProductAction X model.2).smul =
          (projectiveLineScalingProductAction X
            (standardProjectiveLineScalingAction S).2).smul := by
        have heInv : (eX.inv ▷ PS) ≫ model.2.smul =
            (standardProjectiveLineScalingAction S).2.smul := by
          rw [← heSmul, ← MonoidalCategory.comp_whiskerRight_assoc]
          change ((eX.inv ≫ eX.hom) ▷ PS) ≫ _ = _
          rw [eX.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
        change (eX.inv ▷ (X ⊗ PS)) ≫ projectiveLineScalingProductMorphism X model.2 =
          projectiveLineScalingProductMorphism X (standardProjectiveLineScalingAction S).2
        simp only [HodgeAtoms.projectiveLineScalingProductMorphism_def]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [PS, Category.assoc, lift_fst, whiskerRight_snd_assoc]
        · simp only [PS, Category.assoc, lift_snd]
          have hl : (eX.inv ▷ (X ⊗ PS)) ≫
              lift (fst model.1.X (X ⊗ PS))
                (snd model.1.X (X ⊗ PS) ≫ snd X PS) =
              lift (fst (standardProjectiveLineScalingAction S).1.X (X ⊗ PS))
                (snd (standardProjectiveLineScalingAction S).1.X (X ⊗ PS) ≫
                  snd X PS) ≫ (eX.inv ▷ PS) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc]
            · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerRight_snd_assoc]
          rw [← Category.assoc, hl, Category.assoc, heInv]
      change ((eX.inv ⊗ₘ 𝟙 WS) ≫ g.action.smul ≫ 𝟙 WS) ≫
          masterBlowupBlowdown X I =
        ((standardProjectiveLineScalingAction S).1.X ◁
          masterBlowupBlowdown X I) ≫
          (projectiveLineScalingProductAction X
            (standardProjectiveLineScalingAction S).2).smul
      rw [Category.comp_id, hInvId, Category.assoc, ← hKirHom, ← Category.assoc,
        ← hProd, ← MonoidalCategory.whisker_exchange, Category.assoc]
    centerIso := g.centerIso
    centerIso_over := g.centerIso_over
    conormalQC := g.conormalQC
    sumQC := g.sumQC
    unitQC := g.unitQC
    ordinaryExceptional := g.ordinaryExceptional
    ordinaryExceptional_over := g.ordinaryExceptional_over
    deformationExceptional := g.deformationExceptional
    deformationExceptional_over := g.deformationExceptional_over
    unitProjectiveBundle := g.unitProjectiveBundle
    zeroSection := g.zeroSection
    zeroSection_trivial_summand := g.zeroSection_trivial_summand
    strictTransform := g.strictTransform
    special := g.special
    special_eq := g.special_eq
    special_exceptional := g.special_exceptional
    special_over := g.special_over
    infinityComponent := g.infinityComponent
    infinity_over := g.infinity_over
    centerComponent := g.centerComponent
    center_eq := g.center_eq
    center_over := g.center_over
    center_intersection := g.center_intersection
    fixed_closed := g.fixed_closed
    fixed_universal := by
      intro Q f
      rw [← g.fixed_universal Q f]
      change ((standardProjectiveLineScalingAction S).1.X ◁ f) ≫
          ((eX.inv ⊗ₘ 𝟙 WS) ≫ g.action.smul ≫ 𝟙 WS) =
          snd (standardProjectiveLineScalingAction S).1.X Q ≫ f ↔
        (model.1.X ◁ f) ≫ g.action.smul = snd model.1.X Q ≫ f
      rw [Category.comp_id, hInvId, ← Category.assoc, MonoidalCategory.whisker_exchange,
        Category.assoc]
      constructor
      · intro h
        have h' := congrArg (fun u => (eX.hom ▷ Q) ≫ u) h
        simpa only [← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
          eX.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
          CartesianMonoidalCategory.whiskerRight_snd] using h'
      · intro h
        have h' := congrArg (fun u => (eX.inv ▷ Q) ≫ u) h
        simpa only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd_assoc] using h'
    ordinaryCartier := g.ordinaryCartier
    deformationCartier := g.deformationCartier
    ordinaryTautologicalIso := g.ordinaryTautologicalIso
    deformationTautologicalIso := g.deformationTautologicalIso
    deformationInvariant := by
      let E := CS.exceptionalDivisor
      have hKirInv := g.deformationInvariant
      change E.comap (((eX.inv ⊗ₘ 𝟙 WS) ≫ g.action.smul ≫ 𝟙 WS).left ≫
          eqToHom (masterBlowup_left X I)) =
        E.comap ((snd (standardProjectiveLineScalingAction S).1.X WS).left ≫
          eqToHom (masterBlowup_left X I))
      rw [Category.comp_id]
      have hcomp :
          ((eX.inv ⊗ₘ 𝟙 WS) ≫ g.action.smul).left ≫ eqToHom (masterBlowup_left X I) =
          (eX.inv ⊗ₘ 𝟙 WS).left ≫ (g.action.smul.left ≫ eqToHom (masterBlowup_left X I)) := by
        simp [Category.assoc]
      rw [hcomp, Scheme.IdealSheafData.comap_comp, hKirInv,
        ← Scheme.IdealSheafData.comap_comp]
      have hsnd :
          (eX.inv ⊗ₘ 𝟙 WS).left ≫ ((snd model.1.X WS).left ≫ eqToHom (masterBlowup_left X I)) =
          (snd (standardProjectiveLineScalingAction S).1.X WS).left ≫
            eqToHom (masterBlowup_left X I) := by
        rw [← Category.assoc]
        congr 1
        change ((eX.inv ⊗ₘ 𝟙 WS) ≫ snd model.1.X WS).left = _
        rw [hInvId, CartesianMonoidalCategory.whiskerRight_snd]
      rw [hsnd]
    exceptionalAction := stdExcAction
    exceptional_equivariant := by
      let Dhat := Over.mk (CS.exceptionalDivisor.subschemeι ≫ CS.blowUpπ ≫ (X ⊗ PS).hom)
      let jHat : Dhat ⟶ WS := masterBlowupExceptionalι X I
      let : ModObj model.1.X Dhat := g.exceptionalAction
      let : ModObj model.1.X WS := g.action
      let : ModObj (standardProjectiveLineScalingAction S).1.X Dhat := stdExcAction
      let : ModObj (standardProjectiveLineScalingAction S).1.X WS := stdAction
      constructor
      have hKirExc : g.exceptionalAction.smul ≫ jHat =
          (model.1.X ◁ jHat) ≫ g.action.smul :=
        g.exceptional_equivariant.smul_hom
      change ((eX.inv ⊗ₘ 𝟙 Dhat) ≫ g.exceptionalAction.smul ≫ 𝟙 Dhat) ≫ jHat =
        ((standardProjectiveLineScalingAction S).1.X ◁ jHat) ≫
          ((eX.inv ⊗ₘ 𝟙 WS) ≫ g.action.smul ≫ 𝟙 WS)
      rw [Category.comp_id, Category.comp_id, hInvId, hInvId, Category.assoc, hKirExc,
        ← Category.assoc, ← Category.assoc, ← MonoidalCategory.whisker_exchange] }



section








end

end HodgeAtoms
