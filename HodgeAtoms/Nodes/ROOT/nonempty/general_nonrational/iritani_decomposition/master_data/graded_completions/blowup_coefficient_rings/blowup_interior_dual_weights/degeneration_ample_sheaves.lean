module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Hironaka.Scheme.BlowUp.Defs
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Hironaka.Scheme.ProjectiveBundle.BlowUp
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- Over any field `K`, if `X` is projective over `Spec K` and `C` is any ideal sheaf datum on
`X × ℙ¹_K`, then both `X` and the blowup `Bl_C(X × ℙ¹_K)` admit ample invertible sheaves. -/
@[blueprint "blowup_degeneration_ample_sheaves"]
theorem degenerationAmpleSheaves_exists
    {K : Type u} [Field K]
    (X : Over S[K]) [IsProjective X.hom]
    (C : (X ⊗ Pline[S[K]]).left.IdealSheafData) :
    (∃ A : InvertibleSheaf X.left, HodgeAtoms.IsAmple X.left A) ∧
    (∃ H : InvertibleSheaf C.blowUp, HodgeAtoms.IsAmple C.blowUp H) := by
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  let pr1 := (fst X Pline[S[K]]).left
  have hX_gproj : IsGrothendieckProjective X.hom :=
    HodgeAtoms.projectiveToGrothendieckProjective X.hom
  have hA : ∃ A : InvertibleSheaf X.left, HodgeAtoms.IsAmple X.left A := by
    let : X.left.Over S[K] := ⟨X.hom⟩
    have : IsGrothendieckProjective (X.left ↘ S[K]) := hX_gproj
    exact HodgeAtoms.projectiveHasAmpleInvertibleSheaf K X.left
  -- The first projection `pr1 : XP1.left ⟶ X.left` is the base change of
  -- `ℙ¹_{Spec K} ⟶ Spec K` along `X.hom`, hence projective.
  have hpr1_gproj : IsGrothendieckProjective pr1 := by
    have hP : IsProjective
        (ProjectiveSpace.toBase (Fin 2) S[K]) :=
      ⟨⟨{ ambientDimension := 1,
           immersion := 𝟙 _,
           isClosedImmersion := inferInstance,
           immersion_toBase := Category.id_comp _ }⟩⟩
    have hpr1proj : IsProjective pr1 :=
      (HodgeAtoms.isProjective_pullback_fst X.hom
        (ProjectiveSpace.toBase (Fin 2) S[K])).2 hP
    exact @HodgeAtoms.projectiveToGrothendieckProjective _ _ pr1 hpr1proj
  have hXP1_gproj : IsGrothendieckProjective XP1.hom := by
    have hcomp : pr1 ≫ X.hom = XP1.hom := Over.w (fst X Pline[S[K]])
    rw [← hcomp]
    exact composition_projective XP1.left X.left S[K] pr1 X.hom
  have hphi_gproj : IsGrothendieckProjective C.blowUpπ := by
    have : IsProper XP1.hom := hXP1_gproj.isProper
    have : IsLocallyNoetherian XP1.left := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.isProjective_blowUpπ C
  have hW_gproj : IsGrothendieckProjective (C.blowUpπ ≫ XP1.hom) :=
    composition_projective C.blowUp XP1.left S[K] C.blowUpπ XP1.hom
  have hH : ∃ H : InvertibleSheaf C.blowUp, HodgeAtoms.IsAmple C.blowUp H := by
    let : C.blowUp.Over S[K] := ⟨C.blowUpπ ≫ XP1.hom⟩
    have : IsGrothendieckProjective (C.blowUp ↘ S[K]) := hW_gproj
    exact HodgeAtoms.projectiveHasAmpleInvertibleSheaf K C.blowUp
  exact ⟨hA, hH⟩

end HodgeAtoms.BlowupCoefficientRings
