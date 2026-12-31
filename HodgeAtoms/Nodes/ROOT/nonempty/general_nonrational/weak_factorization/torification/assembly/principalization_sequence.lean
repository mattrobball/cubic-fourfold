module

public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Hironaka.Scheme.BlowUpSequence.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_charts
import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
import Hironaka.Resolution.Algebraic.Kol07.Thm36.CentersOverSupport
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import Hironaka.Scheme.BlowUpSequence.StrictTransformIntegral
import Hironaka.Scheme.BlowUpSequence.Triple
import Hironaka.Scheme.IdealSheaf.Order.Basic
import Hironaka.Scheme.IdealSheaf.Order.Semicontinuity
import Hironaka.Scheme.IdealSheaf.StalkIdeal
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# The canonical principalization as a sequence of blow-ups with smooth centres

The canonical principalization of an ideal on an integral smooth complex variety, with empty
boundary, is a sequence of blow-ups along smooth centres that lie over the support of the ideal, and
all its stages are integral and smooth.
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Every step of a blow-up sequence is a blow-up of its centre. -/
theorem isBlowUp_step {X : Scheme} (S : X.BlowUpSequence) (j : Fin S.length) :
    IsBlowUp (S.center j) (S.step j) := by
  induction S with
  | nil X => exact j.elim0
  | cons X D rest ih =>
    obtain ⟨_ | j, hj⟩ := j
    · have h : IsBlowUp D (eqToHom (stage_zero rest) ≫ D.blowUpπ) :=
        (Scheme.IdealSheafData.blowUp.isBlowUp D).of_isIso_comp rfl
      exact h
    · exact ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- If the centres of a blow-up sequence of an integral locally noetherian scheme lie over a set
that is not everything, then no centre is a whole stage and all stages are integral. -/
theorem isIntegral_stage_of_centers_over {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (S : X.BlowUpSequence) (A : Set X) (hA : ∀ (j : Fin S.length) (z : S.stage j.castSucc),
      z ∈ (S.center j).support → S.stageMap j.castSucc z ∈ A) {x : X} (hx : x ∉ A) :
    (∀ j, S.center j ≠ ⊥) ∧ ∀ i, IsIntegral (S.stage i) := by
  have hprop : ∀ j : Fin S.length, S.center j ≠ ⊥ := by
    intro j h
    obtain ⟨z, hz⟩ := Hironaka.Resolution.exists_stage_point_over_of_forall_center_mem S A hA x hx
      j.castSucc
    have hzC : z ∈ (S.center j).support := by
      rw [h, Scheme.IdealSheafData.support_bot]
      trivial
    exact hx (hz ▸ hA j z hzC)
  refine ⟨hprop, fun i => ?_⟩
  have hbot : IsIntegral (⊥ : X.IdealSheafData).subscheme := by
    have : IsIso (⊥ : X.IdealSheafData).subschemeι :=
      (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
    exact IsIntegral.of_isIso (inv (⊥ : X.IdealSheafData).subschemeι)
  have hi : IsIntegral (S.strictTransformSeq ⊥ i).subscheme :=
    isIntegral_strictTransformSeq S ⊥ i fun j _ hle => by
      rw [Hironaka.Resolution.strictTransformSeq_bot, le_bot_iff] at hle
      exact hprop j hle
  rw [Hironaka.Resolution.strictTransformSeq_bot] at hi
  have hiso : IsIso (⊥ : (S.stage i).IdealSheafData).subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
  exact @IsIntegral.of_isIso _ _ hi (⊥ : (S.stage i).IdealSheafData).subschemeι hiso

/-- Let `T` be a triple with integral scheme and empty boundary that is principalized by the
canonical principalization. Its centres are smooth, lie over the support of the ideal and are not
whole stages, its steps are blow-ups, and its stages are integral and smooth. -/
theorem principalization_sequence_properties (T : Triple ℂ) [IsIntegral T.X.left]
    (hE : IsEmpty T.E.ι) (hT : T.IsPrincipalizedBy (Hironaka.Sequence.BP T)) :
    (Hironaka.Sequence.BP T).IsSmooth T.X.hom ∧
      (∀ j, (Hironaka.Sequence.BP T).center j ≠ ⊥) ∧
      (∀ j, ∀ z ∈ ((Hironaka.Sequence.BP T).center j).support,
        (Hironaka.Sequence.BP T).stageMap j.castSucc z ∈ T.I.support) ∧
      ∀ j, IsIntegral ((Hironaka.Sequence.BP T).stage j) ∧
        Smooth ((Hironaka.Sequence.BP T).stageMap j ≫ T.X.hom) := by
  have hft : FiniteType T.X.hom := T.X.prop.1
  have hN : IsLocallyNoetherian T.X.left := T.X.hom.isLocallyNoetherian_of_field
  have hcent := fun j z hz => Hironaka.Resolution.stageMap_mem_support_of_mem_center_BP T hE j
    (z := z) hz
  -- the generic point is not in the support of the ideal
  have hη : genericPoint T.X.left ∉ T.I.support := by
    intro h
    have hfield : IsField (T.X.left.presheaf.stalk (genericPoint T.X.left)) :=
      isField_stalk_of_closure_mem_irreducibleComponents T.X.left _
        (by simp [irreducibleComponents_eq_singleton])
    have hle := (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_le_maximalIdeal
      (I := T.I) (x := genericPoint T.X.left)).mp h
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield] at hle
    exact T.isNonzeroEverywhere _ (le_bot_iff.mp hle)
  have hseq : (Hironaka.Sequence.BP T).IsSmooth T.X.hom :=
    fun j => (hT.hasSmoothSncCenters j).1
  have : Smooth T.X.hom := by
    obtain ⟨n, hn⟩ := T.smoothOfRelativeDimension
    exact @SmoothOfRelativeDimension.smooth n T.X.left 𝐒 T.X.hom hn
  have h := isIntegral_stage_of_centers_over (Hironaka.Sequence.BP T) (T.I.support : Set T.X.left)
    hcent hη
  exact ⟨hseq, h.1, hcent, fun j => ⟨h.2 j, IsSmooth.smooth_stageMap' hseq j⟩⟩

end HodgeAtoms
