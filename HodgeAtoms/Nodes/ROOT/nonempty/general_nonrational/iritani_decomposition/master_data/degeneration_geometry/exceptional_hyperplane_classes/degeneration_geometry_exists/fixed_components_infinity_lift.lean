module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The infinity slice `X → X ×_B P¹` misses the master blowup centre `Z × {0}`, so it is
admissible for the blowup and lifts uniquely to the master blowup `W` over `B`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components.infinity_lift"]
theorem fixedComponentsInfinityLift {B : Scheme.{u}} (X : Over B)
    (I : X.left.IdealSheafData) :
    ∃! (inf : X ⟶ Over.mk ((masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) B)).hom)),
      inf ≫ (Over.homMk (masterBlowupCentre X I).blowUpπ rfl :
        Over.mk ((masterBlowupCentre X I).blowUpπ ≫
          (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) B)).hom) ⟶
          X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) B)) =
      CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2)) := by
  classical
  -- The centre ideal pulls back to the unit ideal along the infinity slice.
  have htop : (masterBlowupCentre X I).comap
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))).left = ⊤ := by
    rw [Scheme.IdealSheafData.comap_eq_top_iff, eq_top_iff]
    intro x _hx
    rw [Scheme.Hom.mem_preimage]
    show (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))).left x ∉
      ↑((masterBlowupCentre X I).support)
    intro hmem
    have hmem' : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))).left x ∈
        Set.range (masterBlowupCentre X I).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hmem
    obtain ⟨c, hc⟩ := hmem'
    -- Write the centre point through the subscheme isomorphism with `I.subscheme`.
    obtain ⟨z, hz⟩ : ∃ z, (masterBlowupCentreSubschemeIso X I).hom z = c :=
      ⟨(masterBlowupCentreSubschemeIso X I).inv c, by
        simp⟩
    -- First projection: the centre point comes from `x` itself.
    have hfst : I.subschemeι z = x := by
      have h1 := congrArg
        (fun y => (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) B))).left y) hc
      rw [← hz] at h1
      have h2 : (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) B))).left
          ((masterBlowupCentre X I).subschemeι
            ((masterBlowupCentreSubschemeIso X I).hom z)) = I.subschemeι z := by
        have h := congrArg (fun f : I.subscheme ⟶ X.left => f z)
          (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X I)
        simpa [Scheme.Hom.comp_apply] using h
      have h3 : (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) B))).left
          ((CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))).left x) = x := by
        have hf1 : (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))) ≫
            fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) B)) = 𝟙 X := by
          rw [lift_fst]
        show ((CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))) ≫
          fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) B))).left x = x
        rw [hf1]
        rfl
      rw [h2, h3] at h1
      exact h1
    -- Second projection: the two endpoints agree at `X.hom x`.
    have hsnd : (scalingActionEndpoint (B := B) (0 : Fin 2)).left (X.hom x) =
        (scalingActionEndpoint (B := B) (1 : Fin 2)).left (X.hom x) := by
      have h1 := congrArg
        (fun y => (snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) B))).left y) hc
      rw [← hz] at h1
      have h2 : (snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) B))).left
          ((masterBlowupCentre X I).subschemeι
            ((masterBlowupCentreSubschemeIso X I).hom z)) =
          (scalingActionEndpoint (B := B) (0 : Fin 2)).left (X.hom (I.subschemeι z)) := by
        have h := congrArg (fun f : I.subscheme ⟶
            (Over.mk (ProjectiveSpace.toBase (Fin 2) B)).left => f z)
          (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X I)
        simpa [Scheme.Hom.comp_apply] using h
      have h3 : (snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) B))).left
          ((CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))).left x) =
          (scalingActionEndpoint (B := B) (1 : Fin 2)).left (X.hom x) := by
        have hs1 : (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))) ≫
            snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) B)) =
            toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2) := by
          rw [lift_snd]
        show ((CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))) ≫
          snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) B))).left x =
          (scalingActionEndpoint (B := B) (1 : Fin 2)).left (X.hom x)
        rw [hs1]
        show ((toUnit X).left ≫ (scalingActionEndpoint (B := B) (1 : Fin 2)).left) x =
          (scalingActionEndpoint (B := B) (1 : Fin 2)).left (X.hom x)
        rw [Scheme.Hom.comp_apply, Over.toUnit_left]
      rw [h2, h3, hfst] at h1
      exact h1
    -- But `D₊(X₁)` contains the endpoint `1` and not the endpoint `0`.
    have hmem1 : X.hom x ∈ ((scalingActionEndpoint (B := B) (1 : Fin 2)).left ≫
        pullback.snd (terminal.from B)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
          (MvPolynomial.X (1 : Fin 2)) := by
      rw [scalingActionEndpoint_preimage_basicOpen]
      simp [Scheme.basicOpen_one]
    have hmem0 : X.hom x ∈ ((scalingActionEndpoint (B := B) (0 : Fin 2)).left ≫
        pullback.snd (terminal.from B)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
          (MvPolynomial.X (1 : Fin 2)) := by
      rw [Scheme.Hom.mem_preimage]
      have happ : (((scalingActionEndpoint (B := B) (0 : Fin 2)).left ≫
          pullback.snd (terminal.from B)
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))))) :
          B ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))) (X.hom x) =
          (((scalingActionEndpoint (B := B) (1 : Fin 2)).left ≫
          pullback.snd (terminal.from B)
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))))) :
          B ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))) (X.hom x) :=
        congrArg (pullback.snd (terminal.from B)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))))) hsnd
      rw [happ]
      exact (Scheme.Hom.mem_preimage _).mp hmem1
    rw [scalingActionEndpoint_preimage_basicOpen] at hmem0
    simp at hmem0
  have hadm : ((masterBlowupCentre X I).comap
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))).left).IsInvertible := by
    rw [htop]
    exact Scheme.IdealSheafData.isInvertible_top
  obtain ⟨g, hg⟩ := Scheme.IdealSheafData.blowUp.exists_lift (masterBlowupCentre X I)
    (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))).left hadm
  refine ⟨Over.homMk g ?_, ?_, ?_⟩
  · show g ≫ ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) B)).hom) = X.hom
    rw [← Category.assoc, hg]
    exact Over.w _
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.homMk_left]
    exact hg
  · intro inf' hinf'
    apply Over.OverMorphism.ext
    have hleft : inf'.left ≫ (masterBlowupCentre X I).blowUpπ =
        (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := B) (1 : Fin 2))).left := by
      have h := congrArg CommaMorphism.left hinf'
      simpa using h
    simp only [Over.homMk_left]
    exact Scheme.IdealSheafData.blowUp.hom_ext (masterBlowupCentre X I) _ hadm
      inf'.left g hleft hg

end HodgeAtoms
