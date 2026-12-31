module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.standardProjectiveLineScalingAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassProperCover
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.DecompositionBaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the master blowup `b : W → Y = X ×_S ℙ¹_S`, the pullback of the class of the dual ideal
bundle of the infinity section is the class of the dual ideal bundle of the infinity component
on `W`. This is the pullback-at-infinity step of `degeneration_blowup_picard_product_step`. -/
@[blueprint "degeneration_blowup_picard_product_infinity_pullback"]
theorem degenerationBlowupPicardProductInfinityPullback
    {S : Scheme} (X : Over S) (I : X.left.IdealSheafData)
    (model : Σ T : Grp (Over S), ModObj T.X Pline[S] :=
      standardProjectiveLineScalingAction S)
    (g : degenerationGeometry X I model)
    (hD : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.ker.IsEffectiveCartier) :
    LineBundleClass.pullback (masterBlowupCentre X I).blowUpπ
        (LineBundleClass.mk hD.toInvertibleSheaf.dual) =
      LineBundleClass.mk
        (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g).toInvertibleSheaf.dual := by
  have hSliceComp : (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
        fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) = 𝟙 X := by
    simp
  have hSliceSnd : (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
        snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) =
      toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2) := by
    simp
  have hsFst : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left ≫
      Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) = 𝟙 X.left := by
    have h := congrArg (fun h : X ⟶ X => h.left) hSliceComp
    simp
  have hsSnd : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left ≫
      Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S) =
      X.hom ≫ (scalingActionEndpoint (B := S) (1 : Fin 2)).left := by
    have h := congrArg (fun h : X ⟶ Over.mk (ProjectiveSpace.toBase (Fin 2) S) => h.left) hSliceSnd
    simp
  haveI : IsClosedImmersion (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hsFst
  have hSlice0Comp : (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
        fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) = 𝟙 X := by
    simp
  have hSlice0Snd : (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
        snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) =
      toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2) := by
    simp
  have hs0Snd : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
      Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S) =
      X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have h := congrArg (fun h : X ⟶ Over.mk (ProjectiveSpace.toBase (Fin 2) S) => h.left) hSlice0Snd
    simp
  let C : (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.IdealSheafData :=
    masterBlowupCentre X I
  let infLeft : X.left ⟶ C.blowUp := g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
  have hcomp : infLeft ≫ C.blowUpπ =
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left := by
    have h := congrArg (fun h : X ⟶ (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) => h.left)
      g.infinity_over
    simpa [infLeft, Category.assoc, masterBlowupBlowdown_left] using h
  have hEndDisj : Disjoint (Set.range (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
      (Set.range (scalingActionEndpoint (B := S) (1 : Fin 2)).left) := by
    rw [Set.disjoint_left]
    rintro p ⟨b0, hb0⟩ ⟨b1, hb1⟩
    have step0 : ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        pullback.snd (terminal.from S)
          (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))
          (MvPolynomial.X 1) = ⊥ := by
      rw [scalingActionEndpoint_preimage_basicOpen 0 1]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Scheme.basicOpen_zero]
    have step1 : ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
        pullback.snd (terminal.from S)
          (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))
          (MvPolynomial.X 1) = ⊤ := by
      rw [scalingActionEndpoint_preimage_basicOpen 1 1]
      rw [ite_eq_left rfl, Scheme.basicOpen_one]
    have hmem1 : b1 ∈ ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
        pullback.snd (terminal.from S)
          (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))
          (MvPolynomial.X 1) := by
      rw [step1]
      trivial
    have hnot0 : b0 ∉ ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        pullback.snd (terminal.from S)
          (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))
          (MvPolynomial.X 1) := by
      rw [step0]
      exact Set.notMem_empty b0
    simp only [Scheme.Hom.mem_preimage] at hmem1 hnot0
    have hmem1' : pullback.snd (terminal.from S)
          (terminal.from (AlgebraicGeometry.Proj
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
        ((scalingActionEndpoint (B := S) (1 : Fin 2)).left b1) ∈
        AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)) (MvPolynomial.X 1) :=
      hmem1
    rw [hb1] at hmem1'
    have hmem0' : pullback.snd (terminal.from S)
          (terminal.from (AlgebraicGeometry.Proj
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
        ((scalingActionEndpoint (B := S) (0 : Fin 2)).left b0) ∈
        AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)) (MvPolynomial.X 1) := by
      rw [hb0]
      exact hmem1'
    exact hnot0 hmem0'
  have hSliceDisj : Disjoint (Set.range (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)
      (Set.range (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left) := by
    rw [Set.disjoint_left]
    rintro y ⟨x1, rfl⟩ ⟨x0, hx0⟩
    have h0 : Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S)
        ((CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left x1) =
        (scalingActionEndpoint (B := S) (1 : Fin 2)).left (X.hom x1) := by
      calc Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S)
            ((CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left x1)
          = ((CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left ≫
              Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S)) x1 :=
            (Scheme.Hom.comp_apply _ _ _).symm
        _ = (X.hom ≫ (scalingActionEndpoint (B := S) (1 : Fin 2)).left) x1 := by rw [hsSnd]
        _ = (scalingActionEndpoint (B := S) (1 : Fin 2)).left (X.hom x1) :=
            Scheme.Hom.comp_apply _ _ _
    have h1 : Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S)
        ((CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left x0) =
        (scalingActionEndpoint (B := S) (0 : Fin 2)).left (X.hom x0) := by
      calc Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S)
            ((CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left x0)
          = ((CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
              Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S)) x0 :=
            (Scheme.Hom.comp_apply _ _ _).symm
        _ = (X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left) x0 := by rw [hs0Snd]
        _ = (scalingActionEndpoint (B := S) (0 : Fin 2)).left (X.hom x0) :=
            Scheme.Hom.comp_apply _ _ _
    rw [hx0, h0] at h1
    exact (Set.disjoint_left.mp hEndDisj ⟨X.hom x0, h1.symm⟩) ⟨X.hom x1, rfl⟩
  have hSuppSub : Set.range C.subschemeι ⊆ Set.range (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left := by
    have h := g.centerIso_over
    rw [← h]
    rintro y ⟨z, rfl⟩
    refine ⟨I.subschemeι (g.centerIso.hom z), ?_⟩
    simp
  have hDisj : Disjoint (Set.range (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)
      (Set.range C.subschemeι) := by
    rw [Set.disjoint_left]
    intro y hy hyC
    exact (Set.disjoint_left.mp hSliceDisj hy) (hSuppSub hyC)
  have hk : ∀ x : X.left, (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left x ∈ C.support.compl := by
    intro x
    have hsupp : (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left x ∉ C.support := by
      intro hmem
      have hrange : (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left x ∈
          Set.range C.subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι]
        exact hmem
      exact (Set.disjoint_left.mp hDisj ⟨x, rfl⟩) hrange
    exact hsupp
  have hInf : infLeft.ker.IsEffectiveCartier :=
    HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g
  haveI : IsIso (C.blowUpπ ∣_ C.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support C
  haveI : IsIso (Limits.pullback.snd C.blowUpπ
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left) :=
    Stacks.Chow.isIso_of_isPullback_of_isIso_morphismRestrict
      (IsPullback.of_hasPullback C.blowUpπ _) C.support.compl hk
  let liftInf : X.left ⟶ Limits.pullback C.blowUpπ
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left :=
    Limits.pullback.lift infLeft (𝟙 X.left) (by simp [hcomp])
  have hlift_fst : liftInf ≫ Limits.pullback.fst C.blowUpπ
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left = infLeft :=
    Limits.pullback.lift_fst _ _ _
  have hlift_snd : liftInf ≫ Limits.pullback.snd C.blowUpπ
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left = 𝟙 X.left :=
    Limits.pullback.lift_snd _ _ _
  haveI : IsIso liftInf := by
    haveI : IsIso (liftInf ≫ Limits.pullback.snd C.blowUpπ
        (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left) := by
      rw [hlift_snd]
      infer_instance
    exact IsIso.of_isIso_comp_right liftInf (Limits.pullback.snd C.blowUpπ
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)
  have hkerFst : (Limits.pullback.fst C.blowUpπ
        (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left).ker =
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.ker.comap C.blowUpπ :=
    Stacks.AlgebraicGeometry.Scheme.Hom.ker_eq_comap_ker_of_isPullback (IsPullback.of_hasPullback _ _)
  have hkerInf : infLeft.ker =
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.ker.comap C.blowUpπ := by
    calc infLeft.ker = (liftInf ≫ Limits.pullback.fst C.blowUpπ
          (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left).ker := by
          rw [hlift_fst]
      _ = (Limits.pullback.fst C.blowUpπ
          (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left).ker :=
          Scheme.Hom.ker_comp_of_isIso _ _
      _ = (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.ker.comap C.blowUpπ :=
          hkerFst
  have hcomap : ((CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.ker.comap
      C.blowUpπ).IsEffectiveCartier := by
    rw [← hkerInf]
    exact hInf
  have hpb : LineBundleClass.pullback C.blowUpπ
        (LineBundleClass.mk hD.toInvertibleSheaf) =
      LineBundleClass.mk hcomap.toInvertibleSheaf :=
    hD.pullback_mk_toInvertibleSheaf hcomap
  have hmk : LineBundleClass.mk hcomap.toInvertibleSheaf =
      LineBundleClass.mk hInf.toInvertibleSheaf :=
    LineBundleClass.mk_toInvertibleSheaf_congr hcomap hInf hkerInf.symm
  have hfinal : LineBundleClass.pullback C.blowUpπ
        (LineBundleClass.mk hD.toInvertibleSheaf.dual) =
      LineBundleClass.mk hInf.toInvertibleSheaf.dual := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hpb, hmk,
      LineBundleClass.inv_mk]
  exact hfinal

end HodgeAtoms.BlowupCoefficientRings
