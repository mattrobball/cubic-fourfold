module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap.chart_data.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.FormalScheme.FormalSpectrumFpqcSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineBaseChange

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "𝒰₀" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (X : Fin 2 → MvPolynomial (Fin 2) (ULift.{0} ℤ)) (fun i => isHomogeneous_X _ i) (fun _ => Nat.zero_lt_one)).openCover
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "V[" XX "," AA "]" => pullback ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom)
local notation "inclV[" XX "," AA "]" => (pullback.lift
  (pullback.fst ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (AA).1.ι)
  (pullback.snd ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι)
  (by simp only [Category.assoc, pullback.condition]; exact (Category.assoc _ _ _).symm) :
  V[XX,AA] ⟶ (XX ⊗ PL).left)
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

/-- The product affine chart scheme is affine. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.prod_chart_isAffine"]
theorem prodChartIsAffine (X : Over S) (A : X.left.affineOpens) :
    IsAffine V[X,A] := by
  haveI : IsAffineHom (terminal.from S) := by
    refine ⟨fun U _ => ?_⟩
    haveI : Subsingleton (↥S) := inferInstance
    by_cases hU : ((terminal.from S) ⁻¹ᵁ U) = ⊤
    · rw [hU]
      exact isAffineOpen_top _
    · have hbot : ((terminal.from S) ⁻¹ᵁ U) = ⊥ := by
        ext x
        constructor
        · intro hx
          exfalso
          apply hU
          ext y
          have hxy : y = x := Subsingleton.elim y x
          rw [hxy]
          exact iff_of_true hx (TopologicalSpace.Opens.mem_top x)
        · intro hx
          exact hx.elim
      rw [hbot]
      exact isAffineOpen_bot _
  have hD0 : IsAffineOpen D0 := by
    haveI : IsAffineHom π₂ :=
      Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
    exact IsAffineOpen.preimage (Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) (isHomogeneous_X _ (0 : Fin 2)) (by decide)) π₂
  haveI := A.2
  haveI := hD0
  letI : Algebra ℂ Γ(X.left, A.1) :=
    ((X.hom.appLE ⊤ A.1 le_top).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
  letI : Algebra ℂ Γ((PL).left, D0) :=
    (((PL).hom.appLE ⊤ D0 le_top).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
  have hAfac : A.2.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))) =
      A.1.ι ≫ X.hom := by
    exact (Stacks.AlgebraicGeometry.IsAffineOpen.ι_comp_eq_isoSpec_hom_comp_SpecMap
      X.hom A.2).symm
  have hDfac : hD0.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0))) =
      (D0).ι ≫ (PL).hom := by
    exact (Stacks.AlgebraicGeometry.IsAffineOpen.ι_comp_eq_isoSpec_hom_comp_SpecMap
      (PL).hom hD0).symm
  set homV : V[X,A] ⟶ pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) :=
    pullback.lift (pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ A.2.isoSpec.hom)
      (pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ hD0.isoSpec.hom)
      (by
        simp only [Category.assoc, hAfac, hDfac, pullback.condition]
        try exact (congrArg (fun k => pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ k)
          hDfac.symm).trans (Category.assoc _ _ _).symm) with hhomVdef
  set invV : pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ⟶ V[X,A] :=
    pullback.lift (pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫ A.2.isoSpec.inv)
      (pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫ hD0.isoSpec.inv)
      (by
        have eA : A.2.isoSpec.inv ≫ (A.1.ι ≫ X.hom) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))) := by
          rw [← hAfac, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        have eD : hD0.isoSpec.inv ≫ ((D0).ι ≫ (PL).hom) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0))) := by
          rw [← hDfac, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          rfl
        calc (pullback.fst
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
            A.2.isoSpec.inv) ≫ (A.1.ι ≫ X.hom)
            = pullback.fst
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
              (A.2.isoSpec.inv ≫ (A.1.ι ≫ X.hom)) := Category.assoc _ _ _
          _ = pullback.fst
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))) :=
            congrArg _ eA
          _ = pullback.snd
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0))) :=
            pullback.condition
          _ = pullback.snd
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
              (hD0.isoSpec.inv ≫ ((D0).ι ≫ (PL).hom)) :=
            congrArg _ eD.symm
          _ = (pullback.snd
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
            hD0.isoSpec.inv) ≫ ((D0).ι ≫ (PL).hom) := (Category.assoc _ _ _).symm) with hinvVdef
  have hhom_fst : homV ≫ pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) =
      pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ A.2.isoSpec.hom :=
    pullback.lift_fst _ _ _
  have hhom_snd : homV ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) =
      pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ hD0.isoSpec.hom :=
    pullback.lift_snd _ _ _
  have hinv_fst : invV ≫ pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) =
      pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫ A.2.isoSpec.inv :=
    pullback.lift_fst _ _ _
  have hinv_snd : invV ≫ pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) =
      pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫ hD0.isoSpec.inv :=
    pullback.lift_snd _ _ _
  have stepA : homV ≫ (pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
      A.2.isoSpec.inv) =
      pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.2.isoSpec.inv) hhom_fst)).trans
      (Category.assoc _ _ _)).trans
      ((congrArg _ (Iso.hom_inv_id A.2.isoSpec)).trans (Category.comp_id _))
  have stepA' : homV ≫ (pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
      hD0.isoSpec.inv) =
      pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hD0.isoSpec.inv) hhom_snd)).trans
      (Category.assoc _ _ _)).trans
      ((congrArg _ (Iso.hom_inv_id hD0.isoSpec)).trans (Category.comp_id _))
  have stepB : invV ≫ (pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫
        A.2.isoSpec.hom) =
      pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.2.isoSpec.hom) hinv_fst)).trans
      (Category.assoc _ _ _)).trans
      ((congrArg _ (Iso.inv_hom_id A.2.isoSpec)).trans (Category.comp_id _))
  have stepB' : invV ≫ (pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫
        hD0.isoSpec.hom) =
      pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hD0.isoSpec.hom) hinv_snd)).trans
      (Category.assoc _ _ _)).trans
      ((congrArg _ (Iso.inv_hom_id hD0.isoSpec)).trans (Category.comp_id _))
  have hhom_inv : homV ≫ invV = 𝟙 _ := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, hinv_fst, hinv_snd, stepA, stepA', Category.id_comp]
  have hinv_hom : invV ≫ homV = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hhom_fst, stepB, Category.id_comp]
    · rw [Category.assoc, hhom_snd]
      exact stepB'.trans (Category.id_comp _).symm
  let e1 : V[X,A] ≅ pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) :=
    ⟨homV, invV, hhom_inv, hinv_hom⟩
  exact IsAffine.of_isIso (e1 ≪≫ pullbackSpecIso ℂ Γ(X.left, A.1) Γ((PL).left, D0)).hom

/-- The product chart scheme is isomorphic to the product open subscheme. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.prod_chart_iso"]
theorem prodChartIsoExists (X : Over S) (A : X.left.affineOpens) :
    ∃ e : V[X,A] ≅ (UA[X,A]).toScheme, e.hom ≫ (UA[X,A]).ι = inclV[X,A] := by
  have hrange : Set.range ⇑inclV[X,A] ⊆ Set.range ⇑(UA[X,A]).ι := by
    rintro pt ⟨v, rfl⟩
    rw [(UA[X,A]).range_ι]
    constructor
    · have hmem : (pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ A.1.ι) v ∈
          Set.range ⇑A.1.ι := ⟨_, rfl⟩
      rw [A.1.range_ι] at hmem
      have h1 : inclV[X,A] v ∈ (pullback.fst X.hom (PL).hom) ⁻¹ᵁ A.1 := by
        show (pullback.fst X.hom (PL).hom) (inclV[X,A] v) ∈ A.1
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
        exact hmem
      exact h1
    · have hmem2 : (pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι) v ∈
          Set.range ⇑(D0).ι := ⟨_, rfl⟩
      rw [(D0).range_ι] at hmem2
      have h2 : inclV[X,A] v ∈ (pullback.snd X.hom (PL).hom) ⁻¹ᵁ D0 := by
        show (pullback.snd X.hom (PL).hom) (inclV[X,A] v) ∈ D0
        rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
        exact hmem2
      exact h2
  set homV : V[X,A] ⟶ (UA[X,A]).toScheme :=
    IsOpenImmersion.lift (UA[X,A]).ι inclV[X,A] hrange with hhomVdef
  have hhomVfac : homV ≫ (UA[X,A]).ι = inclV[X,A] :=
    IsOpenImmersion.lift_fac _ _ _
  have hrangeA : Set.range ⇑((UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom) ⊆
      Set.range ⇑A.1.ι := by
    rintro pt ⟨u, rfl⟩
    have hu : (UA[X,A]).ι u ∈ UA[X,A] := by
      have hmem : (UA[X,A]).ι u ∈ Set.range ⇑(UA[X,A]).ι := Set.mem_range_self u
      rwa [(UA[X,A]).range_ι] at hmem
    have h1 : (UA[X,A]).ι u ∈ (pullback.fst X.hom (PL).hom) ⁻¹ᵁ A.1 := hu.1
    have h1c : (pullback.fst X.hom (PL).hom) ((UA[X,A]).ι u) ∈ Set.range ⇑A.1.ι := by
      rw [A.1.range_ι]
      exact h1
    exact h1c
  have hrangeD : Set.range ⇑((UA[X,A]).ι ≫ pullback.snd X.hom (PL).hom) ⊆
      Set.range ⇑(D0).ι := by
    rintro pt ⟨u, rfl⟩
    have hu : (UA[X,A]).ι u ∈ UA[X,A] := by
      have hmem : (UA[X,A]).ι u ∈ Set.range ⇑(UA[X,A]).ι := Set.mem_range_self u
      rwa [(UA[X,A]).range_ι] at hmem
    have h2 : (UA[X,A]).ι u ∈ (pullback.snd X.hom (PL).hom) ⁻¹ᵁ D0 := hu.2
    have h2c : (pullback.snd X.hom (PL).hom) ((UA[X,A]).ι u) ∈ Set.range ⇑(D0).ι := by
      rw [(D0).range_ι]
      exact h2
    exact h2c
  set liftA : (UA[X,A]).toScheme ⟶ A.1.toScheme :=
    IsOpenImmersion.lift A.1.ι ((UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom) hrangeA with hliftAdef
  set liftD : (UA[X,A]).toScheme ⟶ (D0).toScheme :=
    IsOpenImmersion.lift (D0).ι ((UA[X,A]).ι ≫ pullback.snd X.hom (PL).hom) hrangeD with hliftDdef
  have hliftAfac : liftA ≫ A.1.ι = (UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom :=
    IsOpenImmersion.lift_fac _ _ _
  have hliftDfac : liftD ≫ (D0).ι = (UA[X,A]).ι ≫ pullback.snd X.hom (PL).hom :=
    IsOpenImmersion.lift_fac _ _ _
  set invV : (UA[X,A]).toScheme ⟶ V[X,A] :=
    pullback.lift liftA liftD (by
      calc liftA ≫ (A.1.ι ≫ X.hom)
          = (liftA ≫ A.1.ι) ≫ X.hom := (Category.assoc _ _ _).symm
        _ = ((UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom) ≫ X.hom :=
            congrArg (· ≫ X.hom) hliftAfac
        _ = (UA[X,A]).ι ≫ (pullback.fst X.hom (PL).hom ≫ X.hom) := Category.assoc _ _ _
        _ = (UA[X,A]).ι ≫ (pullback.snd X.hom (PL).hom ≫ (PL).hom) := by
            rw [pullback.condition]
        _ = ((UA[X,A]).ι ≫ pullback.snd X.hom (PL).hom) ≫ (PL).hom :=
            (Category.assoc _ _ _).symm
        _ = liftD ≫ ((D0).ι ≫ (PL).hom) :=
            (congrArg (· ≫ (PL).hom) hliftDfac.symm).trans (Category.assoc _ _ _)) with hinvVdef
  have hinvFst : invV ≫ pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) = liftA :=
    pullback.lift_fst _ _ _
  have hinvSnd : invV ≫ pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) = liftD :=
    pullback.lift_snd _ _ _
  have stepC : invV ≫ (pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ A.1.ι) =
      (UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.1.ι) hinvFst)).trans hliftAfac)
  have stepC' : invV ≫ (pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι) =
      (UA[X,A]).ι ≫ pullback.snd X.hom (PL).hom :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (D0).ι) hinvSnd)).trans hliftDfac)
  have stepD : homV ≫ ((UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom) =
      pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ A.1.ι :=
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.fst X.hom (PL).hom) hhomVfac)).trans (pullback.lift_fst _ _ _))
  have stepD' : homV ≫ ((UA[X,A]).ι ≫ pullback.snd X.hom (PL).hom) =
      pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι :=
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.snd X.hom (PL).hom) hhomVfac)).trans (pullback.lift_snd _ _ _))
  have stepF : invV ≫ (inclV[X,A] ≫ pullback.fst X.hom (PL).hom) =
      (UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom :=
    (congrArg (invV ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.1.ι) hinvFst)).trans hliftAfac))
  have stepF' : invV ≫ (inclV[X,A] ≫ pullback.snd X.hom (PL).hom) =
      (UA[X,A]).ι ≫ pullback.snd X.hom (PL).hom :=
    (congrArg (invV ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (D0).ι) hinvSnd)).trans hliftDfac))
  have stepE : invV ≫ inclV[X,A] = (UA[X,A]).ι := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, stepF, stepF', Category.id_comp]
  refine ⟨⟨homV, invV, ?_, ?_⟩, hhomVfac⟩
  · apply pullback.hom_ext
    · apply (cancel_mono A.1.ι).mp
      simp only [Category.assoc, stepC, stepD, Category.id_comp]
    · apply (cancel_mono (D0).ι).mp
      rw [Category.assoc, Category.assoc, stepC']
      exact stepD'
  · apply (cancel_mono (UA[X,A]).ι).mp
    simp only [Category.assoc, hhomVfac, stepE, Category.id_comp]

/-- The inclusion of the product affine chart is an open immersion. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.prod_chart_incl_open"]
theorem prodChartInclIsOpenImmersion (X : Over S) (A : X.left.affineOpens) :
    IsOpenImmersion inclV[X,A] := by
  obtain ⟨e, he⟩ := prodChartIsoExists X A
  rw [← he]
  infer_instance

/-- The product open is an affine open. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.prod_chartU_isAffineOpen"]
theorem prodChartUIsAffineOpen (X : Over S) (A : X.left.affineOpens) :
    IsAffineOpen UA[X,A] := by
  obtain ⟨e, -⟩ := prodChartIsoExists X A
  haveI : IsAffine V[X,A] := prodChartIsAffine X A
  show IsAffine (UA[X,A]).toScheme
  exact IsAffine.of_isIso e.inv



end HodgeAtoms
