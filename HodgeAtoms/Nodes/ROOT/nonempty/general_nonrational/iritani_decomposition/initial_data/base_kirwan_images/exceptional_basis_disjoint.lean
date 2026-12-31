module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Basic.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- The exceptional divisor `D̂` of the deformation blowup `W` is disjoint, on complex
points, from the infinity fixed component `X = X × {∞}`: the exceptional divisor lies
over `Z × {0}`, so its second projection to `ℙ¹` is the `0` endpoint, while the infinity
component has second projection the `∞` endpoint. -/
theorem exceptionalBasisDisjoint
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩) :
    Disjoint (Set.range (Point.continuousMap (masterBlowupExceptionalι X I)))
      (Set.range (Point.continuousMap g.infinityComponent)) := by
  have htu : (toUnit X).left = X.hom := by simp
  -- The zero slice `X × {0} → X × ℙ¹` and its first-projection identity.
  have centerOver : g.centerIso.hom ≫ I.subschemeι =
      (C[X,I]).subschemeι ≫ (fst X Pline).left := by
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, he, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  -- The centre `Z × {0}` has constant second projection `0`.
  have hsndC : (C[X,I]).subschemeι ≫ (snd X Pline).left =
      g.centerIso.hom ≫ I.subschemeι ≫ X.hom ≫
        (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have hs : ((lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
        (snd X Pline).left) =
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      rw [← Over.comp_left]
      exact congrArg CommaMorphism.left (lift_snd _ _)
    have h := congrArg (fun u => u ≫ (snd X Pline).left) g.centerIso_over
    rw [← h]
    simp only [Category.assoc, hs, Over.comp_left, htu]
  -- The exceptional projection to `Z`, composed with `Z ↪ X`, is `ĵ` followed by
  -- blowdown and first projection.
  have hπ : (((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
        Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom) ≫
        I.subschemeι =
      (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (fst X Pline).left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    have hs : sndC ≫ g.centerIso.hom ≫ I.subschemeι =
        fstC ≫ (C[X,I]).blowUpπ ≫ (fst X Pline).left := by
      rw [centerOver]
      dsimp only [sndC, fstC]
      rw [Limits.pullback.condition_assoc]
    have hassoc : (e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι =
        e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι := by
      simp only [Category.assoc]
    rw [hassoc, hs, ← Category.assoc e fstC]
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    rw [hef]
    rfl
  -- Hence `ĵ` followed by blowdown and second projection is the `0` endpoint.
  have hj_snd : (masterBlowupExceptionalι X I).left ≫
        (masterBlowupBlowdown X I).left ≫ (snd X Pline).left =
      (D̂[X,I]).hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    have hpre : e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι ≫ X.hom =
        (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom := by
      have h1 : e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι ≫ X.hom =
          ((e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι) ≫ X.hom := by
        simp only [Category.assoc]
      rw [h1, hπ]
      exact ((congrArg (· ≫ X.hom) (Category.assoc _ _ _).symm).trans
        ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (fun u => (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ u)
            (Over.w (fst X Pline))))))
    have step1 : (masterBlowupExceptionalι X I).left ≫ (masterBlowupBlowdown X I).left ≫
          (snd X Pline).left =
        (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (snd X Pline).left := by
      simp [masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
    have step2 : (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (snd X Pline).left =
        e ≫ sndC ≫ (C[X,I]).subschemeι ≫ (snd X Pline).left :=
      (congrArg (fun u => u ≫ (C[X,I]).blowUpπ ≫ (snd X Pline).left) hef).symm.trans
        ((Category.assoc _ _ _).trans
          (congrArg _ (Limits.pullback.condition_assoc (snd X Pline).left)))
    have step3 : e ≫ sndC ≫ (C[X,I]).subschemeι ≫ (snd X Pline).left =
        (e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι ≫ X.hom) ≫
          (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      rw [hsndC]
      simp only [Category.assoc]
    have step4 : (e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι ≫ X.hom) ≫
          (scalingActionEndpoint (B := S) (0 : Fin 2)).left =
        (D̂[X,I]).hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left :=
      congrArg (fun u => u ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left) hpre
    exact step1.trans (step2.trans (step3.trans step4))
  -- The infinity component has second projection the `∞` endpoint.
  have hinf_snd : g.infinityComponent.left ≫ (masterBlowupBlowdown X I).left ≫
        (snd X Pline).left =
      X.hom ≫ (scalingActionEndpoint (B := S) (1 : Fin 2)).left := by
    have hs : ((lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left ≫
        (snd X Pline).left) =
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2)).left := by
      rw [← Over.comp_left]
      exact congrArg CommaMorphism.left (lift_snd _ _)
    have h := congrArg CommaMorphism.left g.infinity_over
    simp only [Over.comp_left] at h
    simp only [← Category.assoc, h, hs, Over.comp_left, htu]
  rw [Set.disjoint_left]
  rintro _ ⟨d, rfl⟩ ⟨x, hx⟩
  have heq : d.left ≫ (masterBlowupExceptionalι X I).left =
      x.left ≫ g.infinityComponent.left := by
    have h : x ≫ g.infinityComponent = d ≫ masterBlowupExceptionalι X I := hx
    have h2 := congrArg CommaMorphism.left h
    simpa only [Over.comp_left] using h2.symm
  have hclose : (scalingActionEndpoint (B := S) (0 : Fin 2)).left =
      (scalingActionEndpoint (B := S) (1 : Fin 2)).left := by
    have h := congrArg (fun u => u ≫ (masterBlowupBlowdown X I).left ≫
      (snd X Pline).left) heq
    simp only [Category.assoc] at h
    rw [hj_snd, hinf_snd] at h
    have hd : d.left ≫ (D̂[X,I]).hom = 𝟙 S := by simpa using Over.w d
    have hx2 : x.left ≫ X.hom = 𝟙 S := by simpa using Over.w x
    simp only [← Category.assoc, hd, hx2] at h
    exact h
  -- The two endpoints are distinct: `0` misses the basic open `D₊(X₁)`, `∞` meets it.
  have h0 : ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        Limits.pullback.snd (Limits.terminal.from S)
          (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X 1) = ⊥ := by
    rw [scalingActionEndpoint_preimage_basicOpen 0 1]
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Scheme.basicOpen_zero]
  have h1 : ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
        Limits.pullback.snd (Limits.terminal.from S)
          (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X 1) = ⊤ := by
    rw [scalingActionEndpoint_preimage_basicOpen 1 1]
    rw [ite_eq_left rfl, Scheme.basicOpen_one]
  have hpre : ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        Limits.pullback.snd (Limits.terminal.from S)
          (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X 1) = ⊤ := by
    rw [hclose]
    exact h1
  rw [h0] at hpre
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstance
  have hp : p ∈ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) := trivial
  rw [← hpre] at hp
  simp at hp

end HodgeAtoms
