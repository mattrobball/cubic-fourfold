module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import Hironaka.Scheme.BlowUp.Glue.Trivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.EquivalenceRelation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

namespace HodgeAtoms

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The infinity divisor on the degeneration blow-up is the pullback of the point at
infinity from the projective-line factor. -/
@[blueprint "blowup_infinity_divisor_eq_comap_snd"]
theorem blowupInfinityDivisor_eq_comap_snd
    {S : Scheme}
    (X : Over S) (I : X.left.IdealSheafData)
    (model : Σ T : Grp (Over S), ModObj T.X Pline[S] :=
      standardProjectiveLineScalingAction S)
    (g : degenerationGeometry X I model) :
    (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker =
      ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
        (C[X,I].blowUpπ ≫ (snd X Pline[S]).left) := by
  -- test slice facts compile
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
  have hSliceClosed : IsClosedImmersion (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hsFst
  have hcomp : (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫ C[X,I].blowUpπ =
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left := by
    have h := congrArg (fun h : X ⟶ (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) => h.left)
      g.infinity_over
    simpa [Category.assoc, masterBlowupBlowdown_left] using h
  -- Step A: slice ideal is comap of endpoint ideal along snd.
  have hSec1 : (scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
      ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    Over.w (scalingActionEndpoint (B := S) (1 : Fin 2))
  haveI : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
  haveI hClosedE : IsClosedImmersion (scalingActionEndpoint (B := S) (1 : Fin 2)).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hSec1
  have hsnd_eq : (Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S) :
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left ⟶
          (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left) =
      (snd X Pline[S]).left := rfl
  -- Step A: slice ideal is comap of endpoint ideal along snd.
  let slice1 := (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left
  let e := (scalingActionEndpoint (B := S) (1 : Fin 2)).left
  let f2 := Limits.pullback.snd X.hom (ProjectiveSpace.toBase (Fin 2) S)
  let W2 := Limits.pullback f2 e
  let i2 := Limits.pullback.fst f2 e
  let s2 := Limits.pullback.snd f2 e
  have hKerSlice : slice1.ker = e.ker.comap f2 := by
    have hKerFst : i2.ker = e.ker.comap f2 :=
      AlgebraicGeometry.Scheme.IdealSheafData.ker_fst_of_isClosedImmersion e f2
    let φ2 : X.left ⟶ W2 := Limits.pullback.lift slice1 X.hom hsSnd
    have hφ2i2 : φ2 ≫ i2 = slice1 := Limits.pullback.lift_fst _ _ _
    have hφ2s2 : φ2 ≫ s2 = X.hom := Limits.pullback.lift_snd _ _ _
    let ψ2 : W2 ⟶ X.left := i2 ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)
    have hφψ : φ2 ≫ ψ2 = 𝟙 X.left := by
      calc φ2 ≫ ψ2 = φ2 ≫ (i2 ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)) := rfl
        _ = (φ2 ≫ i2) ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) :=
          (Category.assoc _ _ _).symm
        _ = slice1 ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) := by
          rw [hφ2i2]
        _ = 𝟙 X.left := hsFst
    have hSec1' : e ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := hSec1
    have hsFst' : slice1 ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) = 𝟙 X.left :=
      hsFst
    have hsSnd' : slice1 ≫ f2 = X.hom ≫ e := hsSnd
    have hFstHom : Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) ≫ X.hom =
        (X ⊗ Pline[S]).hom := Over.w (fst X Pline[S])
    have hSndHom : f2 ≫ ProjectiveSpace.toBase (Fin 2) S = (X ⊗ Pline[S]).hom :=
      Over.w (snd X Pline[S])
    have hSnd : ψ2 ≫ X.hom = s2 := by
      calc ψ2 ≫ X.hom = (i2 ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)) ≫ X.hom := rfl
        _ = i2 ≫ (Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) ≫ X.hom) :=
          Category.assoc _ _ _
        _ = i2 ≫ (X ⊗ Pline[S]).hom := by rw [hFstHom]
        _ = i2 ≫ (f2 ≫ ProjectiveSpace.toBase (Fin 2) S) := by rw [hSndHom]
        _ = (i2 ≫ f2) ≫ ProjectiveSpace.toBase (Fin 2) S := (Category.assoc _ _ _).symm
        _ = (s2 ≫ e) ≫ ProjectiveSpace.toBase (Fin 2) S := by rw [Limits.pullback.condition]
        _ = s2 := by simp [Category.assoc, hSec1']
    have hSliceFactor : ψ2 ≫ slice1 = i2 := by
      apply Limits.pullback.hom_ext
      · calc (ψ2 ≫ slice1) ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)
            = ψ2 ≫ (slice1 ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)) :=
            Category.assoc _ _ _
          _ = ψ2 := by rw [hsFst', Category.comp_id]
          _ = i2 ≫ Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) := rfl
      · calc (ψ2 ≫ slice1) ≫ f2 = ψ2 ≫ (slice1 ≫ f2) := Category.assoc _ _ _
          _ = ψ2 ≫ (X.hom ≫ e) := by rw [hsSnd']
          _ = (ψ2 ≫ X.hom) ≫ e := (Category.assoc _ _ _).symm
          _ = s2 ≫ e := by rw [hSnd]
          _ = i2 ≫ f2 := (Limits.pullback.condition).symm
    have hψφ : ψ2 ≫ φ2 = 𝟙 W2 := by
      apply Limits.pullback.hom_ext
      · calc (ψ2 ≫ φ2) ≫ i2 = ψ2 ≫ (φ2 ≫ i2) := Category.assoc _ _ _
          _ = ψ2 ≫ slice1 := by rw [hφ2i2]
          _ = i2 := hSliceFactor
          _ = 𝟙 W2 ≫ i2 := (Category.id_comp _).symm
      · calc (ψ2 ≫ φ2) ≫ s2 = ψ2 ≫ (φ2 ≫ s2) := Category.assoc _ _ _
          _ = ψ2 ≫ X.hom := by rw [hφ2s2]
          _ = s2 := hSnd
          _ = 𝟙 W2 ≫ s2 := (Category.id_comp _).symm
    have hIso : IsIso φ2 := ⟨ψ2, hφψ, hψφ⟩
    rw [← hKerFst, ← hφ2i2, Scheme.Hom.ker_comp_of_isIso φ2 i2]
  -- Step B preparation: slice at 1 is disjoint from the blow-up centre support.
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
  have hEndDisj : Disjoint (Set.range (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
      (Set.range (scalingActionEndpoint (B := S) (1 : Fin 2)).left) := by
    rw [Set.disjoint_left]
    rintro p ⟨b0, hb0⟩ ⟨b1, hb1⟩
    have hSecOver0 : (scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
        toUnit (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) = 𝟙 (𝟙_ (Over S)) := by
      ext
      simp [scalingActionEndpoint, ProjectiveSpace.toBase]
    have hSecOver1 : (scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
        toUnit (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) = 𝟙 (𝟙_ (Over S)) := by
      ext
      simp [scalingActionEndpoint, ProjectiveSpace.toBase]
    have hSec0 : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := by
      have h := congrArg (fun h : 𝟙_ (Over S) ⟶ 𝟙_ (Over S) => h.left) hSecOver0
      exact h
    have hSec1 : (scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
        ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := by
      have h := congrArg (fun h : 𝟙_ (Over S) ⟶ 𝟙_ (Over S) => h.left) hSecOver1
      exact h
    have hb0' : ProjectiveSpace.toBase (Fin 2) S p = b0 := by
      rw [← hb0]
      calc ProjectiveSpace.toBase (Fin 2) S ((scalingActionEndpoint (B := S) (0 : Fin 2)).left b0)
          = ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
              ProjectiveSpace.toBase (Fin 2) S) b0 :=
            (Scheme.Hom.comp_apply _ _ _).symm
        _ = (𝟙 S) b0 := by rw [hSec0]
        _ = b0 := by simp
    have hb1' : ProjectiveSpace.toBase (Fin 2) S p = b1 := by
      rw [← hb1]
      calc ProjectiveSpace.toBase (Fin 2) S ((scalingActionEndpoint (B := S) (1 : Fin 2)).left b1)
          = ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
              ProjectiveSpace.toBase (Fin 2) S) b1 :=
            (Scheme.Hom.comp_apply _ _ _).symm
        _ = (𝟙 S) b1 := by rw [hSec1]
        _ = b1 := by simp
    have hq : (scalingActionEndpoint (B := S) (0 : Fin 2)).left b0 =
        (scalingActionEndpoint (B := S) (1 : Fin 2)).left b1 := by rw [hb0, hb1]
    have hq2 : (scalingActionEndpoint (B := S) (0 : Fin 2)).left b0 =
        (scalingActionEndpoint (B := S) (1 : Fin 2)).left b0 := by
      have h01 : b0 = b1 := by rw [← hb0', hb1']
      subst h01; exact hq
    classical
    let grading := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)
    let f0 : MvPolynomial (Fin 2) (ULift ℤ) →+* Γ(S, ⊤) :=
      MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun j => if j = (0 : Fin 2) then 1 else 0)
    let f1 : MvPolynomial (Fin 2) (ULift ℤ) →+* Γ(S, ⊤) :=
      MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun j => if j = (1 : Fin 2) then 1 else 0)
    have hf0 : Ideal.map f0 (HomogeneousIdeal.irrelevant grading).toIdeal = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← show f0 (MvPolynomial.X 0) = 1 by simp [f0]]
      exact Ideal.mem_map_of_mem f0
        (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (MvPolynomial.isHomogeneous_X _ 0))
    have hf1 : Ideal.map f1 (HomogeneousIdeal.irrelevant grading).toIdeal = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← show f1 (MvPolynomial.X 1) = 1 by simp [f1]]
      exact Ideal.mem_map_of_mem f1
        (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (MvPolynomial.isHomogeneous_X _ 1))
    let sndP := Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from (Proj grading))
    have hg0 : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ sndP =
        Proj.fromOfGlobalSections grading f0 hf0 := by
      exact Limits.pullback.lift_snd _ _ _
    have hg1 : (scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫ sndP =
        Proj.fromOfGlobalSections grading f1 hf1 := by
      exact Limits.pullback.lift_snd _ _ _
    have hgb : Proj.fromOfGlobalSections grading f0 hf0 b0 =
        Proj.fromOfGlobalSections grading f1 hf1 b0 := by
      calc Proj.fromOfGlobalSections grading f0 hf0 b0
          = ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ sndP) b0 := by rw [hg0]
        _ = sndP ((scalingActionEndpoint (B := S) (0 : Fin 2)).left b0) :=
            Scheme.Hom.comp_apply _ _ _
        _ = sndP ((scalingActionEndpoint (B := S) (1 : Fin 2)).left b0) := by rw [hq2]
        _ = ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫ sndP) b0 :=
            (Scheme.Hom.comp_apply _ _ _).symm
        _ = Proj.fromOfGlobalSections grading f1 hf1 b0 := by rw [hg1]
    have hX0 : MvPolynomial.X (0 : Fin 2) ∈ grading 1 := MvPolynomial.isHomogeneous_X _ 0
    have hmem0 : b0 ∈ Proj.fromOfGlobalSections grading f0 hf0 ⁻¹ᵁ
        Proj.basicOpen grading (MvPolynomial.X (0 : Fin 2)) := by
      rw [Proj.fromOfGlobalSections_preimage_basicOpen grading f0 hf0 Nat.zero_lt_one hX0]
      have : f0 (MvPolynomial.X (0 : Fin 2)) = 1 := by simp [f0]
      rw [this, Scheme.basicOpen_one]
      trivial
    have hmem1 : b0 ∉ Proj.fromOfGlobalSections grading f1 hf1 ⁻¹ᵁ
        Proj.basicOpen grading (MvPolynomial.X (0 : Fin 2)) := by
      rw [Proj.fromOfGlobalSections_preimage_basicOpen grading f1 hf1 Nat.zero_lt_one hX0]
      have : f1 (MvPolynomial.X (0 : Fin 2)) = 0 := by simp [f1]
      rw [this]
      have hbot : S.basicOpen (0 : Γ(S, ⊤)) = ⊥ :=
        LocallyRingedSpace.basicOpen_zero S.toLocallyRingedSpace ⊤
      rw [hbot]
      exact Set.notMem_empty b0
    exact hmem1 (by simpa [Scheme.Hom.mem_preimage, hgb] using hmem0)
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
  have hSuppSub : Set.range (C[X,I]).subschemeι ⊆ Set.range (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left := by
    have h := g.centerIso_over
    rw [← h]
    rintro y ⟨z, rfl⟩
    refine ⟨I.subschemeι (g.centerIso.hom z), ?_⟩
    simp
  have hDisj : Disjoint (Set.range (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)
      (Set.range (C[X,I]).subschemeι) := by
    rw [Set.disjoint_left]
    intro y hy hyC
    exact (Set.disjoint_left.mp hSliceDisj hy) (hSuppSub hyC)
  -- Step B: infinity ideal is comap of slice ideal along blow-up.
  let blowUpπ := C[X,I].blowUpπ
  let a := g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
  have hcomp' : a ≫ blowUpπ = slice1 := hcomp
  have hSliceClosed' : IsClosedImmersion slice1 := hSliceClosed
  let W3 := Limits.pullback blowUpπ slice1
  let i3 := Limits.pullback.fst blowUpπ slice1
  let s3 := Limits.pullback.snd blowUpπ slice1
  have hKerFst3 : i3.ker = slice1.ker.comap blowUpπ :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_fst_of_isClosedImmersion slice1 blowUpπ
  have hAker : a.ker = slice1.ker.comap blowUpπ := by
    let φ3 : X.left ⟶ W3 :=
      Limits.pullback.lift a (𝟙 X.left) (by simpa using hcomp')
    have hφ3i3 : φ3 ≫ i3 = a := Limits.pullback.lift_fst _ _ _
    have hφ3s3 : φ3 ≫ s3 = 𝟙 X.left := Limits.pullback.lift_snd _ _ _
    have hEq : s3 ≫ a = i3 := by
      have hDisj' : Disjoint (Set.range slice1) (Set.range (C[X,I]).subschemeι) := hDisj
      let U : (X ⊗ Pline[S]).left.Opens := (C[X,I].support).compl
      let V : (C[X,I]).blowUp.Opens := blowUpπ ⁻¹ᵁ U
      have hCond : i3 ≫ blowUpπ = s3 ≫ slice1 := Limits.pullback.condition
      have hVal : ∀ w : W3, blowUpπ (i3 w) = slice1 (s3 w) := by
        intro w
        calc blowUpπ (i3 w) = (i3 ≫ blowUpπ) w := (Scheme.Hom.comp_apply _ _ _).symm
          _ = (s3 ≫ slice1) w := by rw [hCond]
          _ = slice1 (s3 w) := Scheme.Hom.comp_apply _ _ _
      have hNotSupp : ∀ x : X.left, slice1 x ∉ (C[X,I]).support := by
        intro x hx
        have hxS : slice1 x ∈ ((C[X,I]).support : Set _) := hx
        rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at hxS
        exact (Set.disjoint_left.mp hDisj' ⟨x, rfl⟩) hxS
      have hRangeI : Set.range i3 ⊆ Set.range V.ι := by
        rintro y ⟨w, rfl⟩
        have hV : i3 w ∈ V := by
          show blowUpπ (i3 w) ∈ U
          rw [hVal w]
          exact hNotSupp (s3 w)
        exact ⟨⟨i3 w, hV⟩, rfl⟩
      have hCondS : (s3 ≫ a) ≫ blowUpπ = s3 ≫ slice1 := by
        simp [Category.assoc, hcomp']
      have hValS : ∀ w : W3, blowUpπ ((s3 ≫ a) w) = slice1 (s3 w) := by
        intro w
        calc blowUpπ ((s3 ≫ a) w) = ((s3 ≫ a) ≫ blowUpπ) w := (Scheme.Hom.comp_apply _ _ _).symm
          _ = (s3 ≫ slice1) w := by rw [hCondS]
          _ = slice1 (s3 w) := Scheme.Hom.comp_apply _ _ _
      have hRangeS : Set.range (s3 ≫ a) ⊆ Set.range V.ι := by
        rintro y ⟨w, rfl⟩
        have hV : (s3 ≫ a) w ∈ V := by
          show blowUpπ ((s3 ≫ a) w) ∈ U
          rw [hValS w]
          exact hNotSupp (s3 w)
        exact ⟨⟨(s3 ≫ a) w, hV⟩, rfl⟩
      haveI hIsoB : IsIso (blowUpπ ∣_ U) :=
        Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support (C[X,I])
      let Gi : W3 ⟶ V.toScheme := IsOpenImmersion.lift V.ι i3 hRangeI
      let Gs : W3 ⟶ V.toScheme := IsOpenImmersion.lift V.ι (s3 ≫ a) hRangeS
      have hGi : Gi ≫ V.ι = i3 := IsOpenImmersion.lift_fac V.ι i3 hRangeI
      have hGs : Gs ≫ V.ι = s3 ≫ a := IsOpenImmersion.lift_fac V.ι (s3 ≫ a) hRangeS
      have hRestrict : Gi ≫ (blowUpπ ∣_ U) = Gs ≫ (blowUpπ ∣_ U) := by
        apply (cancel_mono U.ι).mp
        calc (Gi ≫ (blowUpπ ∣_ U)) ≫ U.ι = Gi ≫ (V.ι ≫ blowUpπ) := by
              rw [Category.assoc, morphismRestrict_ι]
          _ = i3 ≫ blowUpπ := by rw [← Category.assoc, hGi]
          _ = (s3 ≫ a) ≫ blowUpπ := by rw [hCond, hCondS]
          _ = Gs ≫ (V.ι ≫ blowUpπ) := by rw [← hGs, Category.assoc]
          _ = (Gs ≫ (blowUpπ ∣_ U)) ≫ U.ι := by rw [Category.assoc, morphismRestrict_ι]
      have hGiGs : Gi = Gs := (cancel_mono (blowUpπ ∣_ U)).mp hRestrict
      calc s3 ≫ a = Gs ≫ V.ι := hGs.symm
        _ = Gi ≫ V.ι := by rw [hGiGs]
        _ = i3 := hGi
    have hψφ : s3 ≫ φ3 = 𝟙 W3 := by
      apply Limits.pullback.hom_ext
      · calc (s3 ≫ φ3) ≫ i3 = s3 ≫ (φ3 ≫ i3) := Category.assoc _ _ _
          _ = s3 ≫ a := by rw [hφ3i3]
          _ = i3 := hEq
          _ = 𝟙 W3 ≫ i3 := (Category.id_comp _).symm
      · calc (s3 ≫ φ3) ≫ s3 = s3 ≫ (φ3 ≫ s3) := Category.assoc _ _ _
          _ = s3 := by rw [hφ3s3, Category.comp_id]
          _ = 𝟙 W3 ≫ s3 := (Category.id_comp _).symm
    have hIso3 : IsIso φ3 := ⟨s3, hφ3s3, hψφ⟩
    rw [← hKerFst3, ← hφ3i3, Scheme.Hom.ker_comp_of_isIso φ3 i3]
  calc (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker = a.ker := rfl
    _ = slice1.ker.comap blowUpπ := hAker
    _ = (e.ker.comap f2).comap blowUpπ := by rw [hKerSlice]
    _ = e.ker.comap (blowUpπ ≫ f2) :=
      (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp _ _ _).symm
    _ = ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
        (C[X,I].blowUpπ ≫ (snd X Pline[S]).left) := rfl

end HodgeAtoms
