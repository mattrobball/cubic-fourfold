module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import Hironaka.Scheme.BlowUp.Glue.Trivial
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.EquivalenceRelation

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The kernel ideal sheaf of the infinity fixed component `X → W = Bl_{Z × {0}}(X × ℙ¹)`
in a degeneration geometry over a base scheme `S` is an effective Cartier divisor on `W`. -/
@[blueprint "degeneration_infinity_divisor_effective_cartier"]
theorem degenerationInfinityDivisorEffectiveCartier
    {S : Scheme} (X : Over S) (I : X.left.IdealSheafData)
    (model : Σ T : Grp (Over S), ModObj T.X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) :=
      standardProjectiveLineScalingAction S)
    (g : degenerationGeometry X I model) :
    (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker.IsEffectiveCartier := by
  have hSmoothTop : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) := by
    have hR : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) := by
      rw [HasRingHomProperty.eq_affineLocally (P := @SmoothOfRelativeDimension 1)]
      exact affineLocally_respectsIso _
        (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso)
    have := hR
    have hProj : SmoothOfRelativeDimension 1
        (AlgebraicGeometry.ProjectiveSpace.toSpec 1 (ULift ℤ)) :=
      HodgeAtoms.projectiveSpace_toSpec_smoothOfRelativeDimension 1 _
    have e : AlgebraicGeometry.Spec (CommRingCat.of (ULift ℤ)) ≅ ⊤_ Scheme :=
      (Limits.terminalIsoIsTerminal specULiftZIsTerminal).symm
    have hterm : SmoothOfRelativeDimension 1
        (Limits.terminal.from (AlgebraicGeometry.ProjectiveSpace 1 (ULift ℤ))) := by
      have heq : Limits.terminal.from (AlgebraicGeometry.ProjectiveSpace 1 (ULift ℤ)) =
          AlgebraicGeometry.ProjectiveSpace.toSpec 1 (ULift ℤ) ≫ e.hom := by
        exact Subsingleton.elim _ _
      rw [heq]
      exact (MorphismProperty.cancel_right_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).mpr hProj
    show SmoothOfRelativeDimension 1
      (Limits.pullback.fst (Limits.terminal.from S)
        (Limits.terminal.from (AlgebraicGeometry.ProjectiveSpace 1 (ULift ℤ))))
    have := hterm
    infer_instance
  have : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) := hSmoothTop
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
  have : IsClosedImmersion (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hsFst
  have : SmoothOfRelativeDimension 1
      ((⊤ : (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens).ι ≫
        Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0+1)
      ((⊤ : (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens).ι ≫
        Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)))
  have hSliceCartier : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ hsFst ⊤ (Set.subset_univ _)
  let C : (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.IdealSheafData :=
    masterBlowupCentre X I
  let infLeft : X.left ⟶ C.blowUp := g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
  have hcomp : infLeft ≫ C.blowUpπ =
      (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left := by
    have h := congrArg (fun h : X ⟶ (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) => h.left)
      g.infinity_over
    simpa [infLeft, Category.assoc, masterBlowupBlowdown_left] using h
  have hSlice0Comp : (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
        fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) = 𝟙 X := by
    simp
  have hSlice0Snd : (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
        snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) =
      toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2) := by
    simp
  have hs0Fst : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
      Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) = 𝟙 X.left := by
    have h := congrArg (fun h : X ⟶ X => h.left) hSlice0Comp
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
  have hInlClosed : ∀ {A B : Scheme}, IsClosedImmersion (Limits.coprod.inl : A ⟶ Limits.coprod A B) := by
    intro A B
    refine IsClosedImmersion.of_isPreimmersion _ ?_
    have hCompl := isCompl_range_inl_inr A B
    have hOpen : IsOpen (Set.range (Limits.coprod.inr : B ⟶ Limits.coprod A B)) := by
      rw [← Scheme.Hom.coe_opensRange]
      exact (Limits.coprod.inr : B ⟶ Limits.coprod A B).opensRange.isOpen
    rw [hCompl.eq_compl]
    exact hOpen.isClosed_compl
  have hOverInlClosed : ∀ {A B : Over S}, IsClosedImmersion (Limits.coprod.inl : A ⟶ A ⨿ B).left := by
    intro A B
    have heq : (Limits.coprod.inl : A ⟶ A ⨿ B).left =
        (Limits.coprod.inl : A.left ⟶ A.left ⨿ B.left) ≫
          Limits.coprodComparison (Over.forget S) A B := by
      simp [Limits.coprodComparison]
    rw [heq]
    have := hInlClosed (A := A.left) (B := B.left)
    exact IsClosedImmersion.comp _ _
  have : IsClosedImmersion infLeft := by
    have hfact : g.infinityComponent = (Limits.coprod.inl ≫ Limits.coprod.inl) ≫
        Limits.coprod.desc (Limits.coprod.desc g.infinityComponent g.special) g.centerComponent := by
      simp
    have hleft := congrArg (fun h => h.left) hfact
    have hInfClosed : IsClosedImmersion g.infinityComponent.left := by
      rw [hleft]
      simp only [Over.comp_left]
      have := hOverInlClosed (A := X) (B := Over.mk (I.blowUpπ ≫ X.hom))
      have := hOverInlClosed (A := X ⨿ Over.mk (I.blowUpπ ≫ X.hom))
        (B := Over.mk (I.subschemeι ≫ X.hom))
      have := g.fixed_closed
      exact IsClosedImmersion.comp _ _
    exact IsClosedImmersion.comp _ _
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro w
  by_cases hy : C.blowUpπ w ∈ C.support
  · have hyNot : C.blowUpπ w ∉ Set.range (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left := by
      have hyS : C.blowUpπ w ∈ (C.support : Set _) := hy
      rw [← Scheme.IdealSheafData.range_subschemeι] at hyS
      exact fun h => (Set.disjoint_left.mp hDisj h) hyS
    have hRangeClosed : IsClosed (Set.range (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left) :=
      (inferInstance : IsClosedImmersion (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left).isClosedEmbedding.isClosed_range
    have hU0 : C.blowUpπ w ∈ (Set.range (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)ᶜ :=
      hyNot
    have hOpen0 : IsOpen (Set.range (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)ᶜ :=
      hRangeClosed.isOpen_compl
    have hw : w ∈ C.blowUpπ ⁻¹ᵁ (⟨(Set.range (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)ᶜ, hOpen0⟩ :
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens) :=
      hU0
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ := C.blowUp.isBasis_affineOpens.exists_subset_of_mem_open
      hw (C.blowUpπ ⁻¹ᵁ (⟨(Set.range (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)ᶜ, hOpen0⟩ :
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens)).isOpen
    have hBot : infLeft ⁻¹ᵁ (⟨V, hV⟩ : C.blowUp.affineOpens).val = ⊥ := by
      rw [← le_bot_iff]
      intro x hx
      have hxV' : infLeft x ∈ (⟨V, hV⟩ : C.blowUp.affineOpens).val := hx
      have hxU0 : C.blowUpπ (infLeft x) ∈
          (Set.range (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)ᶜ := by
        have hmem : infLeft x ∈ C.blowUpπ ⁻¹ᵁ
            (⟨(Set.range (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)ᶜ, hOpen0⟩ :
              (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens) := by
          rw [Scheme.Hom.mem_preimage]
          have hVle' : (⟨V, hV⟩ : C.blowUp.affineOpens).val ≤
              C.blowUpπ ⁻¹ᵁ (⟨(Set.range (CartesianMonoidalCategory.lift (𝟙 X)
                (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left)ᶜ, hOpen0⟩ :
                (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens) := hVle
          exact hVle' hxV'
        rwa [Scheme.Hom.mem_preimage] at hmem
      have hSlice : C.blowUpπ (infLeft x) =
          (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left x := by
        calc C.blowUpπ (infLeft x)
            = (infLeft ≫ C.blowUpπ) x :=
              (Scheme.Hom.comp_apply _ _ _).symm
          _ = (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left x := by
              rw [hcomp]
      rw [hSlice] at hxU0
      exact absurd ⟨x, rfl⟩ hxU0
    have : Subsingleton Γ(X.left, infLeft ⁻¹ᵁ
        (⟨V, hV⟩ : C.blowUp.affineOpens).val) := hBot ▸ inferInstance
    refine ⟨⟨V, hV⟩, hxV, 1, IsSMulRegular.one _, ?_⟩
    rw [Scheme.Hom.ker_apply, RingHom.ker_eq_top_of_subsingleton, Ideal.span_singleton_one]
  · have hyU : C.blowUpπ w ∈ C.support.compl :=
      hy
    obtain ⟨A, hAU, hyA, b, hbreg, hbeq⟩ :=
      hSliceCartier.exists_eq_span_singleton_le C.support.compl hyU
    have heIso : IsIso (C.blowUpπ ∣_ C.support.compl) :=
      Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support C
    let U : (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens := C.support.compl
    let V0 : C.blowUp.Opens := C.blowUpπ ⁻¹ᵁ A.1
    have hV0le : V0 ≤ C.blowUpπ ⁻¹ᵁ U := fun _ hx => hAU hx
    have hA' : IsAffineOpen (U.ι ⁻¹ᵁ A.1) :=
      A.2.preimage_of_isOpenImmersion U.ι (by simpa [Scheme.Opens.opensRange_ι] using hAU)
    have hV' : IsAffineOpen ((C.blowUpπ ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ A.1)) :=
      hA'.preimage_of_isIso (C.blowUpπ ∣_ U)
    have hpreEq : (C.blowUpπ ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ A.1) = (C.blowUpπ ⁻¹ᵁ U).ι ⁻¹ᵁ V0 := by
      ext x
      change (C.blowUpπ ∣_ U ≫ U.ι) x ∈ A.1 ↔ ((C.blowUpπ ⁻¹ᵁ U).ι ≫ C.blowUpπ) x ∈ A.1
      rw [morphismRestrict_ι]
    have hV'2 : IsAffineOpen ((C.blowUpπ ⁻¹ᵁ U).ι ⁻¹ᵁ V0) := hpreEq ▸ hV'
    have hImgEq : (C.blowUpπ ⁻¹ᵁ U).ι ''ᵁ ((C.blowUpπ ⁻¹ᵁ U).ι ⁻¹ᵁ V0) = V0 := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr hV0le
    have hV0 : IsAffineOpen V0 := by
      rw [← hImgEq]
      have : IsAffine ((C.blowUpπ ⁻¹ᵁ U).ι ⁻¹ᵁ V0).toScheme := hV'2
      exact IsAffine.of_isIso ((C.blowUpπ ⁻¹ᵁ U).ι.isoImage ((C.blowUpπ ⁻¹ᵁ U).ι ⁻¹ᵁ V0)).inv
    have hAppIso : IsIso (C.blowUpπ.app A.1) := by
      have hres := morphismRestrict_ι C.blowUpπ U
      have h1 : IsIso (((C.blowUpπ ∣_ U) ≫ U.ι).app A.1) := by
        rw [Scheme.Hom.comp_app]
        have h1a : IsIso (U.ι.app A.1) :=
          Scheme.Hom.isIso_app U.ι A.1 (by simpa [Scheme.Opens.opensRange_ι] using hAU)
        have h1b : IsIso ((C.blowUpπ ∣_ U).app (U.ι ⁻¹ᵁ A.1)) :=
          Scheme.Hom.isIso_app (C.blowUpπ ∣_ U) (U.ι ⁻¹ᵁ A.1) fun x _ =>
            ⟨(inv (C.blowUpπ ∣_ U)) x, by
              rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1a h1b
      have h2 : IsIso (((C.blowUpπ ⁻¹ᵁ U).ι ≫ C.blowUpπ).app A.1) := by
        rwa [← hres]
      rw [Scheme.Hom.comp_app] at h2
      have h3 : IsIso ((C.blowUpπ ⁻¹ᵁ U).ι.app V0) :=
        Scheme.Hom.isIso_app (C.blowUpπ ⁻¹ᵁ U).ι V0
          (by simpa [Scheme.Opens.opensRange_ι] using hV0le)
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (C.blowUpπ.app A.1)
        ((C.blowUpπ ⁻¹ᵁ U).ι.app V0) h3 h2
    let e : Γ((X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left, A.1) ≃+* Γ(C.blowUp, V0) :=
      (asIso (C.blowUpπ.app A.1)).commRingCatIsoToRingEquiv
    have hareg : IsSMulRegular Γ(C.blowUp, V0) (e b) := by
      intro x y hxy
      apply e.symm.injective
      apply hbreg
      apply e.injective
      simpa [smul_eq_mul, map_mul] using hxy
    refine ⟨⟨V0, hV0⟩, hyA, e b, hareg, ?_⟩
    rw [Scheme.Hom.ker_apply]
    have hbeq' : RingHom.ker ((CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.app A.1).hom =
        Ideal.span {b} := by
      rwa [Scheme.Hom.ker_apply] at hbeq
    have hker_iff : ∀ r, (infLeft.app V0).hom (e r) = 0 ↔
        ((CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.app A.1).hom r = 0 := by
      intro r
      have happ : (infLeft ≫ C.blowUpπ).app A.1 =
          C.blowUpπ.app A.1 ≫ infLeft.app V0 :=
        Scheme.Hom.comp_app infLeft C.blowUpπ A.1
      have hcongr : ∀ {f1 f2 : X.left ⟶ (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left}
          (hf : f1 = f2) (x : Γ((X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left, A.1)),
          (f1.app A.1).hom x = 0 ↔ (f2.app A.1).hom x = 0 := by
        rintro f1 _ rfl x; rfl
      rw [← hcongr hcomp r, happ]
      rfl
    ext x
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    have hx : (infLeft.app V0).hom x = 0 ↔
        ((CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.app A.1).hom (e.symm x) = 0 := by
      simpa using hker_iff (e.symm x)
    rw [hx]
    have hmem : e.symm x ∈ RingHom.ker ((CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))).left.app A.1).hom ↔
        e.symm x ∈ Ideal.span {b} := by rw [hbeq']
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton] at hmem
    rw [hmem]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨e c, by simpa [map_mul] using congrArg e hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨e.symm c, by simpa [map_mul] using congrArg e.symm hc⟩

end HodgeAtoms
