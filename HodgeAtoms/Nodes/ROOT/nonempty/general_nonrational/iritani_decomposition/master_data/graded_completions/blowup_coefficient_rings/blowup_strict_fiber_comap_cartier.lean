module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
import Mathlib.RingTheory.Smooth.StandardSmooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.CategoryTheory.EquivalenceRelation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The inverse-image ideal sheaf of the deformation exceptional divisor along the lifted
center fiber is an effective Cartier divisor on the projective line. -/
@[blueprint "blowup_strict_fiber_comap_cartier"]
theorem blowupStrictFiberComapCartier
    {S : Scheme} (X : Over S) (I : X.left.IdealSheafData)
    (model : Σ T : Grp (Over S), ModObj T.X Pline[S] :=
      standardProjectiveLineScalingAction S)
    (g : degenerationGeometry X I model)
    (z : S ⟶ I.subscheme)
    (f : (Pline[S]).left ⟶ C[X,I].blowUp)
    (h₁ : f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S]).left =
        ProjectiveSpace.toBase (Fin 2) S ≫ z ≫ I.subschemeι)
    (h₂ : f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S]).left = 𝟙 _) :
    (C[X,I].exceptionalDivisor.comap f).IsEffectiveCartier := by
  let e := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have he : e ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 _ := by
    have h := (scalingActionEndpoint (B := S) (0 : Fin 2)).w
    simpa using h
  haveI : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
  haveI heI : IsClosedImmersion e :=
    AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id e he
  haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) := by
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
  have hCart : e.ker.IsEffectiveCartier :=
    (AlgebraicGeometry.Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      e he).isEffectiveCartier
  -- section `σ = f ≫ π` of the product
  let σ := f ≫ C[X,I].blowUpπ
  have hfst : σ ≫ (fst X Pline[S]).left =
      ProjectiveSpace.toBase (Fin 2) S ≫ z ≫ I.subschemeι := h₁
  have hsnd : σ ≫ (snd X Pline[S]).left = 𝟙 _ := h₂
  -- `z` is a point over the base
  have hc : z ≫ (I.subschemeι ≫ X.hom) = 𝟙 _ := by
    have hhom : (X ⊗ Pline[S]).hom = (fst X Pline[S]).left ≫ X.hom :=
      Over.tensorObj_hom _ _
    have hhom2 : (X ⊗ Pline[S]).hom =
        (snd X Pline[S]).left ≫ ProjectiveSpace.toBase (Fin 2) S := by
      rw [Over.tensorObj_hom]
      exact Limits.pullback.condition
    have hbase : ProjectiveSpace.toBase (Fin 2) S ≫
        (z ≫ (I.subschemeι ≫ X.hom)) = ProjectiveSpace.toBase (Fin 2) S := by
      calc ProjectiveSpace.toBase (Fin 2) S ≫
            (z ≫ (I.subschemeι ≫ X.hom))
          = (σ ≫ (fst X Pline[S]).left) ≫ X.hom := by
            rw [hfst]; simp [Category.assoc]
        _ = σ ≫ ((fst X Pline[S]).left ≫ X.hom) := by
            rw [← Category.assoc]
        _ = σ ≫ (X ⊗ Pline[S]).hom := by rw [hhom]
        _ = σ ≫ ((snd X Pline[S]).left ≫
            ProjectiveSpace.toBase (Fin 2) S) := by rw [hhom2]
        _ = (σ ≫ (snd X Pline[S]).left) ≫
            ProjectiveSpace.toBase (Fin 2) S := by
            rw [← Category.assoc]
        _ = ProjectiveSpace.toBase (Fin 2) S := by
            rw [hsnd, Category.id_comp]
    have h2' := congrArg (fun m => e ≫ m) hbase
    rw [← Category.assoc, he, Category.id_comp] at h2'
    exact h2'
  -- the tensor product map and its section lift
  let i := ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
    scalingActionEndpoint (0 : Fin 2)).left
  let g : S ⟶ (Z[X,I] ⊗ 𝟙_(Over S)).left :=
    Limits.pullback.lift z (𝟙 S) (by simpa using hc)
  have hComm : e ≫ σ = g ≫ i := by
    apply Limits.pullback.hom_ext
    · calc (e ≫ σ) ≫ (fst X Pline[S]).left
          = e ≫ (σ ≫ (fst X Pline[S]).left) := Category.assoc _ _ _
        _ = e ≫ (ProjectiveSpace.toBase (Fin 2) S ≫ z ≫ I.subschemeι) := by
            rw [hfst]
        _ = (e ≫ ProjectiveSpace.toBase (Fin 2) S) ≫ z ≫ I.subschemeι := by
            simp [Category.assoc]
        _ = z ≫ I.subschemeι := by rw [he, Category.id_comp]
        _ = (g ≫ i) ≫ (fst X Pline[S]).left := by
            simp [g, i, Category.assoc]
    · calc (e ≫ σ) ≫ (snd X Pline[S]).left
          = e ≫ (σ ≫ (snd X Pline[S]).left) := Category.assoc _ _ _
        _ = e := by rw [hsnd, Category.comp_id]
        _ = (g ≫ i) ≫ (snd X Pline[S]).left := by
            simp [g, i, Category.assoc]; rfl
  have hE : (C[X,I].exceptionalDivisor.comap f) = C[X,I].comap σ := by
    show ((C[X,I].comap C[X,I].blowUpπ).comap f) = C[X,I].comap σ
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have hKey : C[X,I].comap σ = e.ker := by
    -- the tensor inclusion is a closed immersion (pullback.map of two closed immersions)
    haveI : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      ⟨fun {X Y Z} f g h₁ h₂ => by haveI := h₁; haveI := h₂; infer_instance⟩
    have hI : IsClosedImmersion i :=
      MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance inferInstance rfl he.symm
    haveI := hI
    have hI_snd : i ≫ (snd X Pline[S]).left
        = Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S) ≫ e := by
      simp [i, Category.assoc]
      rfl
    have hI_fst : i ≫ (fst X Pline[S]).left
        = Limits.pullback.fst (I.subschemeι ≫ X.hom) (𝟙 S) ≫ I.subschemeι := by
      simp [i, Category.assoc]
    have hgz : g ≫ Limits.pullback.fst (I.subschemeι ≫ X.hom) (𝟙 S) = z := by simp [g]
    have hgs : g ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S) = 𝟙 _ := by simp [g]
    have fac_left : ∀ s : PullbackCone σ i,
        (s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S)) ≫ e = s.fst := by
      intro s
      have h1 : ((s.fst ≫ σ) ≫ (snd X Pline[S]).left)
          = ((s.snd ≫ i) ≫ (snd X Pline[S]).left) := by
        rw [s.condition]
      simpa only [Category.assoc, hsnd, hI_snd, Category.comp_id] using h1.symm
    have fac_right : ∀ s : PullbackCone σ i,
        (s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S)) ≫ g = s.snd := by
      intro s
      apply Limits.pullback.hom_ext
      · have h2 : ((s.fst ≫ σ) ≫ (fst X Pline[S]).left)
            = ((s.snd ≫ i) ≫ (fst X Pline[S]).left) := by
          rw [s.condition]
        have h3 : ((s.fst ≫ ProjectiveSpace.toBase (Fin 2) S) ≫ z) ≫ I.subschemeι
            = (s.snd ≫ Limits.pullback.fst (I.subschemeι ≫ X.hom) (𝟙 S)) ≫ I.subschemeι := by
          simpa only [Category.assoc, hfst, hI_fst] using h2
        have h4 : (s.fst ≫ ProjectiveSpace.toBase (Fin 2) S) ≫ z
            = s.snd ≫ Limits.pullback.fst (I.subschemeι ≫ X.hom) (𝟙 S) := by
          rw [← CategoryTheory.cancel_mono I.subschemeι]
          exact h3
        have e2 : (s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S))
            = s.fst ≫ ProjectiveSpace.toBase (Fin 2) S := by
          rw [← fac_left s, Category.assoc, he]
          exact (Category.comp_id _).symm
        calc ((s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S)) ≫ g)
              ≫ Limits.pullback.fst (I.subschemeι ≫ X.hom) (𝟙 S)
            = (s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S))
              ≫ (g ≫ Limits.pullback.fst (I.subschemeι ≫ X.hom) (𝟙 S)) := by
              simp only [Category.assoc]
          _ = (s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S)) ≫ z := by
              rw [hgz]
          _ = (s.fst ≫ ProjectiveSpace.toBase (Fin 2) S) ≫ z := by rw [e2]
          _ = s.snd ≫ Limits.pullback.fst (I.subschemeι ≫ X.hom) (𝟙 S) := h4
      · calc ((s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S)) ≫ g)
              ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S)
            = (s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S))
              ≫ (g ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S)) := by
              simp only [Category.assoc]
          _ = (s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S)) ≫ 𝟙 S := by
              rw [hgs]
          _ = s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S) :=
              Category.comp_id _
    have hPB : CategoryTheory.IsPullback e g σ i :=
      { w := hComm,
        isLimit' := ⟨PullbackCone.isLimitAux' (PullbackCone.mk e g hComm) (fun s =>
          ⟨s.snd ≫ Limits.pullback.snd (I.subschemeι ≫ X.hom) (𝟙 S),
            fac_left s, fac_right s, fun {m} hm1 hm2 => by
              change m ≫ e = s.fst at hm1
              have h5 := congrArg (· ≫ ProjectiveSpace.toBase (Fin 2) S)
                (hm1.trans (fac_left s).symm)
              simpa [Category.assoc, he] using h5⟩)⟩ }
    let u : (Z[X,I] ⊗ 𝟙_ (Over S)).left ≅ C[X,I].subscheme :=
      ((Over.forget S).mapIso (ρ_ Z[X,I])) ≪≫ masterBlowupCentreSubschemeIso X I
    have hu : u.hom ≫ C[X,I].subschemeι = i := by
      apply Limits.pullback.hom_ext
      · change ((ρ_ Z[X,I]).hom.left ≫ (masterBlowupCentreSubschemeIso X I).hom) ≫
          C[X,I].subschemeι ≫ (fst X Pline[S]).left = i ≫ (fst X Pline[S]).left
        rw [Category.assoc, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst, hI_fst]
        rfl
      · change ((ρ_ Z[X,I]).hom.left ≫ (masterBlowupCentreSubschemeIso X I).hom) ≫
          C[X,I].subschemeι ≫ (snd X Pline[S]).left = i ≫ (snd X Pline[S]).left
        rw [Category.assoc, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd, hI_snd]
        have hcond := Limits.pullback.condition (f := I.subschemeι ≫ X.hom) (g := 𝟙 S)
        rw [← Category.assoc, ← Category.assoc]
        change (Limits.pullback.fst (I.subschemeι ≫ X.hom) (𝟙 S) ≫ I.subschemeι ≫ X.hom) ≫ _ = _
        rw [hcond, Category.comp_id]
    have hPB' : CategoryTheory.IsPullback e (g ≫ u.hom) σ C[X,I].subschemeι :=
      hPB.of_iso (Iso.refl _) (Iso.refl _) u (Iso.refl _)
        (by simp) (by simp) (by simp) (by simpa using hu.symm)
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι C[X,I]]
    exact (AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback C[X,I].subschemeι hPB').symm
  rw [hE, hKey]
  exact hCart

end HodgeAtoms.BlowupCoefficientRings
