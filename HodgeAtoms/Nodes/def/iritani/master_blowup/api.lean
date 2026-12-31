module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import all HodgeAtoms.Nodes.«def».iritani.master_blowup
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

universe u

/-- The underlying scheme of `masterBlowup X I` is `(masterBlowupCentre X I).blowUp`. -/
theorem masterBlowup_left {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowup X I).left = (masterBlowupCentre X I).blowUp := by
  rfl

/-- The structure morphism of `masterBlowup X I` over `S` factors through the canonical blowdown
`masterBlowupBlowdown X I` to `X ×_S ℙ¹_S`. -/
theorem masterBlowup_hom {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowup X I).hom =
      (masterBlowupBlowdown X I).left ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
  (Over.w (masterBlowupBlowdown X I)).symm

/-- The underlying scheme morphism of `masterBlowupBlowdown X I` is `(masterBlowupCentre X I).blowUpπ`,
transported along `masterBlowup_left`. -/
theorem masterBlowupBlowdown_left {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowupBlowdown X I).left =
      eqToHom (masterBlowup_left X I) ≫ (masterBlowupCentre X I).blowUpπ := by
  change (masterBlowupCentre X I).blowUpπ = 𝟙 _ ≫ (masterBlowupCentre X I).blowUpπ
  simp

/-- The underlying scheme morphism of `masterBlowupExceptionalι X I` is
`(masterBlowupCentre X I).exceptionalDivisor.subschemeι`, transported along `masterBlowup_left`. -/
theorem masterBlowupExceptionalι_left {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowupExceptionalι X I).left =
      (masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
        eqToHom (masterBlowup_left X I).symm := by
  change (masterBlowupCentre X I).exceptionalDivisor.subschemeι =
    (masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫ 𝟙 _
  simp

/-- Properness of `(masterBlowup X I).hom` transfers to the blowup structure morphism
`(masterBlowupCentre X I).blowUpπ ≫ (X ×_S ℙ¹_S).hom`. -/
theorem masterBlowup_blowUpπ_comp_hom_isProper {S : Scheme.{u}} (X : Over S)
    (I : X.left.IdealSheafData) [IsProper (masterBlowup X I).hom] :
    IsProper ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) := by
  have h : (masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
      eqToHom (masterBlowup_left X I).symm ≫ (masterBlowup X I).hom := by
    rw [masterBlowup_hom, masterBlowupBlowdown_left, ← Category.assoc, ← Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [h]
  infer_instance

/-- Canonical isomorphism over `S` between `masterBlowup X I` and the blowup
`Bl_{C(X, I)}(X ×_S ℙ¹_S)` equipped with its composite structure morphism to `S`. -/
def masterBlowupIso {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    masterBlowup X I ≅
      Over.mk ((masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
  Over.isoMk (eqToIso (masterBlowup_left X I)) (by
    change eqToHom (masterBlowup_left X I) ≫
      ((masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) = (masterBlowup X I).hom
    rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])

/-- The underlying morphism of `(masterBlowupIso X I).hom` is `eqToHom (masterBlowup_left X I)`. -/
theorem masterBlowupIso_hom_left {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowupIso X I).hom.left = eqToHom (masterBlowup_left X I) := by
  rfl

/-- The underlying morphism of `(masterBlowupIso X I).inv` is `eqToHom (masterBlowup_left X I).symm`. -/
theorem masterBlowupIso_inv_left {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowupIso X I).inv.left = eqToHom (masterBlowup_left X I).symm := by
  rfl

/-- Under `masterBlowupIso`, the canonical blowdown `masterBlowupBlowdown X I` corresponds to
the blowup projection `C(X, I).blowUpπ` over `S`. -/
theorem masterBlowupIso_hom_comp_blowdown {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowupIso X I).hom ≫
      (Over.homMk (masterBlowupCentre X I).blowUpπ rfl :
        Over.mk ((masterBlowupCentre X I).blowUpπ ≫
          (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) ⟶
          X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) =
      masterBlowupBlowdown X I := by
  apply Over.OverMorphism.ext
  simp [masterBlowupIso_hom_left, masterBlowupBlowdown_left]

/-- Under `masterBlowupIso`, `masterBlowupExceptionalι X I` corresponds to the exceptional divisor
immersion `C(X, I).exceptionalDivisor.subschemeι` over `S`. -/
theorem masterBlowupExceptionalι_comp_iso {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom =
      (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
        Over.mk ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
          (masterBlowupCentre X I).blowUpπ ≫
          (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) ⟶
          Over.mk ((masterBlowupCentre X I).blowUpπ ≫
            (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)) := by
  apply Over.OverMorphism.ext
  simp [masterBlowupIso_hom_left, masterBlowupExceptionalι_left]

/-- Canonical isomorphism between the closed subscheme `I.subscheme` of `X` and the closed
subscheme cut out by `masterBlowupCentre X I` inside `X ×_S ℙ¹_S`. -/
def masterBlowupCentreSubschemeIso {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    I.subscheme ≅ (masterBlowupCentre X I).subscheme :=
  let Z : Over S := Over.mk (I.subschemeι ≫ X.hom)
  let Pline : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let jOver : Z ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline :=
    (Over.homMk I.subschemeι rfl : Z ⟶ X) ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)
  have hSec : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
    exact Scheme.Hom.isClosedImmersion_of_comp_eq_id _
      (by simpa using Over.w (scalingActionEndpoint (B := S) (0 : Fin 2)))
  have hj : IsClosedImmersion jOver.left := by
    have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      (inferInstance : MorphismProperty.IsMultiplicative @IsClosedImmersion).toIsStableUnderComposition
    have e1 : Z.hom = I.subschemeι ≫ X.hom := rfl
    have e2 : (𝟙_ (Over S)).hom = (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ Pline.hom := by
      simpa [Pline] using (Over.w (scalingActionEndpoint (B := S) (0 : Fin 2))).symm
    change IsClosedImmersion ((Over.homMk I.subschemeι rfl : Z ⟶ X) ⊗ₘ
      scalingActionEndpoint (B := S) (0 : Fin 2)).left
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (inferInstance : IsClosedImmersion I.subschemeι) hSec e1 e2
  ((Over.forget S).mapIso (ρ_ Z).symm) ≪≫
    @asIso _ _ _ _ jOver.left.toImage (@IsClosedImmersion.instIsIsoSchemeToImage _ _ jOver.left hj)

/-- Under `masterBlowupCentreSubschemeIso`, the first projection of `X ×_S ℙ¹_S` to `X` recovers
the closed immersion `I.subschemeι`. -/
theorem masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst
    {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowupCentreSubschemeIso X I).hom ≫ (masterBlowupCentre X I).subschemeι ≫
      (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).left = I.subschemeι := by
  let Z : Over S := Over.mk (I.subschemeι ≫ X.hom)
  let Pline : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let jOver : Z ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline :=
    (Over.homMk I.subschemeι rfl : Z ⟶ X) ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)
  dsimp only [masterBlowupCentreSubschemeIso]
  change ((ρ_ Z).inv.left ≫ jOver.left.toImage) ≫ jOver.left.ker.subschemeι ≫ (fst X Pline).left =
    I.subschemeι
  rw [Category.assoc, ← Category.assoc jOver.left.toImage, Scheme.Hom.toImage_imageι]
  have h1 : (ρ_ Z).inv ≫ jOver ≫ fst X Pline = (Over.homMk I.subschemeι rfl : Z ⟶ X) := by
    simp [jOver]
  exact congrArg CommaMorphism.left h1

/-- Under `masterBlowupCentreSubschemeIso`, the second projection of `X ×_S ℙ¹_S` to `ℙ¹_S`
factors through the zero endpoint `0 : S → ℙ¹_S`. -/
theorem masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd
    {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowupCentreSubschemeIso X I).hom ≫ (masterBlowupCentre X I).subschemeι ≫
      (snd X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).left =
      I.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
  let Z : Over S := Over.mk (I.subschemeι ≫ X.hom)
  let Pline : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let jOver : Z ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline :=
    (Over.homMk I.subschemeι rfl : Z ⟶ X) ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)
  dsimp only [masterBlowupCentreSubschemeIso]
  change ((ρ_ Z).inv.left ≫ jOver.left.toImage) ≫ jOver.left.ker.subschemeι ≫ (snd X Pline).left =
    I.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  rw [Category.assoc, ← Category.assoc jOver.left.toImage, Scheme.Hom.toImage_imageι]
  have h2 : (ρ_ Z).inv ≫ jOver ≫ snd X Pline =
      toUnit Z ≫ scalingActionEndpoint (B := S) (0 : Fin 2) := by
    simp [jOver]
  have h2' := congrArg CommaMorphism.left h2
  simpa [Z, Category.assoc] using h2'

end HodgeAtoms
