module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.BlowUp.ProductCenter
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.BlowUp.Transform.StrictTransform
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Strict-transform comparison for the zero slice.

On the slice `X`, the centre `K` of the deformation blow-up pulls back to the
original ideal `I`, so the blow-up of `X` along `I` is the strict transform of
the slice in the blow-up along `K`, compatibly with the map to `X × ℙ¹`
through `slice`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.strict_transform_comparison"]
theorem HodgeAtoms.deformation_exceptional_bundle_strict_transform_comparison
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let slice : X ⟶ pullback fX p :=
      pullback.lift (𝟙 X) (fX ≫ zero) (by
        change 𝟙 X ≫ fX = (fX ≫ zero) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let J := slice.ker
    let K := I.comap (pullback.fst fX p) ⊔ J
    ∃ eS : I.blowUp ≅ (J.strictTransform K).subscheme,
      eS.hom ≫ (J.strictTransform K).subschemeι ≫ K.blowUpπ = I.blowUpπ ≫ slice := by
  extract_lets p slice J K
  obtain ⟨eX, heX, -, -⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_center_comparison I fX zero hzero
  have hfst : slice ≫ pullback.fst fX p = 𝟙 X := pullback.lift_fst _ _ _
  -- On the slice, the centre `K` is the original ideal `I`.
  have hcenter : I.comap eX.inv = K.comap J.subschemeι := by
    have hret : eX.inv = J.subschemeι ≫ pullback.fst fX p := by
      have hsec : eX.hom ≫ J.subschemeι ≫ pullback.fst fX p = 𝟙 X := by
        rw [← Category.assoc, heX, hfst]
      have hsec' : eX.hom ≫ (J.subschemeι ≫ pullback.fst fX p) = 𝟙 X := by
        rw [← Category.assoc]; exact hsec
      calc eX.inv
          = eX.inv ≫ 𝟙 X := (Category.comp_id _).symm
        _ = eX.inv ≫ (eX.hom ≫ (J.subschemeι ≫ pullback.fst fX p)) := by rw [hsec']
        _ = (eX.inv ≫ eX.hom) ≫ (J.subschemeι ≫ pullback.fst fX p) :=
            (Category.assoc _ _ _).symm
        _ = 𝟙 _ ≫ (J.subschemeι ≫ pullback.fst fX p) := by rw [eX.inv_hom_id]
        _ = J.subschemeι ≫ pullback.fst fX p := Category.id_comp _
    calc I.comap eX.inv
        = I.comap (J.subschemeι ≫ pullback.fst fX p) := by rw [hret]
      _ = (I.comap (pullback.fst fX p)).comap J.subschemeι :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = ((I.comap (pullback.fst fX p)).comap J.subschemeι ⊔
            J.comap J.subschemeι) := by
          rw [Scheme.IdealSheafData.comap_subschemeι_eq_bot, sup_bot_eq]
      _ = (I.comap (pullback.fst fX p) ⊔ J).comap J.subschemeι := by
          rw [← Scheme.IdealSheafData.comap_sup]
      _ = K.comap J.subschemeι := rfl
  have hblow : IsBlowUp (K.comap J.subschemeι) (I.blowUpπ ≫ eX.hom) := by
    rw [← hcenter]
    exact IsBlowUp.comp_iso (Scheme.IdealSheafData.blowUp.isBlowUp (I := I)) eX
  obtain ⟨eSt, heSt⟩ := exists_iso_strictTransform_subscheme
    (Scheme.IdealSheafData.blowUp.isBlowUp (I := K)) hblow
  -- Strict transform of the zero slice `X × {0}` is the blow-up of `X` along `I`.
  refine ⟨eSt, ?_⟩
  calc eSt.hom ≫ (J.strictTransform K).subschemeι ≫ K.blowUpπ
      = I.blowUpπ ≫ eX.hom ≫ J.subschemeι := heSt
    _ = I.blowUpπ ≫ slice := by rw [heX]
