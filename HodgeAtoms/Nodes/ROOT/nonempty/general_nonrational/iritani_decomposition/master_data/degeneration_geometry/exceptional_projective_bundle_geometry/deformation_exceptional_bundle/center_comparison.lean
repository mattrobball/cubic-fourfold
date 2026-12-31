module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.BlowUp.Transform.StrictTransform
public import Hironaka.Scheme.BlowUpSequence.Restrict
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.CategoryTheory.Sites.CommRingCat

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Deformation centre comparison for the zero slice.

The slice is the base change of the closed point `zero` along `fX`, so it is a
closed immersion and its kernel subscheme is canonically `X`.  Pulling the
centre `K` (the sum of the inverse-image ideal of `I` and the slice kernel)
back along the slice gives `I`, hence `K.subscheme` is canonically
`I.subscheme` over the projection to `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison"]
theorem HodgeAtoms.deformation_exceptional_bundle_center_comparison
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
    ∃ eX : X ≅ J.subscheme, eX.hom ≫ J.subschemeι = slice ∧
      ∃ eZ : K.subscheme ≅ I.subscheme,
        eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p := by
  extract_lets p slice J K
  -- The zero slice is the base change of the closed point `zero`.
  have hfst : slice ≫ pullback.fst fX p = 𝟙 X := pullback.lift_fst _ _ _
  have hslice_snd : slice ≫ pullback.snd fX p = fX ≫ zero := pullback.lift_snd _ _ _
  let ψ : X ⟶ pullback zero (pullback.snd fX p) :=
    pullback.lift fX slice hslice_snd.symm
  have hψ_fst : ψ ≫ pullback.fst zero (pullback.snd fX p) = fX := pullback.lift_fst _ _ _
  have hψ_snd : ψ ≫ pullback.snd zero (pullback.snd fX p) = slice := pullback.lift_snd _ _ _
  let φ : pullback zero (pullback.snd fX p) ⟶ X :=
    pullback.snd zero (pullback.snd fX p) ≫ pullback.fst fX p
  have hψφ : ψ ≫ φ = 𝟙 X := by
    unfold φ
    rw [← Category.assoc, hψ_snd, hfst]
  have hφ_fX : φ ≫ fX = pullback.fst zero (pullback.snd fX p) := by
    calc φ ≫ fX
        = pullback.snd zero (pullback.snd fX p) ≫ (pullback.fst fX p ≫ fX) := by
          unfold φ
          rw [Category.assoc]
      _ = pullback.snd zero (pullback.snd fX p) ≫ (pullback.snd fX p ≫ p) := by
          congr 1
          exact pullback.condition
      _ = (pullback.snd zero (pullback.snd fX p) ≫ pullback.snd fX p) ≫ p := by
          rw [Category.assoc]
      _ = (pullback.fst zero (pullback.snd fX p) ≫ zero) ≫ p := by
          rw [← pullback.condition]
      _ = pullback.fst zero (pullback.snd fX p) := by
          rw [Category.assoc, hzero, Category.comp_id]
  have hφψ : φ ≫ ψ = 𝟙 (pullback zero (pullback.snd fX p)) := by
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, hψ_fst]
      exact hφ_fX
    · rw [Category.id_comp, Category.assoc, hψ_snd]
      apply pullback.hom_ext
      · rw [Category.assoc, hfst, Category.comp_id]
      · rw [Category.assoc, hslice_snd, ← Category.assoc, hφ_fX, pullback.condition]
  haveI hψ_iso : IsIso ψ := ⟨φ, hψφ, hφψ⟩
  haveI hslice_cl : IsClosedImmersion slice := by
    rw [← hψ_snd]
    infer_instance
  -- `X` is the closed subscheme cut out by the kernel of the slice.
  have hJker : J.subschemeι.ker = slice.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
  have hXiso : IsIso (IsClosedImmersion.lift J.subschemeι slice hJker.le) :=
    IsClosedImmersion.isIso_lift J.subschemeι slice hJker
  let eX : X ≅ J.subscheme := asIso (IsClosedImmersion.lift J.subschemeι slice hJker.le)
  have heX : eX.hom ≫ J.subschemeι = slice :=
    IsClosedImmersion.lift_fac J.subschemeι slice hJker.le
  -- Pulling `K` back to the slice kills the slice ideal and leaves `I`.
  have hcomap_slice : K.comap slice = I := by
    have hbot : slice.ker.comap slice = ⊥ := by
      calc slice.ker.comap slice
          = J.comap (eX.hom ≫ J.subschemeι) := by rw [heX]
        _ = (J.comap J.subschemeι).comap eX.hom := by
            rw [Scheme.IdealSheafData.comap_comp]
        _ = ⊥ := by
            rw [Scheme.IdealSheafData.comap_subschemeι_eq_bot,
              Scheme.IdealSheafData.comap_bot]
    calc K.comap slice
        = (I.comap (pullback.fst fX p) ⊔ J).comap slice := rfl
      _ = (I.comap (pullback.fst fX p)).comap slice ⊔ J.comap slice :=
          Scheme.IdealSheafData.comap_sup _ _ _
      _ = I.comap (slice ≫ pullback.fst fX p) ⊔ J.comap slice := by
          rw [← Scheme.IdealSheafData.comap_comp]
      _ = I ⊔ ⊥ := by rw [hfst, Scheme.IdealSheafData.comap_id, hbot]
      _ = I := by rw [sup_bot_eq]
  -- The image of `Z` along the slice is the centre `Z × {0}`.
  have hmap : I.map slice = K := by
    rw [← hcomap_slice]
    exact map_comap_of_ker_le slice K le_sup_right
  have hιker : (I.subschemeι ≫ slice).ker = K := by
    simpa [Scheme.IdealSheafData.map] using hmap
  have hkerZ : K.subschemeι.ker = (I.subschemeι ≫ slice).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hιker]
  have hZiso : IsIso (IsClosedImmersion.lift K.subschemeι (I.subschemeι ≫ slice) hkerZ.le) :=
    IsClosedImmersion.isIso_lift K.subschemeι (I.subschemeι ≫ slice) hkerZ
  let eZinv : I.subscheme ≅ K.subscheme :=
    asIso (IsClosedImmersion.lift K.subschemeι (I.subschemeι ≫ slice) hkerZ.le)
  -- `Z × {0}`, cut out by `K`, is `Z` over the projection to `X`.
  let eZ : K.subscheme ≅ I.subscheme := eZinv.symm
  have heZ : eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p := by
    have hfac : eZinv.hom ≫ K.subschemeι = I.subschemeι ≫ slice :=
      IsClosedImmersion.lift_fac _ _ _
    have hfac' : eZinv.hom ≫ K.subschemeι ≫ pullback.fst fX p = I.subschemeι := by
      rw [← Category.assoc, hfac, Category.assoc, hfst, Category.comp_id]
    rw [Iso.symm_hom eZinv]
    rw [← hfac', ← Category.assoc, eZinv.inv_hom_id, Category.id_comp]
  exact ⟨eX, heX, eZ, heZ⟩
