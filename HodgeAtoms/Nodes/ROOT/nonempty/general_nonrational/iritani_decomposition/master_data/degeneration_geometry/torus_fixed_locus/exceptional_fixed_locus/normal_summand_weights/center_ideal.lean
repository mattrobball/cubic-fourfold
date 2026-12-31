module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.AffineOfFiniteSurjection

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- For a scheme `X` over `Spec ℂ`, an ideal sheaf `Z` on `X`, and the endpoint zero section
`zero : Spec ℂ ⟶ ℙ¹`, the product closed immersion `i : Z ×_ℂ {0} ↪ X ×_ℂ ℙ¹` is cut out by
`Z.comap (pr₁) ⊔ slice.ker`, the sum of the inverse image of `Z` and the kernel of the zero slice. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.center_ideal"]
theorem normalSummandWeightsCenterIdeal
    (X : Over S)
    (Z : X.left.IdealSheafData) :
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y : Over S := X ⊗ P
    let Zover : Over S := Over.mk (Z.subschemeι ≫ X.hom)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ X ⊗ P :=
      Over.homMk Z.subschemeι rfl ⊗ₘ scalingActionEndpoint 0
    let zero : S ⟶ ProjectiveSpace (Fin 2) S := (scalingActionEndpoint (0 : Fin 2)).left
    let p := ProjectiveSpace.toBase (Fin 2) S
    let slice : X.left ⟶ pullback X.hom p :=
      pullback.lift (𝟙 X.left) (X.hom ≫ zero) (by
        change 𝟙 X.left ≫ X.hom = (X.hom ≫ zero) ≫ ProjectiveSpace.toBase (Fin 2) S
        rw [Category.id_comp, Category.assoc]
        have hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
          (scalingActionEndpoint (B := S) (0 : Fin 2)).w
        rw [hzero, Category.comp_id])
    let J := slice.ker
    let K : Y.left.IdealSheafData := Z.comap (pullback.fst X.hom p) ⊔ J
    i.left.ker = K := by
  intro P Y Zover i zero p slice J K
  haveI : IsClosedImmersion zero :=
    TauCeti.isClosedImmersion_section (scalingActionEndpoint (B := S) (0 : Fin 2))
  have hzero : zero ≫ p = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  have hslice_fst : slice ≫ pullback.fst X.hom p = 𝟙 X.left :=
    pullback.lift_fst _ _ _
  have hslice_snd : slice ≫ pullback.snd X.hom p = X.hom ≫ zero :=
    pullback.lift_snd _ _ _
  -- The product source is `Z ×_S S`, isomorphic to `Z`.
  haveI : IsIso (pullback.fst Zover.hom (𝟙 S)) :=
    Stacks.CategoryTheory.Limits.isIso_pullback_fst_id Zover.hom
  let e : (Zover ⊗ 𝟙_ (Over S)).left ≅ Z.subscheme :=
    { hom := pullback.fst Zover.hom (𝟙 S)
      inv := CategoryTheory.inv (pullback.fst Zover.hom (𝟙 S))
      hom_inv_id := IsIso.hom_inv_id (pullback.fst Zover.hom (𝟙 S))
      inv_hom_id := IsIso.inv_hom_id (pullback.fst Zover.hom (𝟙 S)) }
  have hslice_fst_P : slice ≫ pullback.fst X.hom P.hom = 𝟙 X.left := hslice_fst
  have hslice_snd_P : slice ≫ pullback.snd X.hom P.hom = X.hom ≫ zero := hslice_snd
  have hfac_fst : i.left ≫ pullback.fst X.hom P.hom = e.hom ≫ Z.subschemeι := by
    have h := CategoryTheory.Over.tensorHom_left_fst (X := S) (fS := X.hom) (fU := P.hom)
      (R := Zover) (T := 𝟙_ (Over S))
      (f := (Over.homMk Z.subschemeι rfl : Zover ⟶ X))
      (g := (scalingActionEndpoint (B := S) (0 : Fin 2) : 𝟙_ (Over S) ⟶ P))
    simpa [i, e, Over.homMk_left] using h
  have hsnd_eq : pullback.snd Zover.hom (𝟙 S) = e.hom ≫ (Z.subschemeι ≫ X.hom) := by
    change pullback.snd Zover.hom (𝟙 S) = e.hom ≫ Zover.hom
    rw [show e.hom = pullback.fst Zover.hom (𝟙 S) from rfl]
    rw [pullback.condition]
    simp
  have hfac_snd : i.left ≫ pullback.snd X.hom P.hom =
      e.hom ≫ (Z.subschemeι ≫ X.hom) ≫ zero := by
    have h := CategoryTheory.Over.tensorHom_left_snd (X := S) (fS := X.hom) (fU := P.hom)
      (R := Zover) (T := 𝟙_ (Over S))
      (f := (Over.homMk Z.subschemeι rfl : Zover ⟶ X))
      (g := (scalingActionEndpoint (B := S) (0 : Fin 2) : 𝟙_ (Over S) ⟶ P))
    have h' : i.left ≫ pullback.snd X.hom P.hom = pullback.snd Zover.hom (𝟙 S) ≫ zero := h
    rw [h']
    simpa [Category.assoc] using congrArg (fun f => f ≫ zero) hsnd_eq
  have hfac : i.left = e.hom ≫ (Z.subschemeι ≫ slice) := by
    apply pullback.hom_ext
    · rw [hfac_fst]
      simp only [Category.assoc, hslice_fst_P, Category.comp_id]
    · rw [hfac_snd]
      simp only [Category.assoc, hslice_snd_P]
  have hker_e : i.left.ker = (Z.subschemeι ≫ slice).ker := by
    rw [hfac, Scheme.Hom.ker_comp]
    have hbot : (e.hom).ker = ⊥ := Scheme.Hom.ker_eq_bot e.hom
    rw [hbot, Scheme.IdealSheafData.map_bot]
  -- The zero slice is the base change of the closed point `zero`, so it is a closed immersion.
  obtain ⟨eX, heX, _⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_center_comparison (I := Z) (fX := X.hom) zero hzero
  have hslice_eq : slice = eX.hom ≫ J.subschemeι := heX.symm
  haveI hslice_cl : IsClosedImmersion slice := by
    rw [hslice_eq]
    infer_instance
  have hbot_slice : slice.ker.comap slice = ⊥ := by
    change J.comap slice = ⊥
    rw [hslice_eq]
    calc J.comap (eX.hom ≫ J.subschemeι)
        = (J.comap J.subschemeι).comap eX.hom := by
          rw [Scheme.IdealSheafData.comap_comp]
      _ = (⊥ : J.subscheme.IdealSheafData).comap eX.hom := by
          rw [Scheme.IdealSheafData.comap_subschemeι_eq_bot]
      _ = ⊥ := by rw [Scheme.IdealSheafData.comap_bot]
  have hcomap_slice : K.comap slice = Z := by
    calc K.comap slice
        = (Z.comap (pullback.fst X.hom p) ⊔ J).comap slice := rfl
      _ = (Z.comap (pullback.fst X.hom p)).comap slice ⊔ J.comap slice :=
          Scheme.IdealSheafData.comap_sup _ _ _
      _ = Z.comap (slice ≫ pullback.fst X.hom p) ⊔ J.comap slice := by
          rw [← Scheme.IdealSheafData.comap_comp]
      _ = Z.comap (𝟙 X.left) ⊔ ⊥ := by rw [hslice_fst, hbot_slice]
      _ = Z := by rw [Scheme.IdealSheafData.comap_id, sup_bot_eq]
  have hmap : Z.map slice = K := by
    rw [← hcomap_slice]
    exact AlgebraicGeometry.map_comap_of_ker_le slice K le_sup_right
  have hιker : (Z.subschemeι ≫ slice).ker = K := by
    simpa [Scheme.IdealSheafData.map] using hmap
  rw [hker_e, hιker]

end HodgeAtoms
