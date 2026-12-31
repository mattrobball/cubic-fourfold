module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.BlowUp.Transform.StrictTransform
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.strict_transform_self
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.BlowUpSequence.Restrict
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChern.SubbundleZeroSchemeCartier

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- Step 1 of `HodgeAtoms.center_section_identification`: in the deformation to the
normal cone `W = Bl_{Z × {0}}(X × P¹)`, the strict transform of `Z × P¹` is `Z × P¹`
itself, and its scheme-theoretic intersection with the exceptional divisor `D̂` is
identified with the centre `Z × {0}`, over `X × P¹`. -/
@[blueprint "iritani_center_section_strict_transform_comparison"]
theorem HodgeAtoms.iritaniCenterSectionStrictTransformComparison
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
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
    let S := I.comap (pullback.fst fX p)
    let T := S.strictTransform K
    let E := K.exceptionalDivisor
    (∃ eT : T.subscheme ≅ S.subscheme,
      eT.hom ≫ S.subschemeι = T.subschemeι ≫ K.blowUpπ) ∧
    ∃ eInt : (T ⊔ E).subscheme ≅ K.subscheme,
      eInt.hom ≫ K.subschemeι = (T ⊔ E).subschemeι ≫ K.blowUpπ := by
  extract_lets p slice J K S T E
  have hsq : IsPullback slice fX (pullback.snd fX p) zero := by
    refine IsPullback.of_right
      (h₁₁ := slice) (h₁₂ := pullback.fst fX p)
      (v₁₁ := fX) (v₁₂ := pullback.snd fX p) (v₁₃ := fX)
      (h₂₁ := zero) (h₂₂ := p) ?_ ?_ (IsPullback.of_hasPullback fX p)
    · have houter : IsPullback (𝟙 X) fX fX (𝟙 _) := IsPullback.of_id_fst
      convert houter
      · exact pullback.lift_fst (𝟙 X) (fX ≫ zero) _
    · exact pullback.lift_snd (𝟙 X) (fX ≫ zero) _
  have hJeq : J = zero.ker.comap (pullback.snd fX p) :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback zero hsq
  have hKS : K.comap S.subschemeι =
      zero.ker.comap (S.subschemeι ≫ pullback.snd fX p) := by
    have hbotS : S.comap S.subschemeι = ⊥ :=
      Scheme.IdealSheafData.comap_subschemeι_eq_bot S
    calc K.comap S.subschemeι
        = (S ⊔ J).comap S.subschemeι := rfl
      _ = S.comap S.subschemeι ⊔ J.comap S.subschemeι :=
          Scheme.IdealSheafData.comap_sup _ _ _
      _ = J.comap S.subschemeι := by rw [hbotS, bot_sup_eq]
      _ = (zero.ker.comap (pullback.snd fX p)).comap S.subschemeι := by rw [hJeq]
      _ = zero.ker.comap (S.subschemeι ≫ pullback.snd fX p) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
  haveI hsmooth : SmoothOfRelativeDimension 1 p :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1 (T := Spec (.of ℂ))
  have hEC : zero.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      zero hzero).isEffectiveCartier
  have hInv0 : zero.ker.IsInvertible := by
    intro x
    obtain ⟨U, hxU, a, ha, hUa⟩ :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff zero.ker).mp hEC x
    exact ⟨U, hxU, a, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a).mp ha, hUa⟩
  haveI hflatZ : Flat (S.subschemeι ≫ pullback.snd fX p) := by
    have hflat : Flat (I.subschemeι ≫ fX) := by
      rw [hcompat]
      infer_instance
    haveI := hflat
    exact Scheme.IdealSheafData.flat_comap_subschemeι_comp_snd I fX p
  have hInv : (K.comap S.subschemeι).IsInvertible := by
    rw [hKS]
    exact Scheme.IdealSheafData.IsInvertible.comap_of_flat
      (S.subschemeι ≫ pullback.snd fX p) hInv0
  obtain ⟨eT, heT⟩ := HodgeAtoms.centerSectionStrictTransformSelf K S hInv
  -- The intersection `(T ⊔ E).subscheme` as a subscheme of `T.subscheme`.
  have hkerE : ((E.comap T.subschemeι).subschemeι ≫ T.subschemeι).ker = T ⊔ E := by
    have hcomap : (T ⊔ E).comap T.subschemeι = E.comap T.subschemeι := by
      rw [Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.comap_subschemeι_eq_bot, bot_sup_eq]
    calc ((E.comap T.subschemeι).subschemeι ≫ T.subschemeι).ker
        = (E.comap T.subschemeι).map T.subschemeι := rfl
      _ = ((T ⊔ E).comap T.subschemeι).map T.subschemeι := by rw [hcomap]
      _ = T ⊔ E := map_comap_of_ker_le T.subschemeι (T ⊔ E) (by
          rw [Scheme.IdealSheafData.ker_subschemeι]; exact le_sup_left)
  have hkerE' : (T ⊔ E).subschemeι.ker ≤
      ((E.comap T.subschemeι).subschemeι ≫ T.subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hkerE]
  haveI hiso1 : IsIso (IsClosedImmersion.lift (T ⊔ E).subschemeι
      ((E.comap T.subschemeι).subschemeι ≫ T.subschemeι) hkerE') :=
    IsClosedImmersion.isIso_lift _ _ (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hkerE])
  let e1 : (E.comap T.subschemeι).subscheme ≅ (T ⊔ E).subscheme :=
    asIso (IsClosedImmersion.lift (T ⊔ E).subschemeι
      ((E.comap T.subschemeι).subschemeι ≫ T.subschemeι) hkerE')
  have he1 : e1.hom ≫ (T ⊔ E).subschemeι =
      (E.comap T.subschemeι).subschemeι ≫ T.subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  -- Transport along `eT`: for an isomorphism, `map` along the inverse is `comap`.
  have hmapinv : ∀ A : S.subscheme.IdealSheafData,
      A.map eT.inv = A.comap eT.hom := by
    intro A
    simp [Stacks.AlgebraicGeometry.Scheme.IdealSheafData.map_eq_comap_inv A eT.inv]
  have hker2 : ((K.comap S.subschemeι).subschemeι ≫ eT.inv).ker =
      E.comap T.subschemeι := by
    calc ((K.comap S.subschemeι).subschemeι ≫ eT.inv).ker
        = (K.comap S.subschemeι).map eT.inv := rfl
      _ = (K.comap S.subschemeι).comap eT.hom := hmapinv _
      _ = K.comap (eT.hom ≫ S.subschemeι) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = K.comap (T.subschemeι ≫ K.blowUpπ) := by rw [heT]
      _ = (K.comap K.blowUpπ).comap T.subschemeι :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = E.comap T.subschemeι := rfl
  have hker2' : (E.comap T.subschemeι).subschemeι.ker ≤
      ((K.comap S.subschemeι).subschemeι ≫ eT.inv).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hker2]
  haveI hiso2 : IsIso (IsClosedImmersion.lift (E.comap T.subschemeι).subschemeι
      ((K.comap S.subschemeι).subschemeι ≫ eT.inv) hker2') :=
    IsClosedImmersion.isIso_lift _ _ (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hker2])
  let e2 : (K.comap S.subschemeι).subscheme ≅ (E.comap T.subschemeι).subscheme :=
    asIso (IsClosedImmersion.lift (E.comap T.subschemeι).subschemeι
      ((K.comap S.subschemeι).subschemeι ≫ eT.inv) hker2')
  have he2 : e2.hom ≫ (E.comap T.subschemeι).subschemeι =
      (K.comap S.subschemeι).subschemeι ≫ eT.inv :=
    IsClosedImmersion.lift_fac _ _ _
  -- The centre inside `Z × P¹` is the centre itself.
  have hker3 : ((K.comap S.subschemeι).subschemeι ≫ S.subschemeι).ker = K := by
    calc ((K.comap S.subschemeι).subschemeι ≫ S.subschemeι).ker
        = (K.comap S.subschemeι).map S.subschemeι := rfl
      _ = K := map_comap_of_ker_le S.subschemeι K (by
          rw [Scheme.IdealSheafData.ker_subschemeι]; exact le_sup_left)
  have hker3' : K.subschemeι.ker ≤
      ((K.comap S.subschemeι).subschemeι ≫ S.subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hker3]
  haveI hiso3 : IsIso (IsClosedImmersion.lift K.subschemeι
      ((K.comap S.subschemeι).subschemeι ≫ S.subschemeι) hker3') :=
    IsClosedImmersion.isIso_lift _ _ (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hker3])
  let e3 : (K.comap S.subschemeι).subscheme ≅ K.subscheme :=
    asIso (IsClosedImmersion.lift K.subschemeι
      ((K.comap S.subschemeι).subschemeι ≫ S.subschemeι) hker3')
  have he3 : e3.hom ≫ K.subschemeι =
      (K.comap S.subschemeι).subschemeι ≫ S.subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  have he2' : e2.inv ≫ (K.comap S.subschemeι).subschemeι =
      (E.comap T.subschemeι).subschemeι ≫ eT.hom := by
    calc e2.inv ≫ (K.comap S.subschemeι).subschemeι
        = e2.inv ≫ ((K.comap S.subschemeι).subschemeι ≫ eT.inv) ≫ eT.hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = e2.inv ≫ e2.hom ≫ (E.comap T.subschemeι).subschemeι ≫ eT.hom := by
          rw [← he2]
          simp only [Category.assoc]
      _ = (E.comap T.subschemeι).subschemeι ≫ eT.hom := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let eInt : (T ⊔ E).subscheme ≅ K.subscheme := e1.symm ≪≫ e2.symm ≪≫ e3
  refine ⟨⟨eT, heT⟩, eInt, ?_⟩
  calc eInt.hom ≫ K.subschemeι
      = (e1.inv ≫ (e2.inv ≫ e3.hom)) ≫ K.subschemeι := rfl
    _ = e1.inv ≫ e2.inv ≫ e3.hom ≫ K.subschemeι := by
        simp only [Category.assoc]
    _ = e1.inv ≫ e2.inv ≫ (K.comap S.subschemeι).subschemeι ≫ S.subschemeι := by
        rw [he3]
    _ = e1.inv ≫ (e2.inv ≫ (K.comap S.subschemeι).subschemeι) ≫ S.subschemeι := by
        simp only [Category.assoc]
    _ = e1.inv ≫ ((E.comap T.subschemeι).subschemeι ≫ eT.hom) ≫ S.subschemeι := by
        rw [he2']
    _ = e1.inv ≫ (E.comap T.subschemeι).subschemeι ≫ (eT.hom ≫ S.subschemeι) := by
        simp only [Category.assoc]
    _ = e1.inv ≫ (E.comap T.subschemeι).subschemeι ≫
        (T.subschemeι ≫ K.blowUpπ) := by
        rw [heT]
    _ = e1.inv ≫ ((E.comap T.subschemeι).subschemeι ≫ T.subschemeι) ≫
        K.blowUpπ := by
        simp only [Category.assoc]
    _ = e1.inv ≫ (e1.hom ≫ (T ⊔ E).subschemeι) ≫ K.blowUpπ := by
        rw [← he1]
    _ = (e1.inv ≫ e1.hom) ≫ (T ⊔ E).subschemeι ≫ K.blowUpπ := by
        simp only [Category.assoc]
    _ = (T ⊔ E).subschemeι ≫ K.blowUpπ := by
        rw [Iso.inv_hom_id, Category.id_comp]
