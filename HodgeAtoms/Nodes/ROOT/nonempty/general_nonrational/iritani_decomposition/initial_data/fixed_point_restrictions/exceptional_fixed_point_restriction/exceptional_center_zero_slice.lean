module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Hironaka.Scheme.BlowUpSequence.Restrict
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChern.SubbundleZeroSchemeCartier

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "J[" X "," I "]" =>
  ((Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline)
local notation "slice0[" X "," I "]" =>
  CartesianMonoidalCategory.lift (𝟙 Z[X,I])
    (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2))

/-- The zero slice of the strict-transform lift to the master blowup is the
centre component: both maps factor through the scheme-theoretic intersection
of the strict transform of `Z × ℙ¹` with the exceptional divisor, which is
the centre subscheme over `X × ℙ¹`. -/
@[blueprint "exceptional_center_zero_slice"]
theorem exceptionalCenterZeroSlice
    {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (liftS : (Z[X,I] ⊗ Pline).left ⟶ (C[X,I]).blowUp)
    (hliftOver : liftS ≫ (C[X,I]).blowUpπ = (J[X,I]).left)
    (hcomap : (C[X,I]).comap (J[X,I]).left = (slice0[X,I]).left.ker)
    (hexcS : (C[X,I]).exceptionalDivisor.comap liftS = (slice0[X,I]).left.ker)
    (hjClosed : IsClosedImmersion (J[X,I]).left)
    (hσClosed : IsClosedImmersion (slice0[X,I]).left)
    (eT : (((J[X,I]).left.ker).strictTransform (C[X,I])).subscheme ≅
      ((J[X,I]).left.ker).subscheme)
    (heT : eT.hom ≫ ((J[X,I]).left.ker).subschemeι =
      (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι ≫
        (C[X,I]).blowUpπ)
    (hc0fact : (slice0[X,I]).left ≫ (J[X,I]).left =
      (masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι)
    (hliftSClosed : IsClosedImmersion liftS)
    (hliftSFac : ∃ pref : (Z[X,I] ⊗ Pline).left ⟶
      (((J[X,I]).left.ker).strictTransform (C[X,I])).subscheme,
      liftS = pref ≫ (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι) :
    (slice0[X,I]).left ≫ liftS =
      g.centerComponent.left ≫ eqToHom (masterBlowup_left X I) := by
  have hJleC : ((J[X,I]).left.ker) ≤ (C[X,I]) := by
    have h1 : ((C[X,I]).comap (J[X,I]).left).map (J[X,I]).left =
        (C[X,I]) ⊔ ((J[X,I]).left.ker) :=
      Scheme.IdealSheafData.map_comap_of_isClosedImmersion _ _
    rw [hcomap] at h1
    have h2 : ((slice0[X,I]).left.ker).map (J[X,I]).left = (C[X,I]) := by
      rw [← Scheme.Hom.ker_comp, hc0fact, Scheme.Hom.ker_comp_of_isIso,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [h2] at h1
    exact le_sup_right.trans_eq h1.symm
  have hkerE : (((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
      (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).ker =
      ((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔ (C[X,I]).exceptionalDivisor := by
    have hcomap' : ((((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
          (C[X,I]).exceptionalDivisor).comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι) =
        (C[X,I]).exceptionalDivisor.comap
          (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι := by
      rw [Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.comap_subschemeι_eq_bot, bot_sup_eq]
    calc (((C[X,I]).exceptionalDivisor.comap
            (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
          (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).ker
        = ((C[X,I]).exceptionalDivisor.comap
            (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).map
          (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι := rfl
      _ = ((((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔ (C[X,I]).exceptionalDivisor).comap
            (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).map
          (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι := by rw [← hcomap']
      _ = ((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔ (C[X,I]).exceptionalDivisor :=
        AlgebraicGeometry.map_comap_of_ker_le _ _ (by
          rw [Scheme.IdealSheafData.ker_subschemeι]; exact le_sup_left)
  have hkerE' : (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor).subschemeι.ker ≤
      (((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hkerE]
  haveI hiso1 : IsIso (IsClosedImmersion.lift
      (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔ (C[X,I]).exceptionalDivisor).subschemeι
      (((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι) hkerE') :=
    IsClosedImmersion.isIso_lift _ _ (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hkerE])
  let e1 : ((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subscheme ≅
      (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔ (C[X,I]).exceptionalDivisor).subscheme :=
    asIso (IsClosedImmersion.lift _ _ hkerE')
  have he1 : e1.hom ≫ (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor).subschemeι =
      ((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  have hmapinv : ∀ A : ((J[X,I]).left.ker).subscheme.IdealSheafData,
      A.map eT.inv = A.comap eT.hom := by
    intro A
    simp [Stacks.AlgebraicGeometry.Scheme.IdealSheafData.map_eq_comap_inv A eT.inv]
  have hker2 : (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ eT.inv).ker =
      (C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι := by
    calc (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ eT.inv).ker
        = ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).map eT.inv := rfl
      _ = ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).comap eT.hom := hmapinv _
      _ = (C[X,I]).comap (eT.hom ≫ ((J[X,I]).left.ker).subschemeι) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = (C[X,I]).comap ((((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι ≫
            (C[X,I]).blowUpπ) := by rw [heT]
      _ = ((C[X,I]).comap (C[X,I]).blowUpπ).comap
            (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = (C[X,I]).exceptionalDivisor.comap
            (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι := rfl
  have hker2' : ((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι.ker ≤
      (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ eT.inv).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hker2]
  haveI hiso2 : IsIso (IsClosedImmersion.lift
      ((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι
      (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ eT.inv) hker2') :=
    IsClosedImmersion.isIso_lift _ _ (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hker2])
  let e2 : ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subscheme ≅
      ((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subscheme :=
    asIso (IsClosedImmersion.lift _ _ hker2')
  have he2 : e2.hom ≫ ((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι =
      ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ eT.inv :=
    IsClosedImmersion.lift_fac _ _ _
  have hker3 : (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫
      ((J[X,I]).left.ker).subschemeι).ker = (C[X,I]) := by
    calc (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ ((J[X,I]).left.ker).subschemeι).ker
        = ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).map ((J[X,I]).left.ker).subschemeι := rfl
      _ = (C[X,I]) := AlgebraicGeometry.map_comap_of_ker_le
          ((J[X,I]).left.ker).subschemeι (C[X,I]) (by
          rw [Scheme.IdealSheafData.ker_subschemeι]; exact hJleC)
  have hker3' : (C[X,I]).subschemeι.ker ≤
      (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ ((J[X,I]).left.ker).subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hker3]
  haveI hiso3 : IsIso (IsClosedImmersion.lift (C[X,I]).subschemeι
      (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ ((J[X,I]).left.ker).subschemeι) hker3') :=
    IsClosedImmersion.isIso_lift _ _ (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hker3])
  let e3 : ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subscheme ≅ (C[X,I]).subscheme :=
    asIso (IsClosedImmersion.lift _ _ hker3')
  have he3 : e3.hom ≫ (C[X,I]).subschemeι =
      ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ ((J[X,I]).left.ker).subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  have he2' : e2.inv ≫ ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι =
      ((C[X,I]).exceptionalDivisor.comap
        (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫ eT.hom := by
    calc e2.inv ≫ ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι
        = e2.inv ≫ (((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫ eT.inv) ≫
            eT.hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = e2.inv ≫ e2.hom ≫ ((C[X,I]).exceptionalDivisor.comap
            (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
            eT.hom := by
          rw [← he2]
          simp only [Category.assoc]
      _ = ((C[X,I]).exceptionalDivisor.comap
            (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
            eT.hom := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let eInt : (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor).subscheme ≅ (C[X,I]).subscheme :=
    e1.symm ≪≫ e2.symm ≪≫ e3
  have heInt : eInt.hom ≫ (C[X,I]).subschemeι =
      (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor).subschemeι ≫ (C[X,I]).blowUpπ := by
    calc eInt.hom ≫ (C[X,I]).subschemeι
        = (e1.inv ≫ (e2.inv ≫ e3.hom)) ≫ (C[X,I]).subschemeι := rfl
      _ = e1.inv ≫ e2.inv ≫ e3.hom ≫ (C[X,I]).subschemeι := by
          simp only [Category.assoc]
      _ = e1.inv ≫ e2.inv ≫ ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι ≫
            ((J[X,I]).left.ker).subschemeι := by rw [he3]
      _ = e1.inv ≫ (e2.inv ≫ ((C[X,I]).comap ((J[X,I]).left.ker).subschemeι).subschemeι) ≫
            ((J[X,I]).left.ker).subschemeι := by simp only [Category.assoc]
      _ = e1.inv ≫ (((C[X,I]).exceptionalDivisor.comap
              (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
              eT.hom) ≫ ((J[X,I]).left.ker).subschemeι := by rw [he2']
      _ = e1.inv ≫ ((C[X,I]).exceptionalDivisor.comap
              (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
            (eT.hom ≫ ((J[X,I]).left.ker).subschemeι) := by simp only [Category.assoc]
      _ = e1.inv ≫ ((C[X,I]).exceptionalDivisor.comap
              (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
            ((((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι ≫
              (C[X,I]).blowUpπ) := by rw [heT]
      _ = e1.inv ≫ (((C[X,I]).exceptionalDivisor.comap
              (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι).subschemeι ≫
            (((J[X,I]).left.ker).strictTransform (C[X,I])).subschemeι) ≫
            (C[X,I]).blowUpπ := by simp only [Category.assoc]
      _ = e1.inv ≫ (e1.hom ≫ (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
              (C[X,I]).exceptionalDivisor).subschemeι) ≫
            (C[X,I]).blowUpπ := by rw [← he1]
      _ = (e1.inv ≫ e1.hom) ≫
            (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
              (C[X,I]).exceptionalDivisor).subschemeι ≫
            (C[X,I]).blowUpπ := by simp only [Category.assoc]
      _ = (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
            (C[X,I]).exceptionalDivisor).subschemeι ≫
            (C[X,I]).blowUpπ := by
          rw [Iso.inv_hom_id, Category.id_comp]
  -- factor the slice map and the centre component through the intersection
  haveI hmSClosed : IsClosedImmersion ((slice0[X,I]).left ≫ liftS) := by
    haveI : IsClosedImmersion (slice0[X,I]).left := hσClosed
    haveI : IsClosedImmersion liftS := hliftSClosed
    infer_instance
  obtain ⟨pref, hpref⟩ := hliftSFac
  have hsupcomap : (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor).comap
      ((slice0[X,I]).left ≫ liftS) = ⊥ := by
    have hT : (((J[X,I]).left.ker).strictTransform (C[X,I])).comap
        ((slice0[X,I]).left ≫ liftS) = ⊥ := by
      calc (((J[X,I]).left.ker).strictTransform (C[X,I])).comap
            ((slice0[X,I]).left ≫ liftS)
          = ((((J[X,I]).left.ker).strictTransform (C[X,I])).comap liftS).comap
            (slice0[X,I]).left :=
          (Scheme.IdealSheafData.comap_comp (((J[X,I]).left.ker).strictTransform (C[X,I])) (slice0[X,I]).left liftS)
        _ = ⊥ := by
            rw [hpref, Scheme.IdealSheafData.comap_comp,
              Scheme.IdealSheafData.comap_subschemeι_eq_bot,
              Scheme.IdealSheafData.comap_bot,
              Scheme.IdealSheafData.comap_bot]
    have hE : (C[X,I]).exceptionalDivisor.comap
        ((slice0[X,I]).left ≫ liftS) = ⊥ := by
      calc (C[X,I]).exceptionalDivisor.comap
            ((slice0[X,I]).left ≫ liftS)
          = ((C[X,I]).exceptionalDivisor.comap liftS).comap
            (slice0[X,I]).left :=
          (Scheme.IdealSheafData.comap_comp (C[X,I]).exceptionalDivisor (slice0[X,I]).left liftS)
        _ = ((slice0[X,I]).left.ker).comap (slice0[X,I]).left := by
            rw [hexcS]
        _ = ⊥ := Scheme.Hom.comap_ker_self _
    rw [Scheme.IdealSheafData.comap_sup (((J[X,I]).left.ker).strictTransform (C[X,I])) (C[X,I]).exceptionalDivisor ((slice0[X,I]).left ≫ liftS), hT, hE, bot_sup_eq]
  have hsup_le_m : ((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor ≤
      ((slice0[X,I]).left ≫ liftS).ker := by
    have hmc := Scheme.IdealSheafData.map_comap_of_isClosedImmersion
      (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔ (C[X,I]).exceptionalDivisor)
      ((slice0[X,I]).left ≫ liftS)
    rw [hsupcomap, Scheme.IdealSheafData.map_bot] at hmc
    exact le_sup_left.trans_eq hmc.symm
  have hsup_le_c : ((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor ≤
      (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)).ker :=
    le_of_eq g.center_intersection
  have hsqZ : slice0[X,I] ≫ J[X,I] =
      (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) ≫
        CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc,
        CartesianMonoidalCategory.tensorHom_fst,
        ← Category.assoc (slice0[X,I]) (fst Z[X,I] Pline)
          (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X),
        CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst, Category.id_comp,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc,
        CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
        CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd,
        ← Category.assoc (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X)
          (toUnit X) (scalingActionEndpoint (B := S) (0 : Fin 2)),
        show (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) ≫ toUnit X =
          toUnit Z[X,I] from by simp]
  have hcomp_c : (g.centerComponent.left ≫
        eqToHom (masterBlowup_left X I)) ≫ (C[X,I]).blowUpπ =
      (slice0[X,I]).left ≫ (J[X,I]).left := by
    calc (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
          (C[X,I]).blowUpπ
        = g.centerComponent.left ≫ (masterBlowupBlowdown X I).left := by
          rw [masterBlowupBlowdown_left, Category.assoc]
      _ = (I).subschemeι ≫ (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left :=
          g.center_over
      _ = (slice0[X,I]).left ≫ (J[X,I]).left := by
          have h := congrArg CommaMorphism.left hsqZ
          simp only [Over.comp_left] at h
          exact h.symm
  have hc0le : (C[X,I]) ≤
      ((slice0[X,I]).left ≫ (J[X,I]).left).ker := by
    haveI : IsClosedImmersion (slice0[X,I]).left := hσClosed
    haveI : IsClosedImmersion (J[X,I]).left := hjClosed
    have hbot : (C[X,I]).comap ((slice0[X,I]).left ≫ (J[X,I]).left) = ⊥ := by
      rw [Scheme.IdealSheafData.comap_comp, hcomap]
      exact Scheme.Hom.comap_ker_self _
    have hmc := Scheme.IdealSheafData.map_comap_of_isClosedImmersion
      (C[X,I]) ((slice0[X,I]).left ≫ (J[X,I]).left)
    rw [hbot, Scheme.IdealSheafData.map_bot] at hmc
    exact le_sup_left.trans_eq hmc.symm
  let mfac := IsClosedImmersion.lift
    (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔ (C[X,I]).exceptionalDivisor).subschemeι
    ((slice0[X,I]).left ≫ liftS) (by
      rw [Scheme.IdealSheafData.ker_subschemeι]; exact hsup_le_m)
  let cfac := IsClosedImmersion.lift
    (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔ (C[X,I]).exceptionalDivisor).subschemeι
    (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) (by
      rw [Scheme.IdealSheafData.ker_subschemeι]; exact hsup_le_c)
  let isoZ' := IsClosedImmersion.lift (C[X,I]).subschemeι
    ((slice0[X,I]).left ≫ (J[X,I]).left) (by
      rw [Scheme.IdealSheafData.ker_subschemeι]; exact hc0le)
  have hmfac : mfac ≫ (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor).subschemeι =
      (slice0[X,I]).left ≫ liftS :=
    IsClosedImmersion.lift_fac _ _ _
  have hcfac : cfac ≫ (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
        (C[X,I]).exceptionalDivisor).subschemeι =
      g.centerComponent.left ≫ eqToHom (masterBlowup_left X I) :=
    IsClosedImmersion.lift_fac _ _ _
  have hisoZ' : isoZ' ≫ (C[X,I]).subschemeι =
      (slice0[X,I]).left ≫ (J[X,I]).left :=
    IsClosedImmersion.lift_fac _ _ _
  have hmfacE : mfac ≫ eInt.hom = isoZ' := by
    apply (cancel_mono (C[X,I]).subschemeι).mp
    calc (mfac ≫ eInt.hom) ≫ (C[X,I]).subschemeι
        = mfac ≫ (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
            (C[X,I]).exceptionalDivisor).subschemeι ≫ (C[X,I]).blowUpπ := by
          rw [Category.assoc, heInt]
      _ = (slice0[X,I]).left ≫ (J[X,I]).left := by
          rw [← Category.assoc, hmfac, Category.assoc, hliftOver]
      _ = isoZ' ≫ (C[X,I]).subschemeι := hisoZ'.symm
  have hcfacE : cfac ≫ eInt.hom = isoZ' := by
    apply (cancel_mono (C[X,I]).subschemeι).mp
    calc (cfac ≫ eInt.hom) ≫ (C[X,I]).subschemeι
        = cfac ≫ (((J[X,I]).left.ker).strictTransform (C[X,I]) ⊔
            (C[X,I]).exceptionalDivisor).subschemeι ≫ (C[X,I]).blowUpπ := by
          rw [Category.assoc, heInt]
      _ = (slice0[X,I]).left ≫ (J[X,I]).left := by
          rw [← Category.assoc, hcfac, hcomp_c]
      _ = isoZ' ≫ (C[X,I]).subschemeι := hisoZ'.symm
  have hmfacEq : mfac = cfac := by
    have h := congrArg (· ≫ eInt.inv) (hmfacE.trans hcfacE.symm)
    simpa [Category.assoc] using h
  have hmscheme : (slice0[X,I]).left ≫ liftS =
      g.centerComponent.left ≫ eqToHom (masterBlowup_left X I) := by
    rw [← hmfac, ← hcfac, hmfacEq]
  exact hmscheme

end HodgeAtoms
