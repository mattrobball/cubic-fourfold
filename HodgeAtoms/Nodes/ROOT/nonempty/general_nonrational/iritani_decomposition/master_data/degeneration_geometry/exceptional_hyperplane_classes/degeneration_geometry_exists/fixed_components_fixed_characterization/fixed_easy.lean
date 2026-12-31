module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_infty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_sp
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.deformation_exceptional_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.slice_ker_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.cc_fixed_aux
import HodgeAtoms.Nodes.def.equivariant_normal_bundle.action_squares
import Hironaka.Scheme.BlowUp.FlatBaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)

/-- The map `cc` from `Z` onto the intersection of the exceptional divisor
with the strict transform of `Z × ℙ¹` is fixed by the torus action: on the
`s`-chart over an affine open of `X` it is given by `s ↦ 0` and `a/s ↦ 0`,
and the `t = -1` twist negates exactly those fractions. -/
theorem ccFixed (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (hequiv : letI := act
     letI := projectiveLineScalingProductAction X
       (projectiveLineChartAction (k := ℂ) (index := Fin 1))
     IsModHom T (φ[X ⊗ PL, Cn[X,Z]]))
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hccφ : cc.left ≫ (Cn[X,Z]).blowUpπ =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)
    (hccker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker) :
    letI := act
    MonoidalCategory.whiskerLeft T cc ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
      snd T Zov[X,Z] ≫ cc := by
  letI := act
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  set h : (Zov[X,Z] ⊗ PL).left ⟶ (X ⊗ PL).left :=
    ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left with hhdef
  haveI : IsClosedImmersion h := by
    rw [hhdef]
    exact tensorSubIsClosedImmersion X Z
  have hexists : ∃ e : (h.ker.strictTransform (Cn[X,Z])).subscheme ≅ h.ker.subscheme,
      e.hom ≫ h.ker.subschemeι =
        (h.ker.strictTransform (Cn[X,Z])).subschemeι ≫ (Cn[X,Z]).blowUpπ := by
    obtain ⟨⟨e, he⟩, -, -⟩ := deformationStrictTransformComparison X Z
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hexists
  set l : (Zov[X,Z] ⊗ PL).left ⟶ (Cn[X,Z]).blowUp :=
    h.toImage ≫ e.inv ≫ (h.ker.strictTransform (Cn[X,Z])).subschemeι with hldef
  have hl : l ≫ (Cn[X,Z]).blowUpπ = h := by
    change (h.toImage ≫ e.inv ≫ (h.ker.strictTransform (Cn[X,Z])).subschemeι) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← he, Iso.inv_hom_id_assoc,
      Scheme.Hom.toImage_imageι]
  set vOver : Zov[X,Z] ⟶ Zov[X,Z] ⊗ PL :=
    slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)] with hvOverdef
  have hv_eq : vOver.left ≫ h =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
    have hOver : vOver ≫ ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL) =
        (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ≫
          slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] := by
      rw [hvOverdef]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.id_comp, Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.comp_id]
      · simp only [Category.assoc, tensorHom_snd, CartesianMonoidalCategory.lift_snd,
          Category.comp_id]
        rw [← Category.assoc]
        have hterm : CartesianMonoidalCategory.toUnit (Zov[X,Z]) =
            (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ≫
              CartesianMonoidalCategory.toUnit X :=
          Subsingleton.elim _ _
        exact congrArg (· ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) hterm
    exact congrArg CommaMorphism.left hOver
  have hk : h.ker.strictTransform (Cn[X,Z]) ≤ cc.left.ker := by
    rw [← hccker]
    exact le_sup_left
  set b : Z.subscheme ⟶ (h.ker.strictTransform (Cn[X,Z])).subscheme :=
    IsClosedImmersion.lift (h.ker.strictTransform (Cn[X,Z])).subschemeι cc.left (by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact hk) with hbdef
  have hb : b ≫ (h.ker.strictTransform (Cn[X,Z])).subschemeι = cc.left :=
    IsClosedImmersion.lift_fac _ _ _
  have hv : vOver.left ≫ h.toImage = b ≫ e.hom := by
    apply (cancel_mono h.ker.subschemeι).mp
    rw [Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, he,
      ← Category.assoc b, hb, hv_eq, hccφ]
  have hcc_left : vOver.left ≫ l = cc.left := by
    rw [← Category.assoc vOver.left, hv, Category.assoc, Iso.hom_inv_id_assoc, hb]
  set lOver : Zov[X,Z] ⊗ PL ⟶ Bl[X ⊗ PL, Cn[X,Z]] :=
    Over.homMk l (by
      show (l ≫ (Cn[X,Z]).blowUpπ) ≫ (X ⊗ PL).hom = (Zov[X,Z] ⊗ PL).hom
      rw [hl]
      exact Over.w ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL)) with hlOverdef
  have hcc_over : cc = vOver ≫ lOver := by
    apply Over.OverMorphism.ext
    show cc.left = vOver.left ≫ l
    exact hcc_left.symm
  have hCnComap : (Cn[X,Z]).comap h = vOver.left.ker :=
    masterCentreComapTensor X Z
  letI := projectiveLineScalingProductAction (Zov[X,Z])
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hlequiv : (T ◁ lOver) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
      ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL)) ≫ lOver := by
    haveI : IsModHom T (φ[X ⊗ PL, Cn[X,Z]]) := hequiv
    have hsmulφ : ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) ≫ φ[X ⊗ PL, Cn[X,Z]] =
        (T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫ ModObj.smul (M := T) (X := X ⊗ PL) := by
      have h := hequiv.smul_hom
      simpa [selfLeftAction_actionHomRight] using h
    have hequiv_h := tensorSubEquivariant X Z
    have hlφ : lOver ≫ φ[X ⊗ PL, Cn[X,Z]] =
        ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL) := by
      apply Over.OverMorphism.ext
      show l ≫ (Cn[X,Z]).blowUpπ = h
      exact hl
    haveI hfg : AddGroup.FG (Fin 1 →₀ ℤ) :=
      Module.Finite.iff_addGroup_fg.mp inferInstance
    haveI hsm : Smooth (T).hom :=
      TauCeti.GroupScheme.IsSplitTorus.smooth
        (TauCeti.GroupScheme.isSplitTorus_iff.mpr
          ⟨(Fin 1 →₀ ℤ), inferInstance, inferInstance, inferInstance,
            ⟨(TauCeti.GroupScheme.diagonalizableSpecIso (Fin 1 →₀ ℤ) ℂ).symm⟩⟩)
    haveI hflatT : Flat (T).hom := inferInstance
    haveI hflat : Flat (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL))).left :=
      (equivariantActionSquares (G := T) (𝟙 (Zov[X,Z] ⊗ PL))).2.2.2
    have hfI : ((Cn[X,Z]).comap
        (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL)).left ≫ h)).IsInvertible := by
      have hcart : vOver.left.ker.IsEffectiveCartier :=
        sliceZeroKer_isEffectiveCartier (Zov[X,Z])
      have hinv : vOver.left.ker.IsInvertible := by
        intro x
        obtain ⟨U, hxU, a, ha, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hcart x
        exact ⟨U, hxU, a, mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ha (by
          simp only [smul_eq_mul, mul_zero]; exact hy),
          fun y hy => ha (by simp only [smul_eq_mul, mul_zero, mul_comm a y]; exact hy)⟩, hUa⟩
      rw [Scheme.IdealSheafData.comap_comp, hCnComap]
      exact hinv.comap_of_flat _
    apply Over.OverMorphism.ext
    show ((T ◁ lOver) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left =
      (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL)) ≫ lOver).left
    have e1π : (ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left ≫
          (Cn[X,Z]).blowUpπ =
          (T ◁ φ[X ⊗ PL, Cn[X,Z]]).left ≫ (ModObj.smul (M := T) (X := X ⊗ PL)).left :=
        congrArg CommaMorphism.left hsmulφ
    have e1 : ((T ◁ lOver) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left ≫
          (Cn[X,Z]).blowUpπ =
        (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL))).left ≫ h := by
      have step : ((T ◁ lOver) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left ≫
          (Cn[X,Z]).blowUpπ =
          (T ◁ ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL)).left ≫
            (ModObj.smul (M := T) (X := X ⊗ PL)).left := by
        show (T ◁ lOver).left ≫
            ((ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left ≫ (Cn[X,Z]).blowUpπ) = _
        rw [e1π, ← Category.assoc]
        congr 1
        have hcomp := congrArg CommaMorphism.left
          (whiskerLeft_comp T lOver φ[X ⊗ PL, Cn[X,Z]])
        rw [hlφ] at hcomp
        exact hcomp.symm
      rw [step]
      exact congrArg CommaMorphism.left hequiv_h
    have e2 : ((ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL))) ≫ lOver).left ≫
          (Cn[X,Z]).blowUpπ =
        (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL))).left ≫ h := by
      show (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL))).left ≫
          (l ≫ (Cn[X,Z]).blowUpπ) = _
      rw [hl]
    exact Scheme.IdealSheafData.blowUp.hom_ext Cn[X,Z] _ hfI _ _ e1 e2
  have hvfixed : (T ◁ vOver) ≫ ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL)) =
      snd T Zov[X,Z] ≫ vOver :=
    prodSmulSliceEndpoint (Zov[X,Z]) (0 : Fin 2)
  calc (T ◁ cc) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])
      = (T ◁ vOver) ≫ ((T ◁ lOver) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])) := by
        rw [hcc_over, whiskerLeft_comp, Category.assoc]
    _ = (T ◁ vOver) ≫ (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL)) ≫ lOver) := by
        rw [hlequiv]
    _ = ((T ◁ vOver) ≫ ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL))) ≫ lOver :=
        (Category.assoc (T ◁ vOver) (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL))) lOver).symm
    _ = (snd T Zov[X,Z] ≫ vOver) ≫ lOver := by rw [hvfixed]
    _ = snd T Zov[X,Z] ≫ cc := by rw [Category.assoc, ← hcc_over]

/-- If `f` factors through the coproduct map whose three components are
fixed, then `f` is fixed. -/
theorem fixedOfFactor (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (inf : X ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (Q : Over S) (g : Q ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z])
    (f : Q ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hf : g ≫ coprod.desc (coprod.desc inf sp) cc = f)
    (hinf : letI := act
      MonoidalCategory.whiskerLeft T inf ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
        snd T X ≫ inf)
    (hsp : letI := act
      MonoidalCategory.whiskerLeft T sp ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
        snd T (Bl[X,Z]) ≫ sp)
    (hcc : letI := act
      MonoidalCategory.whiskerLeft T cc ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
        snd T Zov[X,Z] ≫ cc) :
    letI := act
    f ∈ (fixedPointFunctor T (Bl[X ⊗ PL, Cn[X,Z]])).obj (Opposite.op Q) := by
  letI := act
  have hgf : g.left ≫ (coprod.desc (coprod.desc inf sp) cc).left = f.left := by
    have h := congrArg CommaMorphism.left hf
    simpa using h
  have key : ∀ {Y : Over S} (comp : Y ⟶ Bl[X ⊗ PL, Cn[X,Z]])
      (hcomp : MonoidalCategory.whiskerLeft T comp ≫
        ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) = snd T Y ≫ comp)
      (V : Q.left.Opens) (l : V.toScheme ⟶ Y.left) (hl : l ≫ comp.left = V.ι ≫ f.left),
      MonoidalCategory.whiskerLeft T
          ((Over.homMk V.ι rfl : Over.mk (V.ι ≫ Q.hom) ⟶ Q) ≫ f) ≫
        ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
        snd T (Over.mk (V.ι ≫ Q.hom)) ≫
          ((Over.homMk V.ι rfl : Over.mk (V.ι ≫ Q.hom) ⟶ Q) ≫ f) := by
    intro Y comp hcomp V l hl
    have hlhom : l ≫ Y.hom = V.ι ≫ Q.hom := by
      have h := congrArg (· ≫ (Bl[X ⊗ PL, Cn[X,Z]]).hom) hl
      simp only [Category.assoc] at h
      rw [Over.w comp, Over.w f] at h
      exact h
    have hll : (Over.homMk V.ι rfl : Over.mk (V.ι ≫ Q.hom) ⟶ Q) ≫ f =
        Over.homMk l hlhom ≫ comp := by
      apply Over.OverMorphism.ext
      show V.ι ≫ f.left = l ≫ comp.left
      exact hl.symm
    rw [hll, MonoidalCategory.whiskerLeft_comp, Category.assoc, hcomp,
      ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
  have hpt : ∀ c : ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left,
      (∃ x : X.left, c = (coprod.inl ≫ coprod.inl :
        X ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left x) ∨
      (∃ x : (Bl[X,Z]).left, c = (coprod.inr ≫ coprod.inl :
        Bl[X,Z] ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left x) ∨
      (∃ x : (Zov[X,Z]).left, c = (coprod.inr :
        Zov[X,Z] ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left x) := by
    intro c
    haveI : IsIso (coprodComparison (Over.forget S) X (Bl[X,Z])) := by
      rw [← PreservesColimitPair.iso_hom]; infer_instance
    haveI : IsIso (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z]) := by
      rw [← PreservesColimitPair.iso_hom]; infer_instance
    have hinl1 : ∀ x : X.left, (asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).hom
          ((coprod.inl : (Over.forget S).obj X ⟶
            (Over.forget S).obj X ⨿ (Over.forget S).obj (Bl[X,Z])) x) =
          (coprod.inl : X ⟶ X ⨿ Bl[X,Z]).left x := by
      intro x
      have h := congrArg (fun φ : (Over.forget S).obj X ⟶
          (Over.forget S).obj (X ⨿ Bl[X,Z]) => φ x)
        (inl_coprodComparison (Over.forget S) X (Bl[X,Z]))
      simpa [Scheme.Hom.comp_apply, asIso_hom] using h
    have hinr1 : ∀ x : (Bl[X,Z]).left,
        (asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).hom
          ((coprod.inr : (Over.forget S).obj (Bl[X,Z]) ⟶
            (Over.forget S).obj X ⨿ (Over.forget S).obj (Bl[X,Z])) x) =
          (coprod.inr : Bl[X,Z] ⟶ X ⨿ Bl[X,Z]).left x := by
      intro x
      have h := congrArg (fun φ : (Over.forget S).obj (Bl[X,Z]) ⟶
          (Over.forget S).obj (X ⨿ Bl[X,Z]) => φ x)
        (inr_coprodComparison (Over.forget S) X (Bl[X,Z]))
      simpa [Scheme.Hom.comp_apply, asIso_hom] using h
    have hinl2 : ∀ x : (X ⨿ Bl[X,Z]).left,
        (asIso (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z])).hom
          ((coprod.inl : (Over.forget S).obj (X ⨿ Bl[X,Z]) ⟶
            (Over.forget S).obj (X ⨿ Bl[X,Z]) ⨿ (Over.forget S).obj (Zov[X,Z])) x) =
          (coprod.inl : (X ⨿ Bl[X,Z]) ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left x := by
      intro x
      have h := congrArg (fun φ : (Over.forget S).obj (X ⨿ Bl[X,Z]) ⟶
          (Over.forget S).obj ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]) => φ x)
        (inl_coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z])
      simpa [Scheme.Hom.comp_apply, asIso_hom] using h
    have hinr2 : ∀ x : (Zov[X,Z]).left,
        (asIso (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z])).hom
          ((coprod.inr : (Over.forget S).obj (Zov[X,Z]) ⟶
            (Over.forget S).obj (X ⨿ Bl[X,Z]) ⨿ (Over.forget S).obj (Zov[X,Z])) x) =
          (coprod.inr : Zov[X,Z] ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left x := by
      intro x
      have h := congrArg (fun φ : (Over.forget S).obj (Zov[X,Z]) ⟶
          (Over.forget S).obj ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]) => φ x)
        (inr_coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z])
      simpa [Scheme.Hom.comp_apply, asIso_hom] using h
    obtain ⟨c1, hc1⟩ := (coprodMk ((Over.forget S).obj (X ⨿ Bl[X,Z]))
      ((Over.forget S).obj Zov[X,Z])).surjective
      ((asIso (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z])).inv c)
    have hc : c = (asIso (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z])).hom
        (coprodMk _ _ c1) := by
      have h : ((asIso (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z])).inv ≫
          (asIso (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) Zov[X,Z])).hom) c = c := by
        rw [Iso.inv_hom_id]; rfl
      rw [hc1]
      simpa only [Scheme.Hom.comp_apply] using h.symm
    obtain (c1 | c1) := c1
    · obtain ⟨c0, hc0⟩ := (coprodMk ((Over.forget S).obj X)
        ((Over.forget S).obj (Bl[X,Z]))).surjective
        ((asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).inv c1)
      have hc1' : c1 = (asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).hom
          (coprodMk _ _ c0) := by
        have h : ((asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).inv ≫
            (asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).hom) c1 = c1 := by
          rw [Iso.inv_hom_id]; rfl
        rw [hc0]
        simpa only [Scheme.Hom.comp_apply] using h.symm
      obtain (c0 | c0) := c0
      · refine Or.inl ⟨c0, ?_⟩
        rw [hc, coprodMk_inl, hc1', coprodMk_inl, hinl2, hinl1]
        rfl
      · refine Or.inr (Or.inl ⟨c0, ?_⟩)
        rw [hc, coprodMk_inl, hc1', coprodMk_inr, hinl2, hinr1]
        rfl
    · refine Or.inr (Or.inr ⟨c1, ?_⟩)
      rw [hc, coprodMk_inr, hinr2]
  haveI hOIinl1 : IsOpenImmersion (coprod.inl : X ⟶ X ⨿ Bl[X,Z]).left := by
    show IsOpenImmersion ((Over.forget S).map (coprod.inl : X ⟶ X ⨿ Bl[X,Z]))
    rw [← inl_coprodComparison]; infer_instance
  haveI hOIinr1 : IsOpenImmersion (coprod.inr : Bl[X,Z] ⟶ X ⨿ Bl[X,Z]).left := by
    show IsOpenImmersion ((Over.forget S).map (coprod.inr : Bl[X,Z] ⟶ X ⨿ Bl[X,Z]))
    rw [← inr_coprodComparison]; infer_instance
  haveI hOIinl2 : IsOpenImmersion
      (coprod.inl : (X ⨿ Bl[X,Z]) ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left := by
    show IsOpenImmersion ((Over.forget S).map
      (coprod.inl : (X ⨿ Bl[X,Z]) ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]))
    rw [← inl_coprodComparison]; infer_instance
  haveI hOIinr2 : IsOpenImmersion
      (coprod.inr : Zov[X,Z] ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left := by
    show IsOpenImmersion ((Over.forget S).map
      (coprod.inr : Zov[X,Z] ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]))
    rw [← inr_coprodComparison]; infer_instance
  have step : ∀ {Y : Over S} (comp : Y ⟶ Bl[X ⊗ PL, Cn[X,Z]])
      (hcomp : MonoidalCategory.whiskerLeft T comp ≫
        ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) = snd T Y ≫ comp)
      (ιY : Y ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z])
      (hι : ιY ≫ coprod.desc (coprod.desc inf sp) cc = comp)
      (hιOI : IsOpenImmersion ιY.left) (p : (T ⊗ Q).left)
      (hx : g.left ((snd T Q).left p)∈ Set.range ιY.left),
      ∃ U : (T ⊗ Q).left.Opens, p ∈ U ∧
        U.ι ≫ ((MonoidalCategory.whiskerLeft T f) ≫
          ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left =
        U.ι ≫ (snd T Q ≫ f).left := by
    intro Y comp hcomp ιY hι hιOI p hx
    haveI := hιOI
    set V : Q.left.Opens := g.left ⁻¹ᵁ ιY.left.opensRange with hVdef
    have hpV : (snd T Q).left p ∈ V := by
      rw [hVdef, Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange]
      exact hx
    have hVrange : ∀ y : V.toScheme, g.left (V.ι y) ∈ Set.range ιY.left := by
      intro y
      have hyV : V.ι y ∈ V := by
        have hyr : V.ι y ∈ Set.range V.ι := ⟨y, rfl⟩
        rwa [Scheme.Opens.range_ι] at hyr
      have hyV' : g.left (V.ι y) ∈ ιY.left.opensRange := hyV
      rw [Scheme.Hom.mem_opensRange] at hyV'
      exact hyV'
    set l : V.toScheme ⟶ Y.left := IsOpenImmersion.lift ιY.left (V.ι ≫ g.left)
      (fun _ ⟨y, hy⟩ => hy ▸ hVrange y) with hldef
    have hlfac : l ≫ ιY.left = V.ι ≫ g.left := IsOpenImmersion.lift_fac _ _ _
    have hl : l ≫ comp.left = V.ι ≫ f.left := by
      have h1 : ιY.left ≫ (coprod.desc (coprod.desc inf sp) cc).left = comp.left :=
        congrArg CommaMorphism.left hι
      calc l ≫ comp.left
          = (l ≫ ιY.left) ≫ (coprod.desc (coprod.desc inf sp) cc).left := by
            rw [← h1, Category.assoc]
        _ = V.ι ≫ f.left := by rw [hlfac, Category.assoc, hgf]
    have hlhom : l ≫ Y.hom = V.ι ≫ Q.hom := by
      have h := congrArg (· ≫ (Bl[X ⊗ PL, Cn[X,Z]]).hom) hl
      simp only [Category.assoc] at h
      rw [Over.w comp, Over.w f] at h
      exact h
    set U : (T ⊗ Q).left.Opens := (snd T Q).left ⁻¹ᵁ V with hUdef
    have hpU : p ∈ U := hpV
    have hUr : ∀ y : U.toScheme, (snd T Q).left (U.ι y) ∈ Set.range V.ι := by
      intro y
      have hyU : U.ι y ∈ U := by
        have hyr : U.ι y ∈ Set.range U.ι := ⟨y, rfl⟩
        rwa [Scheme.Opens.range_ι] at hyr
      have hyU' : (snd T Q).left (U.ι y) ∈ V := hyU
      rw [Scheme.Opens.range_ι]
      exact hyU'
    set liftV : U.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι
      (U.ι ≫ (snd T Q).left) (fun _ ⟨y, hy⟩ => hy ▸ hUr y) with hliftVdef
    have hliftVfac : liftV ≫ V.ι = U.ι ≫ (snd T Q).left :=
      IsOpenImmersion.lift_fac _ _ _
    have hliftVhom : liftV ≫ (V.ι ≫ Q.hom) = U.ι ≫ (T ⊗ Q).hom := by
      calc liftV ≫ (V.ι ≫ Q.hom) = (liftV ≫ V.ι) ≫ Q.hom :=
            (Category.assoc _ _ _).symm
        _ = U.ι ≫ (T ⊗ Q).hom := by
            rw [hliftVfac, Category.assoc, Over.w (snd T Q)]
    set ιU : Over.mk (U.ι ≫ (T ⊗ Q).hom) ⟶ T ⊗ Q := Over.homMk U.ι rfl with hιUdef
    set ιV : Over.mk (V.ι ≫ Q.hom) ⟶ Q := Over.homMk V.ι rfl with hιVdef
    set φOver : Over.mk (U.ι ≫ (T ⊗ Q).hom) ⟶ T ⊗ Over.mk (V.ι ≫ Q.hom) :=
      CartesianMonoidalCategory.lift (ιU ≫ fst T Q)
        (Over.homMk liftV hliftVhom) with hφdef
    have hφfst : φOver ≫ fst T (Over.mk (V.ι ≫ Q.hom)) = ιU ≫ fst T Q :=
      CartesianMonoidalCategory.lift_fst _ _
    have hφsnd : φOver ≫ snd T (Over.mk (V.ι ≫ Q.hom)) =
        Over.homMk liftV hliftVhom :=
      CartesianMonoidalCategory.lift_snd _ _
    have hφ : φOver ≫ (T ◁ ιV) = ιU := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, hφfst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          ← Category.assoc, hφsnd]
        apply Over.OverMorphism.ext
        show liftV ≫ V.ι = U.ι ≫ (snd T Q).left
        exact hliftVfac
    have hUeq : ιU ≫ ((MonoidalCategory.whiskerLeft T f) ≫
          ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])) =
        ιU ≫ (snd T Q ≫ f) := by
      calc ιU ≫ ((MonoidalCategory.whiskerLeft T f) ≫
              ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]))
          = φOver ≫ (((T ◁ ιV) ≫ (MonoidalCategory.whiskerLeft T f)) ≫
              ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])) := by
            rw [← hφ]; simp only [Category.assoc]
        _ = φOver ≫ ((MonoidalCategory.whiskerLeft T (ιV ≫ f)) ≫
              ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])) := by
            rw [MonoidalCategory.whiskerLeft_comp]
        _ = φOver ≫ (snd T (Over.mk (V.ι ≫ Q.hom)) ≫ (ιV ≫ f)) := by
            rw [key comp hcomp V l hl]
        _ = (φOver ≫ (MonoidalCategory.whiskerLeft T ιV)) ≫ (snd T Q ≫ f) := by
            have hsnd : snd T (Over.mk (V.ι ≫ Q.hom)) ≫ ιV =
                (MonoidalCategory.whiskerLeft T ιV) ≫ snd T Q :=
              (CartesianMonoidalCategory.whiskerLeft_snd (X := T) (f := ιV)).symm
            rw [← Category.assoc φOver (snd T (Over.mk (V.ι ≫ Q.hom))) (ιV ≫ f),
              ← Category.assoc (φOver ≫ snd T (Over.mk (V.ι ≫ Q.hom))) ιV f,
              Category.assoc φOver (snd T (Over.mk (V.ι ≫ Q.hom))) ιV, hsnd,
              ← Category.assoc φOver (MonoidalCategory.whiskerLeft T ιV) (snd T Q),
              Category.assoc (φOver ≫ MonoidalCategory.whiskerLeft T ιV) (snd T Q) f]
        _ = ιU ≫ (snd T Q ≫ f) := by rw [hφ]
    refine ⟨U, hpU, ?_⟩
    have hleft := congrArg CommaMorphism.left hUeq
    simpa only [Over.comp_left, Over.homMk_left, hιUdef] using hleft
  change MonoidalCategory.whiskerLeft T f ≫
      ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) = snd T Q ≫ f
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall
  intro p
  rcases hpt (g.left ((snd T Q).left p)) with ⟨x0, hx0⟩ | ⟨x0, hx0⟩ | ⟨x0, hx0⟩
  · have hOI : IsOpenImmersion
        ((coprod.inl ≫ coprod.inl : X ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left) := by
      rw [Over.comp_left]; infer_instance
    exact step inf hinf _ (by rw [Category.assoc, coprod.inl_desc, coprod.inl_desc])
      hOI p ⟨x0, hx0.symm⟩
  · have hOI : IsOpenImmersion
        ((coprod.inr ≫ coprod.inl : Bl[X,Z] ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left) := by
      rw [Over.comp_left]; infer_instance
    exact step sp hsp _ (by rw [Category.assoc, coprod.inl_desc, coprod.inr_desc])
      hOI p ⟨x0, hx0.symm⟩
  · exact step cc hcc _ (coprod.inr_desc _ _) hOIinr2 p ⟨x0, hx0.symm⟩

end HodgeAtoms
