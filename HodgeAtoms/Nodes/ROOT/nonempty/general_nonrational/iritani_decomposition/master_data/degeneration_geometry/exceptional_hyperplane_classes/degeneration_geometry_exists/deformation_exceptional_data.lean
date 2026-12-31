module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.Modules.IdealSheaf
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.SpecialFibre.RationalTailExceptional
import Hironaka.Scheme.BlowUpSequence.Restrict
import TauCeti.Algebra.Regular.SMul
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChern.SubbundleZeroSchemeCartier
import StacksFrontier.AlgebraicGeometry.Blowup.GlobalExceptionalCurveDifferentials
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.deformation_exceptional_comparison_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.ideal_sum_line_direction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.strict_transform_line_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.projective_bundle_direction_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.scaling_endpoint_zero_conormal_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.regular_closed_immersion_smooth_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.cartier_section_kernel_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.ideal_sum
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ZeroSchemeChartAffineOpenGerm
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms


set_option quotPrecheck false

local notation "PL[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
local notation "π[" I "]" =>
  ((I).comapIso (I).blowUpπ).hom ≫ pullback.snd (I).blowUpπ (I).subschemeι

set_option backward.isDefEq.respectTransparency.types false in
/-- The `z0`-over-centre equations for the deformation exceptional data: given the
centre identification `c` over the zero slice and the exceptional identification `e`
over `Z`, the section `z0` built from the inverse of the `Proj Sym(O_Z)` projection
and the projective-bundle map of the quotient `C ⊕ O_Z → O_Z` satisfies its chart-free
defining equation and lies over the zero slice. No regularity hypothesis is needed. -/
@[blueprint "deformation_z0_over_center"]
theorem deformationZ0OverCenter
    {S : Scheme} (X : Over S)
    (Z : X.left.IdealSheafData)
    (hU : (𝟙_ Z.subscheme.Modules).IsQuasicoherent)
    (hP : IsIso (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU))
    (c : (Cn[X,Z]).subscheme ≅ Z.subscheme)
    (hc : c.hom ≫ Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left =
        (Cn[X,Z]).subschemeι)
    (hS : (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)).IsQuasicoherent)
    (e : (Cn[X,Z]).exceptionalDivisor.subscheme ≅ @Scheme.Modules.projectiveBundle _
      (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)) hS)
    (he : e.hom ≫ @Scheme.Modules.projectiveBundleπ _
        (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)) hS =
      π[Cn[X,Z]] ≫ c.hom) :
    ∃ z0 : Z.subscheme ⟶ (Cn[X,Z]).exceptionalDivisor.subscheme,
      (let F : Z.subscheme.Modules :=
          biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)
        let O := 𝟙_ Z.subscheme.Modules
        letI := hS
        letI := hU
        letI := hP
        let q : ((Scheme.Modules.pullback (𝟙 Z.subscheme)).obj F) ⟶ O :=
          (Scheme.Modules.pullbackId Z.subscheme).hom.app F ≫ biprod.snd
        letI : Epi q := by dsimp [q]; infer_instance
        z0 ≫ e.hom =
          inv O.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme) F O q) ∧
      (z0 ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ =
        Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) := by
  letI := hS
  letI := hU
  letI := hP
  haveI : Epi ((Scheme.Modules.pullbackId Z.subscheme).hom.app
      (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
        (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd) := by infer_instance
  -- Exceptional projection naturality: `π ≫ centre inclusion = exceptional inclusion ≫ blowUpπ`.
  have hπY : π[Cn[X,Z]] ≫ (Cn[X,Z]).subschemeι =
      (Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ := by
    calc π[Cn[X,Z]] ≫ (Cn[X,Z]).subschemeι
        = ((Cn[X,Z]).comapIso (Cn[X,Z]).blowUpπ).hom ≫
            (pullback.snd (Cn[X,Z]).blowUpπ (Cn[X,Z]).subschemeι ≫ (Cn[X,Z]).subschemeι) :=
          Category.assoc _ _ _
      _ = ((Cn[X,Z]).comapIso (Cn[X,Z]).blowUpπ).hom ≫
            (pullback.fst (Cn[X,Z]).blowUpπ (Cn[X,Z]).subschemeι ≫ (Cn[X,Z]).blowUpπ) := by
          rw [← pullback.condition]
      _ = (((Cn[X,Z]).comapIso (Cn[X,Z]).blowUpπ).hom ≫
            pullback.fst (Cn[X,Z]).blowUpπ (Cn[X,Z]).subschemeι) ≫ (Cn[X,Z]).blowUpπ :=
          (Category.assoc _ _ _).symm
      _ = ((Cn[X,Z]).comap (Cn[X,Z]).blowUpπ).subschemeι ≫ (Cn[X,Z]).blowUpπ :=
          congrArg (· ≫ (Cn[X,Z]).blowUpπ) (Scheme.IdealSheafData.comapIso_hom_fst _ _)
      _ = (Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ :=
          congrArg (· ≫ (Cn[X,Z]).blowUpπ) rfl
  -- Transport of `e.inv` past the exceptional projection, from `he`.
  have hinvπ : e.inv ≫ π[Cn[X,Z]] =
      @Scheme.Modules.projectiveBundleπ _
        (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
          (𝟙_ Z.subscheme.Modules)) hS ≫ c.inv := by
    calc e.inv ≫ π[Cn[X,Z]]
        = e.inv ≫ (π[Cn[X,Z]] ≫ c.hom) ≫ c.inv := by simp
      _ = e.inv ≫ (e.hom ≫ @Scheme.Modules.projectiveBundleπ _
            (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
              (𝟙_ Z.subscheme.Modules)) hS) ≫ c.inv :=
          congrArg (fun t => e.inv ≫ t ≫ c.inv) he.symm
      _ = @Scheme.Modules.projectiveBundleπ _
            (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
              (𝟙_ Z.subscheme.Modules)) hS ≫ c.inv := by simp [← Category.assoc]
  -- The projective-bundle map lies over the identity base map.
  have hMap : Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme)
        (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
          (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
        ((Scheme.Modules.pullbackId Z.subscheme).hom.app
          (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
            (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd) ≫
        @Scheme.Modules.projectiveBundleπ _
          (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
            (𝟙_ Z.subscheme.Modules)) hS =
      @Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU := by
    have h := AlgebraicGeometry.Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ
      (𝟙 Z.subscheme)
      (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
        (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
      ((Scheme.Modules.pullbackId Z.subscheme).hom.app
        (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
          (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd)
    simpa using h
  have hMapA : ∀ {W : Scheme} (k : Z.subscheme ⟶ W),
      Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme)
          (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
            (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
          ((Scheme.Modules.pullbackId Z.subscheme).hom.app
            (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
              (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd) ≫
          @Scheme.Modules.projectiveBundleπ _
            (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
              (𝟙_ Z.subscheme.Modules)) hS ≫ k =
        @Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU ≫ k :=
    fun k => (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) hMap)
  refine ⟨inv (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) ≫
      Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme)
        (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
          (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
        ((Scheme.Modules.pullbackId Z.subscheme).hom.app
          (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
            (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd) ≫ e.inv, ?_, ?_⟩
  · dsimp only
    simp
  · have hmid : e.inv ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ =
        @Scheme.Modules.projectiveBundleπ _
          (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
            (𝟙_ Z.subscheme.Modules)) hS ≫ c.inv ≫ (Cn[X,Z]).subschemeι := by
      calc e.inv ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ
          = e.inv ≫ (π[Cn[X,Z]] ≫ (Cn[X,Z]).subschemeι) :=
            congrArg (fun t => e.inv ≫ t) hπY.symm
        _ = (e.inv ≫ π[Cn[X,Z]]) ≫ (Cn[X,Z]).subschemeι := (Category.assoc _ _ _).symm
        _ = (@Scheme.Modules.projectiveBundleπ _
              (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
                (𝟙_ Z.subscheme.Modules)) hS ≫ c.inv) ≫ (Cn[X,Z]).subschemeι :=
            congrArg (· ≫ (Cn[X,Z]).subschemeι) hinvπ
        _ = @Scheme.Modules.projectiveBundleπ _
              (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
                (𝟙_ Z.subscheme.Modules)) hS ≫ c.inv ≫ (Cn[X,Z]).subschemeι :=
            Category.assoc _ _ _
    calc (inv (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) ≫
          Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme)
            (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
              (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
            ((Scheme.Modules.pullbackId Z.subscheme).hom.app
              (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
                (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd) ≫ e.inv) ≫
          (Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ
        = inv (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) ≫
            (Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme)
              (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
                (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
              ((Scheme.Modules.pullbackId Z.subscheme).hom.app
                (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
                  (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd) ≫
                @Scheme.Modules.projectiveBundleπ _
                  (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
                    (𝟙_ Z.subscheme.Modules)) hS ≫ c.inv ≫ (Cn[X,Z]).subschemeι) := by
          simp only [Category.assoc, hmid]
      _ = inv (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) ≫
            (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU ≫
              c.inv ≫ (Cn[X,Z]).subschemeι) :=
          congrArg (fun t => inv (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) ≫ t) (hMapA _)
      _ = c.inv ≫ (Cn[X,Z]).subschemeι := by simp
      _ = c.inv ≫ (c.hom ≫ Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) := by
          rw [← hc]
      _ = Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
          simp [← Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in
/-- The strict transform of `Z × P¹` in the deformation blowup is `Z × P¹` itself over
`X × P¹`, its scheme-theoretic intersection with the exceptional divisor is the centre
`Z × {0}` over `X × P¹`, and the resulting centre map into the exceptional divisor lies
over the zero slice with kernel the strict transform plus the exceptional divisor. -/
@[blueprint "deformation_strict_transform_comparison"]
theorem deformationStrictTransformComparison
    {S : Scheme} (X : Over S)
    (Z : X.left.IdealSheafData) :
    let Jz := ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL[S]).left.ker
    let T := Jz.strictTransform (Cn[X,Z])
    let E := (Cn[X,Z]).exceptionalDivisor
    (∃ eT : T.subscheme ≅ Jz.subscheme,
      eT.hom ≫ Jz.subschemeι = T.subschemeι ≫ (Cn[X,Z]).blowUpπ) ∧
    (∃ eInt : (T ⊔ E).subscheme ≅ (Cn[X,Z]).subscheme,
      eInt.hom ≫ (Cn[X,Z]).subschemeι = (T ⊔ E).subschemeι ≫ (Cn[X,Z]).blowUpπ) ∧
    ∃ a : Z.subscheme ⟶ E.subscheme,
      a ≫ E.subschemeι ≫ (Cn[X,Z]).blowUpπ =
        Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left ∧
      T ⊔ E = (a ≫ E.subschemeι).ker := by
  extract_lets Jz T E
  set sliceX : X.left ⟶ (X ⊗ PL[S]).left :=
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left with hsliceXdef
  set jz : (Zov[X,Z] ⊗ PL[S]).left ⟶ (X ⊗ PL[S]).left :=
    ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL[S]).left with hjzdef
  have hslice_fst : sliceX ≫ pullback.fst X.hom PL[S].hom = 𝟙 X.left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ fst X PL[S] = 𝟙 X)
    simpa [hsliceXdef] using h
  have hslice_snd : sliceX ≫ pullback.snd X.hom PL[S].hom =
      X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ snd X PL[S] =
          toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
    simpa [hsliceXdef] using h
  -- The master centre identification lies over the zero slice.
  have hA : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι =
      Z.subschemeι ≫ sliceX := by
    have hf : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.fst X.hom PL[S].hom = Z.subschemeι := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X Z
    have hs : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.snd X.hom PL[S].hom =
        Z.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X Z
    apply pullback.hom_ext
    · simp only [Category.assoc, hf, hslice_fst, Category.comp_id]
    · simp only [Category.assoc, hs, hslice_snd]
  have hkerCn : (Z.subschemeι ≫ sliceX).ker = Cn[X,Z] := by
    calc (Z.subschemeι ≫ sliceX).ker
        = ((masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι).ker := by
          rw [hA]
      _ = (Cn[X,Z]).subschemeι.ker := Scheme.Hom.ker_comp_of_isIso _ _
      _ = Cn[X,Z] := Scheme.IdealSheafData.ker_subschemeι _
  -- The zero section of `Z × P¹`.
  set σP : Z.subscheme ⟶ (Zov[X,Z] ⊗ PL[S]).left :=
    (slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)]).left with hσPdef
  have hσPfst : σP ≫ pullback.fst Zov[X,Z].hom PL[S].hom = 𝟙 Z.subscheme := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 Zov[X,Z])
        (toUnit Zov[X,Z] ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)] ≫
          fst Zov[X,Z] PL[S] = 𝟙 Zov[X,Z])
    simpa [hσPdef] using h
  have hσPsnd : σP ≫ pullback.snd Zov[X,Z].hom PL[S].hom =
      Z.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_snd (𝟙 Zov[X,Z])
        (toUnit Zov[X,Z] ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)] ≫
          snd Zov[X,Z] PL[S] =
            toUnit Zov[X,Z] ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
    simpa [hσPdef] using h
  have hjzfst : jz ≫ pullback.fst X.hom PL[S].hom =
      pullback.fst Zov[X,Z].hom PL[S].hom ≫ Z.subschemeι := by
    rw [hjzdef]
    simpa using Over.tensorHom_left_fst X.hom PL[S].hom
      (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) (𝟙 PL[S])
  have hjzsnd : jz ≫ pullback.snd X.hom PL[S].hom =
      pullback.snd Zov[X,Z].hom PL[S].hom := by
    rw [hjzdef]
    simpa using Over.tensorHom_left_snd X.hom PL[S].hom
      (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) (𝟙 PL[S])
  have hfac : σP ≫ jz = Z.subschemeι ≫ sliceX := by
    apply pullback.hom_ext
    · calc (σP ≫ jz) ≫ pullback.fst X.hom PL[S].hom
          = σP ≫ (pullback.fst Zov[X,Z].hom PL[S].hom ≫ Z.subschemeι) := by
            rw [Category.assoc, hjzfst]
        _ = Z.subschemeι := by
            rw [← Category.assoc, hσPfst, Category.id_comp]
        _ = (Z.subschemeι ≫ sliceX) ≫ pullback.fst X.hom PL[S].hom := by
            rw [Category.assoc, hslice_fst, Category.comp_id]
    · calc (σP ≫ jz) ≫ pullback.snd X.hom PL[S].hom
          = σP ≫ pullback.snd Zov[X,Z].hom PL[S].hom := by
            rw [Category.assoc, hjzsnd]
        _ = Z.subschemeι ≫ X.hom ≫
              (scalingActionEndpoint (B := S) (0 : Fin 2)).left := hσPsnd
        _ = (Z.subschemeι ≫ sliceX) ≫ pullback.snd X.hom PL[S].hom := by
            rw [Category.assoc, hslice_snd]
  have hJzCn : Jz ≤ Cn[X,Z] := by
    have h1 : Jz ≤ (σP ≫ jz).ker := by
      rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot]
      have hbot : Jz.comap jz = ⊥ := Scheme.Hom.comap_ker_self jz
      calc Jz.comap (σP ≫ jz) = (Jz.comap jz).comap σP :=
            Scheme.IdealSheafData.comap_comp Jz σP jz
        _ = ⊥ := by rw [hbot, Scheme.IdealSheafData.comap_bot]
    rw [hfac, hkerCn] at h1
    exact h1
  haveI : IsClosedImmersion jz := by
    have e1 : Zov[X,Z].hom = Z.subschemeι ≫ X.hom := rfl
    rw [hjzdef, Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (inferInstance : IsClosedImmersion Z.subschemeι) inferInstance e1 (by simp)
  haveI : IsIso jz.toImage :=
    @IsClosedImmersion.instIsIsoSchemeToImage _ _ jz inferInstance
  set σZ : Z.subscheme ⟶ Jz.subscheme := σP ≫ jz.toImage with hσZdef
  have hσZ : σZ ≫ Jz.subschemeι = Z.subschemeι ≫ sliceX := by
    calc σZ ≫ Jz.subschemeι = σP ≫ (jz.toImage ≫ jz.ker.subschemeι) :=
          Category.assoc _ _ _
      _ = σP ≫ jz := by rw [Scheme.Hom.toImage_imageι]
      _ = Z.subschemeι ≫ sliceX := hfac
  set pr1Z : Jz.subscheme ⟶ Z.subscheme :=
    inv jz.toImage ≫ pullback.fst Zov[X,Z].hom PL[S].hom with hpr1Zdef
  have hσπ : σZ ≫ pr1Z = 𝟙 Z.subscheme := by
    calc σZ ≫ pr1Z = σP ≫ pullback.fst Zov[X,Z].hom PL[S].hom := by
          simp [hσZdef, hpr1Zdef]
      _ = 𝟙 Z.subscheme := hσPfst
  haveI : SmoothOfRelativeDimension 1 PL[S].hom :=
    Stacks.AlgebraicGeometry.projectiveSpaceOver.smoothOfRelativeDimension 1 S
  haveI : SmoothOfRelativeDimension 1 (pullback.fst Zov[X,Z].hom PL[S].hom) :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_pullback_fst _ _ 1
  haveI : SmoothOfRelativeDimension 1 pr1Z := by
    apply Stacks.AlgebraicGeometry.smoothOfRelativeDimension_of_iso pr1Z
      (pullback.fst Zov[X,Z].hom PL[S].hom) (asIso jz.toImage) (Iso.refl _)
    simp [hpr1Zdef]
  haveI : IsSeparated PL[S].hom :=
    inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  haveI : IsSeparated (pullback.fst Zov[X,Z].hom PL[S].hom) := inferInstance
  haveI : IsSeparated pr1Z := by
    rw [hpr1Zdef]
    infer_instance
  haveI : IsClosedImmersion σP :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id σP hσPfst
  haveI : IsClosedImmersion σZ := by
    rw [hσZdef]
    infer_instance
  -- The centre restricted to `Z × P¹` is the kernel of the zero section, hence invertible.
  have hkerσ : σZ.ker = (Cn[X,Z]).comap Jz.subschemeι := by
    have h := Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_ker_comp σZ Jz.subschemeι
    rw [hσZ, hkerCn] at h
    exact h.symm
  have hEC : σZ.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      σZ hσπ).isEffectiveCartier
  have hInvσ : σZ.ker.IsInvertible := by
    intro x
    obtain ⟨U, hxU, a, ha, hUa⟩ :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff σZ.ker).mp hEC x
    exact ⟨U, hxU, a, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a).mp ha, hUa⟩
  have hInv : ((Cn[X,Z]).comap Jz.subschemeι).IsInvertible := hkerσ ▸ hInvσ
  haveI : IsIso ((Cn[X,Z]).comap Jz.subschemeι).blowUpπ :=
    Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible
      ((Cn[X,Z]).comap Jz.subschemeι) hInv
  obtain ⟨e, he⟩ := AlgebraicGeometry.exists_iso_strictTransform_subscheme
    (D := Cn[X,Z]) (J := Jz) (π := (Cn[X,Z]).blowUpπ)
    (π' := ((Cn[X,Z]).comap Jz.subschemeι).blowUpπ)
    (Scheme.IdealSheafData.blowUp.isBlowUp (I := Cn[X,Z]))
    (Scheme.IdealSheafData.blowUp.isBlowUp (I := (Cn[X,Z]).comap Jz.subschemeι))
  let eT : T.subscheme ≅ Jz.subscheme :=
    e.symm ≪≫ asIso ((Cn[X,Z]).comap Jz.subschemeι).blowUpπ
  have heT : eT.hom ≫ Jz.subschemeι = T.subschemeι ≫ (Cn[X,Z]).blowUpπ := by
    change (e.inv ≫ ((Cn[X,Z]).comap Jz.subschemeι).blowUpπ) ≫ Jz.subschemeι =
      T.subschemeι ≫ (Cn[X,Z]).blowUpπ
    rw [Category.assoc, ← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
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
  have hmapinv : ∀ A : Jz.subscheme.IdealSheafData,
      A.map eT.inv = A.comap eT.hom := by
    intro A
    simp [Stacks.AlgebraicGeometry.Scheme.IdealSheafData.map_eq_comap_inv A eT.inv]
  have hker2 : (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ eT.inv).ker =
      E.comap T.subschemeι := by
    calc (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ eT.inv).ker
        = ((Cn[X,Z]).comap Jz.subschemeι).map eT.inv := rfl
      _ = ((Cn[X,Z]).comap Jz.subschemeι).comap eT.hom := hmapinv _
      _ = (Cn[X,Z]).comap (eT.hom ≫ Jz.subschemeι) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = (Cn[X,Z]).comap (T.subschemeι ≫ (Cn[X,Z]).blowUpπ) := by rw [heT]
      _ = ((Cn[X,Z]).comap (Cn[X,Z]).blowUpπ).comap T.subschemeι :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = E.comap T.subschemeι := rfl
  have hker2' : (E.comap T.subschemeι).subschemeι.ker ≤
      (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ eT.inv).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hker2]
  haveI hiso2 : IsIso (IsClosedImmersion.lift (E.comap T.subschemeι).subschemeι
      (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ eT.inv) hker2') :=
    IsClosedImmersion.isIso_lift _ _ (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hker2])
  let e2 : ((Cn[X,Z]).comap Jz.subschemeι).subscheme ≅ (E.comap T.subschemeι).subscheme :=
    asIso (IsClosedImmersion.lift (E.comap T.subschemeι).subschemeι
      (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ eT.inv) hker2')
  have he2 : e2.hom ≫ (E.comap T.subschemeι).subschemeι =
      ((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ eT.inv :=
    IsClosedImmersion.lift_fac _ _ _
  -- The centre inside `Z × P¹` is the centre itself.
  have hker3 : ((((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ Jz.subschemeι)).ker =
      Cn[X,Z] := by
    calc ((((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ Jz.subschemeι)).ker
        = ((Cn[X,Z]).comap Jz.subschemeι).map Jz.subschemeι := rfl
      _ = Cn[X,Z] := map_comap_of_ker_le Jz.subschemeι Cn[X,Z] (by
          rw [Scheme.IdealSheafData.ker_subschemeι]; exact hJzCn)
  have hker3' : (Cn[X,Z]).subschemeι.ker ≤
      (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ Jz.subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hker3]
  haveI hiso3 : IsIso (IsClosedImmersion.lift (Cn[X,Z]).subschemeι
      (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ Jz.subschemeι) hker3') :=
    IsClosedImmersion.isIso_lift _ _ (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hker3])
  let e3 : ((Cn[X,Z]).comap Jz.subschemeι).subscheme ≅ (Cn[X,Z]).subscheme :=
    asIso (IsClosedImmersion.lift (Cn[X,Z]).subschemeι
      (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ Jz.subschemeι) hker3')
  have he3 : e3.hom ≫ (Cn[X,Z]).subschemeι =
      ((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ Jz.subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  have he2' : e2.inv ≫ ((Cn[X,Z]).comap Jz.subschemeι).subschemeι =
      (E.comap T.subschemeι).subschemeι ≫ eT.hom := by
    calc e2.inv ≫ ((Cn[X,Z]).comap Jz.subschemeι).subschemeι
        = e2.inv ≫ (((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫ eT.inv) ≫ eT.hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = e2.inv ≫ e2.hom ≫ (E.comap T.subschemeι).subschemeι ≫ eT.hom := by
          rw [← he2]
          simp only [Category.assoc]
      _ = (E.comap T.subschemeι).subschemeι ≫ eT.hom := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let eInt : (T ⊔ E).subscheme ≅ (Cn[X,Z]).subscheme := e1.symm ≪≫ e2.symm ≪≫ e3
  have heInt : eInt.hom ≫ (Cn[X,Z]).subschemeι =
      (T ⊔ E).subschemeι ≫ (Cn[X,Z]).blowUpπ := by
    calc eInt.hom ≫ (Cn[X,Z]).subschemeι
        = (e1.inv ≫ (e2.inv ≫ e3.hom)) ≫ (Cn[X,Z]).subschemeι := rfl
      _ = e1.inv ≫ e2.inv ≫ e3.hom ≫ (Cn[X,Z]).subschemeι := by
          simp only [Category.assoc]
      _ = e1.inv ≫ e2.inv ≫ ((Cn[X,Z]).comap Jz.subschemeι).subschemeι ≫
            Jz.subschemeι := by
          rw [he3]
      _ = e1.inv ≫ (e2.inv ≫ ((Cn[X,Z]).comap Jz.subschemeι).subschemeι) ≫
            Jz.subschemeι := by
          simp only [Category.assoc]
      _ = e1.inv ≫ ((E.comap T.subschemeι).subschemeι ≫ eT.hom) ≫
            Jz.subschemeι := by
          rw [he2']
      _ = e1.inv ≫ (E.comap T.subschemeι).subschemeι ≫
            (eT.hom ≫ Jz.subschemeι) := by
          simp only [Category.assoc]
      _ = e1.inv ≫ (E.comap T.subschemeι).subschemeι ≫
            (T.subschemeι ≫ (Cn[X,Z]).blowUpπ) := by
          rw [heT]
      _ = e1.inv ≫ ((E.comap T.subschemeι).subschemeι ≫ T.subschemeι) ≫
            (Cn[X,Z]).blowUpπ := by
          simp only [Category.assoc]
      _ = e1.inv ≫ (e1.hom ≫ (T ⊔ E).subschemeι) ≫ (Cn[X,Z]).blowUpπ := by
          rw [← he1]
      _ = (e1.inv ≫ e1.hom) ≫ (T ⊔ E).subschemeι ≫ (Cn[X,Z]).blowUpπ := by
          simp only [Category.assoc]
      _ = (T ⊔ E).subschemeι ≫ (Cn[X,Z]).blowUpπ := by
          rw [Iso.inv_hom_id, Category.id_comp]
  -- The centre map into the exceptional divisor.
  let inclE : (T ⊔ E).subscheme ⟶ E.subscheme :=
    IsClosedImmersion.lift E.subschemeι (T ⊔ E).subschemeι (by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
      exact le_sup_right)
  have hinclE : inclE ≫ E.subschemeι = (T ⊔ E).subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  let a : Z.subscheme ⟶ E.subscheme :=
    (masterBlowupCentreSubschemeIso X Z).hom ≫ eInt.inv ≫ inclE
  have haE : a ≫ E.subschemeι =
      (masterBlowupCentreSubschemeIso X Z).hom ≫ eInt.inv ≫ (T ⊔ E).subschemeι := by
    calc a ≫ E.subschemeι
        = (masterBlowupCentreSubschemeIso X Z).hom ≫ eInt.inv ≫ inclE ≫
            E.subschemeι := rfl
      _ = (masterBlowupCentreSubschemeIso X Z).hom ≫ eInt.inv ≫
            (T ⊔ E).subschemeι := by
          simp only [Category.assoc, hinclE]
  have haπ : a ≫ E.subschemeι ≫ (Cn[X,Z]).blowUpπ =
      Z.subschemeι ≫ sliceX := by
    calc a ≫ E.subschemeι ≫ (Cn[X,Z]).blowUpπ
        = (masterBlowupCentreSubschemeIso X Z).hom ≫ eInt.inv ≫
            (T ⊔ E).subschemeι ≫ (Cn[X,Z]).blowUpπ := by
          rw [(Category.assoc a E.subschemeι (Cn[X,Z]).blowUpπ).symm, haE,
            Category.assoc (masterBlowupCentreSubschemeIso X Z).hom
              (eInt.inv ≫ (T ⊔ E).subschemeι) (Cn[X,Z]).blowUpπ]
          simp only [Category.assoc]
      _ = (masterBlowupCentreSubschemeIso X Z).hom ≫ eInt.inv ≫
            (eInt.hom ≫ (Cn[X,Z]).subschemeι) := by
          rw [← heInt]
      _ = (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι := by
          simp
      _ = Z.subschemeι ≫ sliceX := hA
  have haker : (a ≫ E.subschemeι).ker = T ⊔ E := by
    rw [haE, Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨⟨eT, heT⟩, ⟨eInt, heInt⟩, a, ?_, haker.symm⟩
  exact haπ

set_option backward.isDefEq.respectTransparency.types false in
/-- Product centre and its distinguished direction: over an arbitrary base, for a regular
closed immersion `Z` in `X` with `O_Z` quasi-coherent and `Proj_Z Sym(O_Z) → Z` an
isomorphism, given the centre map `a : Z → E` into the exceptional divisor of the
deformation blowup lying over the zero slice with kernel the strict transform of
`Z × P¹` plus the exceptional divisor, the centre inclusion is regular, the centre
module and the sum `F = C ⊕ O_Z` are quasi-coherent, the pulled-back centre module is
isomorphic to `F`, and under this identification `a` composed with the closed immersion
of the exceptional divisor into the projectivised centre module is the quotient section
of `P(F)` composed with the projective-bundle map of the identification. -/
@[blueprint "deformation_product_center_direction"]
theorem deformationProductCenterDirection
    {S : Scheme} (X : Over S)
    (Z : X.left.IdealSheafData)
    (hreg : IsRegularClosedImmersion Z.subschemeι)
    (hU : (𝟙_ Z.subscheme.Modules).IsQuasicoherent)
    (hP : IsIso (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU))
    (a : Z.subscheme ⟶ (Cn[X,Z]).exceptionalDivisor.subscheme)
    (ha : a ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)
    (hker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL[S]).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor =
      (a ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι).ker) :
    let J : (X ⊗ PL[S]).left.IdealSheafData := Cn[X,Z]
    ∃ (hregJ : IsRegularClosedImmersion J.subschemeι)
      (hJ : J.toModules.IsQuasicoherent)
      (hS : (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
        (𝟙_ Z.subscheme.Modules)).IsQuasicoherent)
      (α : (Scheme.Modules.pullback
          ((masterBlowupCentreSubschemeIso X Z).hom ≫ J.subschemeι)).obj
          J.toModules ≅
        biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
          (𝟙_ Z.subscheme.Modules)),
      (let F : Z.subscheme.Modules :=
          biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
            (𝟙_ Z.subscheme.Modules)
        let O := 𝟙_ Z.subscheme.Modules
        letI := hJ
        letI := hS
        letI := hU
        letI := hP
        let q : ((Scheme.Modules.pullback (𝟙 Z.subscheme)).obj F) ⟶ O :=
          (Scheme.Modules.pullbackId Z.subscheme).hom.app F ≫ biprod.snd
        letI : Epi q := by dsimp [q]; infer_instance
        a ≫ (J.exceptionalDivisor.subschemeι ≫
            @Scheme.IdealSheafData.blowUpToProjectiveBundle _ J hJ) =
          (inv O.projectiveBundleπ ≫
            Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme) F O q) ≫
            @Scheme.Modules.projectiveBundleMap _ _ _ _ _ _ _
              α.hom (@CategoryTheory.IsIso.epi_of_iso _ _ _ _ α.hom ⟨⟨α.inv, Iso.hom_inv_id α, Iso.inv_hom_id α⟩⟩)) := by
  intro J
  set sliceX : X.left ⟶ (X ⊗ PL[S]).left :=
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left with hsliceXdef
  set jz : (Zov[X,Z] ⊗ PL[S]).left ⟶ (X ⊗ PL[S]).left :=
    ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL[S]).left with hjzdef
  have hslice_fst : sliceX ≫ pullback.fst X.hom PL[S].hom = 𝟙 X.left := by
    simp [hsliceXdef]
  have hslice_snd : sliceX ≫ pullback.snd X.hom PL[S].hom =
      X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    simp [hsliceXdef]
  -- The master centre identification lies over the zero slice.
  have hA : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι =
      Z.subschemeι ≫ sliceX := by
    have hf : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.fst X.hom PL[S].hom = Z.subschemeι := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X Z
    have hs : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.snd X.hom PL[S].hom =
        Z.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X Z
    apply pullback.hom_ext
    · simp only [Category.assoc, hf, hslice_fst, Category.comp_id]
    · simp only [Category.assoc, hs, hslice_snd]
  have hkerCn : (Z.subschemeι ≫ sliceX).ker = Cn[X,Z] := by
    calc (Z.subschemeι ≫ sliceX).ker
        = ((masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι).ker := by
          rw [hA]
      _ = (Cn[X,Z]).subschemeι.ker := Scheme.Hom.ker_comp_of_isIso _ _
      _ = Cn[X,Z] := Scheme.IdealSheafData.ker_subschemeι _
  -- The zero section of `Z × P¹`.
  set σP : Z.subscheme ⟶ (Zov[X,Z] ⊗ PL[S]).left :=
    (slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)]).left with hσPdef
  have hσPfst : σP ≫ pullback.fst Zov[X,Z].hom PL[S].hom = 𝟙 Z.subscheme := by
    simp [hσPdef]
  have hσPsnd : σP ≫ pullback.snd Zov[X,Z].hom PL[S].hom =
      Z.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    simp [hσPdef]
  have hjzfst : jz ≫ pullback.fst X.hom PL[S].hom =
      pullback.fst Zov[X,Z].hom PL[S].hom ≫ Z.subschemeι := by
    rw [hjzdef]
    simpa using Over.tensorHom_left_fst X.hom PL[S].hom
      (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) (𝟙 PL[S])
  have hjzsnd : jz ≫ pullback.snd X.hom PL[S].hom =
      pullback.snd Zov[X,Z].hom PL[S].hom := by
    rw [hjzdef]
    simpa using Over.tensorHom_left_snd X.hom PL[S].hom
      (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) (𝟙 PL[S])
  have hfac : σP ≫ jz = Z.subschemeι ≫ sliceX := by
    apply pullback.hom_ext
    · calc (σP ≫ jz) ≫ pullback.fst X.hom PL[S].hom
          = σP ≫ (pullback.fst Zov[X,Z].hom PL[S].hom ≫ Z.subschemeι) := by
            rw [Category.assoc, hjzfst]
        _ = Z.subschemeι := by
            rw [← Category.assoc, hσPfst, Category.id_comp]
        _ = (Z.subschemeι ≫ sliceX) ≫ pullback.fst X.hom PL[S].hom := by
            rw [Category.assoc, hslice_fst, Category.comp_id]
    · calc (σP ≫ jz) ≫ pullback.snd X.hom PL[S].hom
          = σP ≫ pullback.snd Zov[X,Z].hom PL[S].hom := by
            rw [Category.assoc, hjzsnd]
        _ = Z.subschemeι ≫ X.hom ≫
              (scalingActionEndpoint (B := S) (0 : Fin 2)).left := hσPsnd
        _ = (Z.subschemeι ≫ sliceX) ≫ pullback.snd X.hom PL[S].hom := by
            rw [Category.assoc, hslice_snd]
  have : IsClosedImmersion jz := by
    have e1 : Zov[X,Z].hom = Z.subschemeι ≫ X.hom := rfl
    rw [hjzdef, Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (inferInstance : IsClosedImmersion Z.subschemeι) inferInstance e1 (by simp)
  let p := ProjectiveSpace.toBase (Fin 2) S
  let pX := pullback.fst X.hom p
  let pZ := pullback.fst Zov[X,Z].hom p
  let z := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hz : z ≫ p = 𝟙 S := (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  have : SmoothOfRelativeDimension 1 p := projective_space_smooth_relative_dimension 1
  have : IsSeparated p := inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  have : SmoothOfRelativeDimension 1 pX :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_pullback_fst _ _ 1
  have : SmoothOfRelativeDimension 1 pZ :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_pullback_fst _ _ 1
  have : IsSeparated pX := by unfold pX; infer_instance
  have : IsSeparated pZ := by unfold pZ; infer_instance
  have : Smooth pX := SmoothOfRelativeDimension.smooth 1 _
  have : IsClosedImmersion sliceX :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id sliceX (f := pX) hslice_fst
  have : IsClosedImmersion σP :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id σP (f := pZ) hσPfst
  change sliceX ≫ pX = 𝟙 _ at hslice_fst
  change jz ≫ pX = pZ ≫ Z.subschemeι at hjzfst
  change jz ≫ pullback.snd X.hom p = pullback.snd Zov[X,Z].hom p at hjzsnd
  have hregJ : IsRegularClosedImmersion J.subschemeι :=
    regularImmersionOfSmoothLift Z.subschemeι hreg pX J.subschemeι
      (masterBlowupCentreSubschemeIso X Z)
      (by rw [← Category.assoc, hA, Category.assoc, hslice_fst, Category.comp_id])
  have hJ : J.toModules.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso (sheafToModulesIso J)
      (Scheme.IdealSheafData.isQuasicoherent_sheaf J)
  let N := (Scheme.Hom.conormal Z.subschemeι).obj
  let O := 𝟙_ Z.subscheme.Modules
  have : N.IsQuasicoherent := (Scheme.Hom.conormal Z.subschemeι).property
  have hS : (biprod (C := Z.subscheme.Modules) N O).IsQuasicoherent := by
    have : O.IsQuasicoherent := hU
    infer_instance
  let f := (masterBlowupCentreSubschemeIso X Z).hom ≫ J.subschemeι
  have hf : f = σP ≫ jz := hA.trans hfac.symm
  let A := Z.comap pX
  let B := sliceX.ker
  have hK : J = A ⊔ B := by
    have hm : Z.subschemeι.ker = A.comap sliceX := by
      unfold A
      rw [← Scheme.IdealSheafData.comap_comp, hslice_fst,
        Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.ker_subschemeι]
    exact hkerCn.symm.trans
      ((Stacks.AlgebraicGeometry.Scheme.ker_comp_eq_sup_of_ker_eq_comap
        Z.subschemeι sliceX A hm).trans (sup_comm B A))
  have hsq : IsPullback pZ jz Z.subschemeι pX := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd X.hom p) (v₂₂ := X.hom)
      (h₃₁ := p) ?_ hjzfst.symm (IsPullback.of_hasPullback X.hom p)
    rw [hjzsnd]
    exact IsPullback.of_hasPullback Zov[X,Z].hom p
  obtain ⟨hB, hi⟩ := cartierSectionKernelBaseChange pZ jz Z.subschemeι pX hsq
    sliceX σP hslice_fst hσPfst hfac
  have hEC : σP.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      σP (f := pZ) hσPfst).isEffectiveCartier
  have hA0 : A.comap jz = ⊥ := by
    unfold A
    rw [← Scheme.IdealSheafData.comap_comp, hjzfst,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_subschemeι_eq_bot,
      Scheme.IdealSheafData.comap_bot]
  have hc : (J.comap jz).IsEffectiveCartier := by
    rw [hK, Scheme.IdealSheafData.comap_sup, hA0, bot_sup_eq, ← hB]
    exact hEC
  have hBmono : Mono ((Scheme.Modules.pullback jz).map B.sheafι) := by
    have : IsIso (B.pullbackSheafHom jz) := hi
    have : Mono (B.pullbackSheafHom jz ≫ (B.comap jz).sheafι) := inferInstance
    rw [B.pullbackSheafHom_sheafι] at this
    exact mono_of_mono _ (Scheme.Modules.pullbackObjUnitIso jz).hom
  have : Flat (sliceX ≫ pX) := by rw [hslice_fst]; infer_instance
  have hAmono : Mono ((Scheme.Modules.pullback sliceX).map A.sheafι) :=
    mono_pullback_comap_sheafι Z pX sliceX
  have hfp : f ≫ pX = Z.subschemeι := by
    change ((masterBlowupCentreSubschemeIso X Z).hom ≫ J.subschemeι) ≫ _ = _
    rw [hA, Category.assoc, hslice_fst, Category.comp_id]
  let eA : N ≅ (Scheme.Modules.pullback f).obj A.sheaf :=
    Scheme.Hom.conormalObjIsoPullbackKer Z.subschemeι ≪≫
      eqToIso (congrArg (fun D : X.left.IdealSheafData =>
        (Scheme.Modules.pullback Z.subschemeι).obj D.sheaf) Z.ker_subschemeι) ≪≫
      (Scheme.Modules.pullbackCongr hfp.symm).app Z.sheaf ≪≫
      Scheme.IdealSheafData.pullbackCompComapSheafIso Z pX f rfl
  let M := σP.ker.sheaf
  have : M.IsQuasicoherent := Scheme.IdealSheafData.isQuasicoherent_sheaf σP.ker
  have hM : ∀ h : M.IsQuasicoherent, IsIso (@Scheme.Modules.projectiveBundleπ _ M h) := by
    rw [show M = hEC.toInvertibleSheaf.obj from hEC.toInvertibleSheaf_obj.symm]
    intro
    exact invertibleSheaf_projectiveBundleπ_isIso hEC.toInvertibleSheaf
  have : IsIso M.projectiveBundleπ := hM _
  let t : (Scheme.Modules.pullback jz).obj B.sheaf ≅ M :=
    asIso (B.pullbackSheafHom jz) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf hB.symm)
  obtain ⟨hkerP, hiP⟩ := cartierSectionKernelBaseChange pZ
    (pullback.snd Zov[X,Z].hom p) Zov[X,Z].hom p
    (IsPullback.of_hasPullback Zov[X,Z].hom p) z σP hz hσPfst hσPsnd
  obtain ⟨e0⟩ := scalingEndpointZeroConormalTrivial S
  let b : (Scheme.Modules.pullback σP).obj M ≅ O :=
    (Scheme.IdealSheafData.pullbackCompComapSheafIso z.ker
      (pullback.snd Zov[X,Z].hom p) σP hkerP.symm).symm ≪≫
      (Scheme.Modules.pullbackCongr hσPsnd).app z.ker.sheaf ≪≫
      (Scheme.Modules.pullbackComp Zov[X,Z].hom z).symm.app z.ker.sheaf ≪≫
      (Scheme.Modules.pullback Zov[X,Z].hom).mapIso e0 ≪≫
      Scheme.Modules.pullbackObjUnitIso Zov[X,Z].hom
  obtain ⟨α, φ, hφ, hφproj⟩ := idealSumLineDirection A B J hK sliceX Z.subschemeι jz
    σP f hA hf hAmono (Scheme.Hom.comap_ker_self sliceX) hBmono hA0 eA t b
  obtain ⟨⟨e, he⟩, _⟩ := deformationStrictTransformComparison X Z
  have hka : jz.ker.strictTransform J ≤ (a ≫ J.exceptionalDivisor.subschemeι).ker :=
    le_sup_left.trans hker.le
  have hma : (a ≫ J.exceptionalDivisor.subschemeι) ≫ J.blowUpπ = σP ≫ jz :=
    (Category.assoc _ _ _).trans (ha.trans hfac.symm)
  refine ⟨hregJ, hJ, hS, α, ?_⟩
  have : O.IsQuasicoherent := hU
  have : IsIso O.projectiveBundleπ := hP
  have hdir := strictTransformLineQuotient J jz hc e he σP _ hma hka M φ
  rw [Category.assoc] at hdir
  exact hdir.trans (projectiveBundleDirectionComposition jz σP f hf J.toModules M
    (N ⊞ O) O φ b.hom α.hom biprod.snd hφproj)

set_option backward.isDefEq.respectTransparency.types false in
/-- Exceptional comparison with a prescribed conormal identification: for a regular centre
`J` in a scheme `Y`, an isomorphism `c` of its subscheme with a scheme `B`, quasi-coherent
modules `J.toModules` on `Y` and `F` on `B`, and an isomorphism `α` of the pullback of
`J.toModules` along `c.inv` followed by the centre inclusion with `F`, the exceptional
divisor is isomorphic over `B` (via the exceptional projection followed by `c`) to the
projective bundle of `F`, compatibly with the closed immersion into the projectivised
centre module along the projective-bundle map of `α`; moreover the exceptional divisor is
effective Cartier, the pulled-back `F` maps epimorphically to its restricted invertible
ideal, and on every affine chart of `B` this restricted ideal is the degree-one twisting
sheaf with the pulled-back sections sent to the degree-one generators. -/
@[blueprint "deformation_exceptional_comparison"]
theorem deformationExceptionalComparison
    {Y B : Scheme} (J : Y.IdealSheafData) (F : B.Modules)
    [hJ : J.toModules.IsQuasicoherent] [hF : F.IsQuasicoherent]
    (hregJ : IsRegularClosedImmersion J.subschemeι)
    (c : J.subscheme ≅ B)
    (α : (Scheme.Modules.pullback (c.inv ≫ J.subschemeι)).obj J.toModules ≅ F) :
    ∃ (e : J.exceptionalDivisor.subscheme ≅ @Scheme.Modules.projectiveBundle _ F hF)
      (_ : e.hom ≫ @Scheme.Modules.projectiveBundleπ _ F hF = π[J] ≫ c.hom)
      (_ : e.hom ≫ Scheme.Modules.projectiveBundleMap (c.inv ≫ J.subschemeι)
          J.toModules F α.hom =
        J.exceptionalDivisor.subschemeι ≫ J.blowUpToProjectiveBundle)
      (hC : J.exceptionalDivisor.IsEffectiveCartier)
      (q : (Scheme.Modules.pullback (π[J] ≫ c.hom)).obj F ⟶
        ((InvertibleSheaf.pullback J.exceptionalDivisor.subschemeι).obj
          hC.toInvertibleSheaf).obj),
      Epi q ∧
      let E := J.exceptionalDivisor
      let L := ((InvertibleSheaf.pullback E.subschemeι).obj hC.toInvertibleSheaf).obj
      let πD : E.subscheme ⟶ B := π[J] ≫ c.hom
      letI := hF
      ∀ U : B.affineOpens,
        let f := colimit.ι (projectiveBundleGluingData F).functor U ≫ e.inv
        ∃ (h : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1))
          (eU : (Scheme.Modules.pullback f).obj L ≅
            Proj.twistingSheaf (SymmetricAlgebra.grading Γ(B, U) Γ(F, U)) 1),
          ∀ m : Γ(F, U),
            eU.hom.app ⊤ (f.pullbackSectionsLE L (πD ⁻¹ᵁ U.1) ⊤ h
              (q.app (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 m))) =
                Proj.toTwistingSheaf _ (j := 1) rfl ⊤
                  ⟨SymmetricAlgebra.ι Γ(B, U) Γ(F, U) m, by
                    simp [SymmetricAlgebra.grading]⟩ := by
  exact HodgeAtoms.deformationExceptionalComparisonAux J F hregJ c α

set_option backward.isDefEq.respectTransparency.types false in
/-- Over an arbitrary base scheme, for a regular closed immersion, the center of the deformation blowup is `Z` placed in the zero slice; its exceptional divisor is the projective bundle of the conormal sheaf plus the trivial line, effective Cartier, with the universal Serre quotient chart by chart; and the section from the trivial summand lies over the zero slice and cuts out the intersection of the exceptional divisor with the strict transform of `Z × P¹`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.deformation_exceptional_data"]
theorem degenerationDeformationExceptionalData
    {S : Scheme} (X : Over S)
    (Z : X.left.IdealSheafData)
    (hreg : IsRegularClosedImmersion Z.subschemeι)
    (hU : (𝟙_ Z.subscheme.Modules).IsQuasicoherent)
    (hP : IsIso (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU)) :
    ∃ (c : (Cn[X,Z]).subscheme ≅ Z.subscheme)
      (_ : c.hom ≫ Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left =
        (Cn[X,Z]).subschemeι)
      (hS : (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)).IsQuasicoherent)
      (e : (Cn[X,Z]).exceptionalDivisor.subscheme ≅ @Scheme.Modules.projectiveBundle _
        (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)) hS)
      (_ : e.hom ≫ @Scheme.Modules.projectiveBundleπ _
        (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)) hS = π[Cn[X,Z]] ≫ c.hom)
      (z0 : Z.subscheme ⟶ (Cn[X,Z]).exceptionalDivisor.subscheme)
      (_ : let F : Z.subscheme.Modules :=
          biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)
        let O := 𝟙_ Z.subscheme.Modules
        letI := hS
        letI := hU
        letI := hP
        let q : ((Scheme.Modules.pullback (𝟙 Z.subscheme)).obj F) ⟶ O :=
          (Scheme.Modules.pullbackId Z.subscheme).hom.app F ≫ biprod.snd
        letI : Epi q := by dsimp [q]; infer_instance
        z0 ≫ e.hom =
          inv O.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme) F O q)
      (_ : z0 ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpπ =
        Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)
      (_ : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL[S]).left.ker.strictTransform
          (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor =
        (z0 ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι).ker)
      (hC : (Cn[X,Z]).exceptionalDivisor.IsEffectiveCartier)
      (q : (Scheme.Modules.pullback (π[Cn[X,Z]] ≫ c.hom)).obj
          (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)) ⟶
        ((InvertibleSheaf.pullback (Cn[X,Z]).exceptionalDivisor.subschemeι).obj
          hC.toInvertibleSheaf).obj),
      Epi q ∧
      let E := (Cn[X,Z]).exceptionalDivisor
      let L := ((InvertibleSheaf.pullback E.subschemeι).obj hC.toInvertibleSheaf).obj
      let F : Z.subscheme.Modules :=
          biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj (𝟙_ Z.subscheme.Modules)
      let πD : E.subscheme ⟶ Z.subscheme := π[Cn[X,Z]] ≫ c.hom
      letI := hS
      ∀ U : Z.subscheme.affineOpens,
        let f := colimit.ι (projectiveBundleGluingData F).functor U ≫ e.inv
        ∃ (h : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1))
          (e : (Scheme.Modules.pullback f).obj L ≅
            Proj.twistingSheaf (SymmetricAlgebra.grading Γ(Z.subscheme, U) Γ(F, U)) 1),
          ∀ m : Γ(F, U),
            e.hom.app ⊤ (f.pullbackSectionsLE L (πD ⁻¹ᵁ U.1) ⊤ h
              (q.app (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 m))) =
                Proj.toTwistingSheaf _ (j := 1) rfl ⊤
                  ⟨SymmetricAlgebra.ι Γ(Z.subscheme, U) Γ(F, U) m, by
                    simp [SymmetricAlgebra.grading]⟩ := by
  classical
  obtain ⟨_, _, a, ha, hker⟩ := deformationStrictTransformComparison X Z
  have hslice_fst : (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left ≫
        pullback.fst X.hom PL[S].hom = 𝟙 X.left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ fst X PL[S] = 𝟙 X)
    simpa using h
  have hslice_snd : (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left ≫
        pullback.snd X.hom PL[S].hom =
      X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ snd X PL[S] =
          toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
    simpa using h
  have hA : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
    have hf : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.fst X.hom PL[S].hom = Z.subschemeι := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X Z
    have hs : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.snd X.hom PL[S].hom =
        Z.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X Z
    apply pullback.hom_ext
    · simp only [Category.assoc, hf, hslice_fst, Category.comp_id]
    · simp only [Category.assoc, hs, hslice_snd]
  have hc : (masterBlowupCentreSubschemeIso X Z).symm.hom ≫ Z.subschemeι ≫
        (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left =
      (Cn[X,Z]).subschemeι := by
    show (masterBlowupCentreSubschemeIso X Z).inv ≫ Z.subschemeι ≫
        (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left = _
    rw [← hA, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  obtain ⟨hregJ, hJ, hS, α, hαeq⟩ :=
    deformationProductCenterDirection X Z hreg hU hP a ha hker
  letI := hJ
  letI := hS
  letI := hP
  letI : IsIso α.hom := ⟨⟨α.inv, Iso.hom_inv_id α, Iso.inv_hom_id α⟩⟩
  haveI : Epi ((Scheme.Modules.pullbackId Z.subscheme).hom.app
      (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
        (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd) := by infer_instance
  have hα : a ≫ ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫
        (Cn[X,Z]).blowUpToProjectiveBundle) =
      (inv (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) ≫
        Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme)
          (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
            (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
          ((Scheme.Modules.pullbackId Z.subscheme).hom.app
            (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
              (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd)) ≫
        @Scheme.Modules.projectiveBundleMap _ _ _ _ _ _ _ α.hom (@CategoryTheory.IsIso.epi_of_iso _ _ _ _ α.hom ⟨⟨α.inv, Iso.hom_inv_id α, Iso.inv_hom_id α⟩⟩) := hαeq
  obtain ⟨e, he, hetri, hC, q, hqepi, hchart⟩ :=
    deformationExceptionalComparison (Cn[X,Z])
      (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
        (𝟙_ Z.subscheme.Modules)) hregJ (masterBlowupCentreSubschemeIso X Z).symm α
  obtain ⟨z0, hz, hover⟩ :=
    deformationZ0OverCenter X Z hU hP (masterBlowupCentreSubschemeIso X Z).symm hc hS e he
  have hz' : z0 ≫ e.hom =
      inv (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) ≫
        Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme)
          (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
            (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
          ((Scheme.Modules.pullbackId Z.subscheme).hom.app
            (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
              (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd) := hz
  haveI : IsClosedImmersion ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫
      (Cn[X,Z]).blowUpToProjectiveBundle) := by
    haveI := Scheme.IdealSheafData.isClosedImmersion_blowUpToProjectiveBundle (Cn[X,Z])
    infer_instance
  have hEq : z0 ≫ ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫
        (Cn[X,Z]).blowUpToProjectiveBundle) =
      a ≫ ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫
        (Cn[X,Z]).blowUpToProjectiveBundle) :=
    calc z0 ≫ ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫ (Cn[X,Z]).blowUpToProjectiveBundle)
        = (z0 ≫ e.hom) ≫ @Scheme.Modules.projectiveBundleMap _ _ _ _ _ _ _ α.hom (@CategoryTheory.IsIso.epi_of_iso _ _ _ _ α.hom ⟨⟨α.inv, Iso.hom_inv_id α, Iso.inv_hom_id α⟩⟩) :=
          (congrArg (z0 ≫ ·) hetri).symm.trans (Category.assoc z0 e.hom _)
      _ = (inv (@Scheme.Modules.projectiveBundleπ _ (𝟙_ Z.subscheme.Modules) hU) ≫
            Scheme.Modules.projectiveBundleMap (𝟙 Z.subscheme)
              (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
                (𝟙_ Z.subscheme.Modules)) (𝟙_ Z.subscheme.Modules)
              ((Scheme.Modules.pullbackId Z.subscheme).hom.app
                (biprod (C := Z.subscheme.Modules) (Scheme.Hom.conormal Z.subschemeι).obj
                  (𝟙_ Z.subscheme.Modules)) ≫ biprod.snd)) ≫
            @Scheme.Modules.projectiveBundleMap _ _ _ _ _ _ _ α.hom (@CategoryTheory.IsIso.epi_of_iso _ _ _ _ α.hom ⟨⟨α.inv, Iso.hom_inv_id α, Iso.inv_hom_id α⟩⟩) := by
          rw [hz']
      _ = a ≫ ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫
            (Cn[X,Z]).blowUpToProjectiveBundle) := hα.symm
  have hza : z0 = a :=
    (cancel_mono ((Cn[X,Z]).exceptionalDivisor.subschemeι ≫
      (Cn[X,Z]).blowUpToProjectiveBundle)).mp hEq
  have hkerz : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL[S]).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor =
      (z0 ≫ (Cn[X,Z]).exceptionalDivisor.subschemeι).ker := by
    rw [hza]
    exact hker
  refine ⟨(masterBlowupCentreSubschemeIso X Z).symm, hc, hS, e, he, z0, hz, hover,
    hkerz, hC, q, hqepi, hchart⟩

end HodgeAtoms
