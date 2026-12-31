module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.lineWeight
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityAction
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.fiberWeight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.time_section_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.projective_time_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityChart

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

open HodgeAtoms.Stack
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
local notation "U₁" => Proj.basicOpen 𝒜 (MvPolynomial.X 1)
local notation "s₁" => Proj.awayToSection 𝒜 (MvPolynomial.X 1)
  (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 1) 1
    (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)))
local notation "χ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

local notation "U₀" => Proj.basicOpen 𝒜 (MvPolynomial.X 0)
local notation "t₀" => Proj.awayToSection 𝒜 (MvPolynomial.X 0)
  (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
    (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)))
local notation "G₁" => T
set_option backward.isDefEq.respectTransparency false

theorem seidelEndMonomial (s : 𝟙_ (Over S) ⟶ T) (b : ℤ) :
    s.left.appTop χ[b] = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      (((ClosedPointAction.pointsEquiv s).val) ^ b) := by
  have hbridge : s.left.appTop χ[b] =
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((ClosedPointAction.firstStage s).ofConv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) := by
    have hcomp : s.left.appTop ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))) =
        (s.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) := by
      simpa using (appTop_comp_assoc s.left (eqToHom _) (𝟙 _) _).symm
    erw [hcomp]
    have hmap : s.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))) =
        Spec.map (CommRingCat.ofHom
          (ClosedPointAction.firstStage s).ofConv.toRingHom) := by
      have h1 := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
        (R := ℂ) (A := ℂ) (TauCeti.SplitTorus.characterGroup (Fin 1))
        (p := ((CategoryTheory.yonedaMon.obj (.mk G₁)).mapIso
          ClosedPointAction.baseIso.op).monCatIsoToMulEquiv s)
      have hp : (((CategoryTheory.yonedaMon.obj (.mk G₁)).mapIso
          ClosedPointAction.baseIso.op).monCatIsoToMulEquiv s).left = s.left := by
        show ((ClosedPointAction.baseIso (R := ℂ)).hom ≫ s).left = s.left
        rw [Over.comp_left]
        have hε : (ClosedPointAction.baseIso (R := ℂ)).hom.left = 𝟙 _ := by
          simp [ClosedPointAction.baseIso]
          exact AlgebraicGeometry.η_algSpec_left
        rw [hε, Category.id_comp]
      rw [hp] at h1
      exact h1
    rw [hmap]
    rw [AlgebraicGeometry.Spec.map_appTop]
    simp only [ConcreteCategory.comp_apply]
    congr 1
    exact congrArg (CommRingCat.ofHom
      (ClosedPointAction.firstStage s).ofConv.toRingHom) (Iso.hom_inv_id_apply _ _)
  have hmono := ClosedPointAction.monomial_pullback (ClosedPointAction.pointsEquiv s)
    (Finsupp.single (0 : Fin 1) b)
  rw [MulEquiv.symm_apply_apply] at hmono
  simp only [Finsupp.single_eq_same] at hmono
  rw [hbridge, hmono]
  congr 1
  simp

theorem seidelEndConormalEpi {Y : Scheme.{0}} (z : S ⟶ Y) [IsClosedImmersion z]
    (a : Y ⟶ Y) (ca : z ≫ a = 𝟙 _ ≫ z) (cb : z ≫ 𝟙 _ = 𝟙 _ ≫ z)
    (w : Γ(Y, ⊤)) (x : ℂ) (hx : x ≠ 1)
    (hw : z.appTop w = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv x)
    (h : conormalSquareMap ca = conormalSquareMap cb ≫
      globalSectionsSmul z.conormal.obj (z.appTop w)) :
    Epi (conormalSquareMap ca - conormalSquareMap cb) := by
  have hu : IsUnit (z.appTop w - 1) := by
    rw [hw, ← map_one (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom, ← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)).map _
  have hi : IsIso (globalSectionsSmul z.conormal.obj (z.appTop w - 1)) := by
    exact isIso_globalSectionsSmul_units _ hu.unit
  have hcb : IsIso (conormalSquareMap cb) := conormalSquareFlatIso (IsPullback.id_horiz z).flip
  have he : globalSectionsSmul z.conormal.obj (z.appTop w - 1) =
      globalSectionsSmul z.conormal.obj (z.appTop w) - 𝟙 _ := by
    apply eq_sub_iff_add_eq.mpr
    rw [← globalSectionsSmul_one z.conormal.obj, ← globalSectionsSmul_add, sub_add_cancel]
  rw [he] at hi
  rw [h, ← show conormalSquareMap cb ≫
      (globalSectionsSmul z.conormal.obj (z.appTop w) - 𝟙 _) =
      conormalSquareMap cb ≫ globalSectionsSmul z.conormal.obj (z.appTop w) -
      conormalSquareMap cb by rw [Preadditive.comp_sub, Category.comp_id]]
  infer_instance

/-- The endpoint conormal is a line with the scaling character at zero
and its inverse at infinity. -/
theorem seidelEndBaseCharacter (i : Fin 2) (b : ℂˣ) :
    letI : ModObj T Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let z := (scalingActionEndpoint (B := S) i).left
    let a := ((SemiCartesianMonoidalCategory.toUnit Pline ≫ ClosedPointAction.pointsEquiv.symm b) •
        (𝟙 Pline)).left
    ∃ (_ : IsClosedImmersion z) (ca : z ≫ a = 𝟙 _ ≫ z) (cb : z ≫ 𝟙 _ = 𝟙 _ ≫ z),
      Nonempty (𝟙_ (S).Modules ≅ z.conormal.obj) ∧
      ∃ w : Γ((Pline).left, ⊤),
        z.appTop w = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
          (b.val ^ (if i = 0 then (1 : ℤ) else -1)) ∧
        conormalSquareMap ca = conormalSquareMap cb ≫
          globalSectionsSmul z.conormal.obj (z.appTop w) := by
  let : ModObj T Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let t := ClosedPointAction.pointsEquiv.symm b
  let j := (scalingActionEndpoint (B := S) i).left
  have hj : j ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := Over.w (scalingActionEndpoint (B := S) i)
  have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
  have hc : IsClosedImmersion j := Scheme.Hom.isClosedImmersion_of_comp_eq_id j hj
  let a := ((SemiCartesianMonoidalCategory.toUnit Pline ≫ t) • (𝟙 Pline)).left
  let p := CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit Pline ≫ t) (𝟙 Pline)
  have ca : j ≫ a = 𝟙 _ ≫ j := by
    let : ModObj T (𝟙_ (Over S)) := ModObj.trivialAction _ _
    have hi : IsModHom T (scalingActionEndpoint (B := S) i) :=
      ⟨(scalingActionEndpoint_fixed (k := ℂ) (index := Fin 1) i).symm⟩
    exact seidelEndMotion_fixed_of_modHom (G := TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
      (scalingActionEndpoint (B := S) i) t
  have cb : j ≫ 𝟙 _ = 𝟙 _ ≫ j := by simp
  refine ⟨hc, ca, cb, ?_⟩
  have hp : p.left ≫ (snd T Pline).left = 𝟙 _ :=
    congrArg CommaMorphism.left (show p ≫ snd T Pline = 𝟙 Pline from CartesianMonoidalCategory.lift_snd _ _)
  have ha : p.left ≫ (ModObj.smul (M := T) (X := Pline)).left = a := rfl
  have hw (n : ℤ) : j.appTop (p.left.appTop ((fst T Pline).left.appTop χ[n])) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (b.val ^ n) := by
    have hf : p.left ≫ (fst T Pline).left = (SemiCartesianMonoidalCategory.toUnit Pline ≫ t).left :=
      congrArg CommaMorphism.left (show p ≫ fst T Pline = SemiCartesianMonoidalCategory.toUnit Pline ≫ t from CartesianMonoidalCategory.lift_fst _ _)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
      ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc, hf, Over.comp_left, ← Category.assoc]
    change ((j ≫ ProjectiveSpace.toBase (Fin 2) S) ≫ t.left).appTop _ = _
    erw [hj, Category.id_comp, seidelEndMonomial]
    simp [t]
  have prod : IsPullback (ProjectiveSpace.toBase (Fin 2) S) π₂
      (terminal.from S) (terminal.from (Proj 𝒜)) := IsPullback.of_hasPullback _ _
  fin_cases i
  · obtain ⟨k, hk, hkU, hz, hrange, hr, hzero⟩ := projectiveTimeChart
    obtain ⟨v, g, hg, hgs, hv⟩ :=
      productSectionConormalGenerator prod hj k U₀ hrange t₀ hkU hr hz hzero
    obtain ⟨hl, he⟩ := timeSection_weight (𝟙 Pline) (by simp)
    obtain ⟨hl', he'⟩ := pullbackChartWeightEquation p.left
      ((ModObj.smul (M := T) (X := Pline)).left ≫ (𝟙 Pline : Pline ⟶ Pline).left)
      ((snd T Pline).left ≫ (𝟙 Pline : Pline ⟶ Pline).left) a (𝟙 _) (𝟙 _)
      (by rw [Over.id_left, ← Category.assoc, ha]) (by rw [Over.id_left, ← Category.assoc, hp])
      (π₂ ⁻¹ᵁ U₀) ((π₂).app U₀ t₀) ((fst T Pline).left.appTop χ[1]) hl he
    refine ⟨⟨v⟩, _, hw 1, ?_⟩
    apply (cancel_epi ((Scheme.Modules.pullback (𝟙 S)).map v.hom)).mp
    rw [← Category.assoc]
    apply conormalSquareMap_weight ca cb _ g hg v.hom hv _ hl'
    have hg' : (j.ker.sheafι.val.app (Opposite.op (π₂ ⁻¹ᵁ U₀))).hom g = (π₂).app U₀ t₀ := hgs
    rw [hg']
    rw [Scheme.Hom.id_app] at he'
    exact he'
  · obtain ⟨k, hk, hkU, hz, hrange, hr, hzero⟩ := projectiveInfinityChart
    obtain ⟨v, g, hg, hgs, hv⟩ :=
      productSectionConormalGenerator prod hj k U₁ hrange s₁ hkU hr hz hzero
    obtain ⟨hl, he⟩ := projectiveInfinityCharacter
    obtain ⟨hl', he'⟩ := pullbackChartWeightEquation p.left
      ((ModObj.smul (M := T) (X := Pline)).left ≫ π₂)
      ((snd T Pline).left ≫ π₂) a (𝟙 _) π₂
      (by rw [← Category.assoc, ha]) (by rw [← Category.assoc, hp])
      U₁ s₁ ((fst T Pline).left.appTop χ[-1]) hl he
    refine ⟨⟨v⟩, _, hw (-1), ?_⟩
    apply (cancel_epi ((Scheme.Modules.pullback (𝟙 S)).map v.hom)).mp
    rw [← Category.assoc]
    apply conormalSquareMap_weight ca cb _ g hg v.hom hv _ hl'
    have hg' : (j.ker.sheafι.val.app (Opposite.op (π₂ ⁻¹ᵁ U₁))).hom g = (π₂).app U₁ s₁ := hgs
    rw [hg']
    exact he'

theorem seidelEndBaseMotion (i : Fin 2) (b : ℂˣ) (hb : b ≠ 1) :
    letI : ModObj T Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let z := (scalingActionEndpoint (B := S) i).left
    let a := ((SemiCartesianMonoidalCategory.toUnit Pline ≫ ClosedPointAction.pointsEquiv.symm b) •
        (𝟙 Pline)).left
    ∃ (_ : IsClosedImmersion z) (ca : z ≫ a = 𝟙 _ ≫ z) (cb : z ≫ 𝟙 _ = 𝟙 _ ≫ z),
      Epi (conormalSquareMap ca - conormalSquareMap cb) := by
  let : ModObj T Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  obtain ⟨hc, ca, cb, _, w, hw, he⟩ := seidelEndBaseCharacter i b
  refine ⟨hc, ca, cb, seidelEndConormalEpi _ _ ca cb w _ ?_ hw he⟩
  split <;> simpa using (show b.val ≠ 1 from fun h => hb (Units.ext h))

end HodgeAtoms
