module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.contracted_linear
import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback.infinity_restriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_class_contracted
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.degree_shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.master_infinity_weight_class
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Let `ρ` be an injective map of algebras into a product of three algebras, `c` an element with
`ρ c = (0, κ, κ)` for a unit scalar `κ`, and `M` a linear map commuting with `c`. If the first
component of `ρ v` is zero, so is the first component of `ρ (M v)`. -/
private theorem fst_restriction_eq_zero_of_commute {K R A₁ A₂ A₃ : Type*} [CommRing K] [Ring R]
    [Algebra K R] [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂] [Ring A₃] [Algebra K A₃]
    (ρ : R →ₐ[K] A₁ × A₂ × A₃) (hρ : Function.Injective ρ) (M : R →ₗ[K] R) (κ : K) (hκ : IsUnit κ)
    (c : R) (hc : ρ c = (0, κ • 1, κ • 1)) (hM : ∀ v, M (c * v) = c * M v) (v : R)
    (hv : (ρ v).1 = 0) : (ρ (M v)).1 = 0 := by
  have hcv : c * v = κ • v := by
    apply hρ
    rw [map_mul, map_smul, hc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 0 * (ρ v).1 = κ • (ρ v).1
      rw [hv, zero_mul, smul_zero]
    · change (κ • 1) * (ρ v).2.1 = κ • (ρ v).2.1
      rw [smul_mul_assoc, one_mul]
    · change (κ • 1) * (ρ v).2.2 = κ • (ρ v).2.2
      rw [smul_mul_assoc, one_mul]
  have h1 : ρ (c * M v) = ρ (κ • M v) := by rw [← hM, hcv, map_smul]
  have h2 : (0 : A₁) = κ • (ρ (M v)).1 := by
    have h := congrArg Prod.fst h1
    rw [map_mul, map_smul, hc] at h
    change 0 * (ρ (M v)).1 = κ • (ρ (M v)).1 at h
    rwa [zero_mul] at h
  exact (hκ.smul_eq_zero).mp h2.symm

/-- The equivariant parameter is a unit in the homogeneous localization. -/
private theorem isUnit_parameter :
    IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (MvPolynomial.X true)) :=
  IsLocalization.map_units (HomogeneousParameterLocalization ℂ)
    (⟨MvPolynomial.X true, Submonoid.subset_closure
      ⟨MvPolynomial.X_ne_zero _, 1, MvPolynomial.isHomogeneous_X _ _⟩⟩ :
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})

/-- The localized equivariant parameter is the scalar `λ`. -/
private theorem localizedLambda_eq_smul (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] :
    localizedLambda F = algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (MvPolynomial.X true) • (1 : LocalizedBorelLoopCohomology F ℂ) := by
  rw [localizedLambda_def, IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
    (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ),
    Algebra.algebraMap_eq_smul_one]

/-- The three localized restrictions of an unlocalized loop are the restrictions of its
coefficients. -/
@[blueprint "master_borel_restriction_hom_loop"]
theorem masterBorelRestrictionHom_borelLoopToRational
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    ∀ p : BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
      masterBorelRestrictionHom X.over I g
          (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) p) =
        (borelLoopToRational _ (borelLoopMap ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap p),
          borelLoopToRational _ (borelLoopMap
            ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap p),
          borelLoopToRational _ (borelLoopMap
            ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap p)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  intro ρ p
  refine (masterBorelRestrictionHom_apply X.over I g (borelLoopToRational
    (ComplexPoint (masterEquivariantTarget X I).over) p)).trans ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine (localizedBorelPullback_borelLoopToRational
      (Point.continuousMap g.infinityComponent) _ p).trans ?_
    refine congrArg (borelLoopToRational (ComplexPoint X.over)) ?_
    refine (borelLoopPullback_eq_borelLoopMap _ _ p).trans ?_
    refine congrArg (fun L => borelLoopMap L p) (LinearMap.ext fun v => ?_)
    exact (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g v)).symm
  · refine (localizedBorelPullback_borelLoopToRational
      (Point.continuousMap g.centerComponent) _ p).trans ?_
    refine congrArg (borelLoopToRational
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) ?_
    refine (borelLoopPullback_eq_borelLoopMap _ _ p).trans ?_
    refine congrArg (fun L => borelLoopMap L p) (LinearMap.ext fun v => ?_)
    exact (congrArg (fun t => t.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g v)).symm
  · refine (localizedBorelPullback_borelLoopToRational
      (Point.continuousMap g.special) _ p).trans ?_
    refine congrArg (borelLoopToRational
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))) ?_
    refine (borelLoopPullback_eq_borelLoopMap _ _ p).trans ?_
    refine congrArg (fun L => borelLoopMap L p) (LinearMap.ext fun v => ?_)
    exact (congrArg (fun t => t.2.2) (masterBorelRestriction_apply (R := ℂ) X.over I g v)).symm

/-- A linear map on loops applied to a constant loop. -/
private theorem borelLoopMap_C {A B : Type} [TopologicalSpace A] [MulAction ℂˣ A]
    [ContinuousSMul ℂˣ A] [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (L : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ) (a : BorelCohomologyRing A ℂ) :
    borelLoopMap L (Polynomial.C a) = Polynomial.C (L a) := by
  refine Polynomial.ext fun n => ?_
  rw [borelLoopMap_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  · rfl
  · exact map_zero L

/-- Let `d` be an effective curve class of the master blowup `W` whose coordinate is not of the
form `x - y` plus the coordinate of an effective class. The coefficient of `Q^d` of the
equivariant fundamental solution of `W`, applied to a class pushed forward from the exceptional
divisor, restricts to zero on the fixed component at infinity. -/
@[blueprint "master_fundamental_solution_exceptional_infinity_component"]
theorem masterFundamentalSolution_exceptional_infinity_component
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    {J : Type} [LinearOrder J] (degree : J → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      J → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
    (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (m : J →₀ ℕ)
    (hd : ∀ d' : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap,
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g d ≠
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g d' +
          ((⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
            (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    ∀ gam : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ,
      (masterBorelRestrictionHom X.over I g
        (@equivariantFundamentalSolutionCoefficient (masterEquivariantTarget X I)
          (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
          (masterTarget_action_coordinates g) J _ degree bulk hbulk d m
          (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over)
            (borelLoopMap (masterBorelExceptionalGysinPullback X.over
              ⟨inferInstance, inferInstance⟩ I r hr hcodim g h) gam)))).1 = 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  intro gam
  -- the projective line with its two torus actions
  letI aP : ModObj (T).X Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI mP : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI cP : ContinuousSMul ℂˣ (ComplexPoint Pline) := complexPoint_continuousSMul Pline
  haveI : IsProper (Pline).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  haveI hsm : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
    projective_space_smooth_relative_dimension 1
  let B : SmoothProjectiveComplexVariety :=
    { scheme := (Pline).left
      structureMap := (Pline).hom
      isIntegral := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
      smooth := hsm.smooth
      projective := by
        haveI : IsClosedImmersion (𝟙 (Pline).left) := inferInstance
        exact ⟨⟨{ ambientDimension := 1, immersion := 𝟙 (Pline).left,
                  immersion_toBase := Category.id_comp _ }⟩⟩ }
  let f : (masterEquivariantTarget X I).over ⟶ B.over :=
    masterBlowupBlowdown X.over I ≫ snd X.over Pline
  have hbase : f.left ≫ B.structureMap = (masterEquivariantTarget X I).structureMap := Over.w f
  haveI hfp : IsProper f.left := by
    haveI : IsProper (f.left ≫ B.structureMap) := by rw [hbase]; infer_instance
    exact IsProper.of_comp f.left B.structureMap
  have hfT0 : IsModHom (T).X (masterBlowupBlowdown X.over I ≫ snd X.over Pline) := by
    letI a : ModObj (T).X (X.over ⊗ Pline) := projectiveLineScalingProductAction X.over aP
    have he : g.action.smul ≫ masterBlowupBlowdown X.over I =
        ((T).X ◁ masterBlowupBlowdown X.over I) ≫ a.smul := (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ snd X.over Pline = ((T).X ◁ snd X.over Pline) ≫ aP.smul := by
      change projectiveLineScalingProductMorphism X.over aP ≫ snd X.over Pline = _
      rw [projectiveLineScalingProductMorphism_def, lift_snd]
      refine congrArg (· ≫ aP.smul) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
    refine ⟨?_⟩
    change g.action.smul ≫ masterBlowupBlowdown X.over I ≫ snd X.over Pline =
      ((T).X ◁ (masterBlowupBlowdown X.over I ≫ snd X.over Pline)) ≫ aP.smul
    rw [← Category.assoc, he, Category.assoc, ha, ← Category.assoc, ← whiskerLeft_comp]
  have hfT := liftedTorusAction_isModHom g.action aP _ hfT0
  have hact := liftedTorusAction_coordinates aP
  obtain ⟨hpr, u, hu⟩ := exists_master_infinity_weight_class X.over I g
  have hcontr := masterCurveClass_pushforward_line_eq_zero X I r hr hcodim g ω f.left rfl hbase d hd
  -- multiplication by the weight class commutes with the coefficient
  let c := borelCohomologyRingPullback (R := ℂ)
    (Point.continuousMap (masterBlowupBlowdown X.over I ≫ snd X.over Pline)) hpr
    (DirectSum.lof ℂ ℕ _ 2 u)
  have hu2 : ∀ q, q ≠ 2 → (DirectSum.lof ℂ ℕ
      (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Pline) k : Type)) 2 u) q = 0 :=
    fun q hq => DirectSum.of_eq_of_ne _ _ _ hq
  have hcomm := @equivariantFundamentalSolutionCoefficient_contracted_mul
    (masterEquivariantTarget X I) B (masterTargetModObj g) (masterTargetMulAction g)
    (masterTarget_continuousSMul g) (Mod.scalarRestriction _ Pline) mP cP
    (masterTarget_action_coordinates g) hact f hfp hbase hfT hpr J _ degree bulk hbulk d m hcontr
    (DirectSum.lof ℂ ℕ _ 2 u) hu2
  refine fst_restriction_eq_zero_of_commute (masterBorelRestrictionHom X.over I g)
    (masterBorelRestrictionHom_bijective X.over I r hr hcodim g).injective _
    (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (MvPolynomial.X true))
    isUnit_parameter
    (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (Polynomial.C c))
    ?_ (fun v => ?_) _ ?_
  · refine (masterBorelRestrictionHom_borelLoopToRational X I g (Polynomial.C c)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine (congrArg (fun t => borelLoopToRational (ComplexPoint X.over) t)
        ((borelLoopMap_C _ c).trans (congrArg Polynomial.C (congrArg Prod.fst hu)))).trans ?_
      change borelLoopToRational _ (Polynomial.C 0) = 0
      rw [map_zero, map_zero]
    · exact (congrArg (fun t => borelLoopToRational
          (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) t)
        ((borelLoopMap_C _ c).trans (congrArg Polynomial.C (congrArg (fun t => t.2.1) hu)))).trans
        ((borelLoopToRational_C_lambda _).trans (localizedLambda_eq_smul _))
    · exact (congrArg (fun t => borelLoopToRational
          (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) t)
        ((borelLoopMap_C _ c).trans (congrArg Polynomial.C (congrArg (fun t => t.2.2) hu)))).trans
        ((borelLoopToRational_C_lambda _).trans (localizedLambda_eq_smul _))
  · rw [borelLoopToRational_apply]
    exact hcomm v
  · refine (congrArg Prod.fst (masterBorelRestrictionHom_borelLoopToRational X I g _)).trans ?_
    have h0 : ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap.comp
        (masterBorelExceptionalGysinPullback X.over ⟨inferInstance, inferInstance⟩ I r hr hcodim
          g h) = 0 :=
      LinearMap.ext fun b =>
        masterBorelExceptionalGysinPullback_infinity_restriction X I r hr hcodim g h b
    have h1 : borelLoopMap (0 : BorelCohomologyRing (ComplexPoint
        (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ →ₗ[ℂ]
          BorelCohomologyRing (ComplexPoint X.over) ℂ) gam = 0 := by
      refine Polynomial.ext fun n => ?_
      rw [borelLoopMap_coeff, LinearMap.zero_apply, Polynomial.coeff_zero]
    exact (congrArg (fun t => borelLoopToRational (ComplexPoint X.over) t)
      ((borelLoopMap_comp _ _ gam).trans
        ((congrArg (fun L => borelLoopMap L gam) h0).trans h1))).trans (map_zero _)

end HodgeAtoms
