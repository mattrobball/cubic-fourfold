module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character.api
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.character_ext
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import HodgeAtoms.Nodes.«def».iritani.localized_degree_two_restriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.center_path_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.degree_two_central
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.partial_fractions_translate
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_negate_z
import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import StacksFrontier.AlgebraicGeometry.Blowup.BlowUpIsProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.fixed_variety_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity

public import Mathlib.RepresentationTheory.Homological.Resolution

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


theorem seidelComponentForm_degree_two_key (k : ℤ) : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (z : Y), t • z = z)
    (J : LocalizedBorelLoopCohomology Y ℂ →ₗ[A] A)
    (f u v a : LocalizedBorelLoopCohomology Y ℂ) (s : ℂ),
    (∀ w, a * w = w * a) → (∀ w, localizedZ Y * w = w * localizedZ Y) →
    localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y a) =
      a - s • localizedZ Y →
    J (a * u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) -
      J (u * f * localizedBorelTranslate Y htriv k
        (localizedBorelLoopFlip Y (a * v))) =
    algebraMap P A (MvPolynomial.C s * MvPolynomial.X false) *
      J (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) := by
  intro Y _ _ _ htriv J f u v a s ha hz hτ
  have hτφ : localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y (a * v)) =
      (a - s • localizedZ Y) *
        localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v) := by
    simp only [map_mul, hτ]
  have h1 : a * u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v) =
      u * f * a * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v) := by
    rw [ha u, mul_assoc u a f, ha f, ← mul_assoc u f a]
  have h2 : u * f * (s • localizedZ Y) *
        localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v) =
      s • (localizedZ Y *
        (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v))) := by
    calc u * f * (s • localizedZ Y) *
            localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)
        = s • ((u * f) * localizedZ Y *
            localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) := by
          rw [show u * f * (s • localizedZ Y) = s • ((u * f) * localizedZ Y) from
              Algebra.mul_smul_comm s (u * f) (localizedZ Y), smul_mul_assoc]
      _ = s • (localizedZ Y *
            (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v))) := by
          congr 1
          rw [hz (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)),
            mul_assoc (u * f) (localizedZ Y)
              (localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)), hz,
            ← mul_assoc (u * f)
              (localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) (localizedZ Y)]
  have h3 : u * f * ((a - s • localizedZ Y) *
        localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) =
      u * f * a * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v) -
        s • (localizedZ Y *
          (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v))) := by
    rw [← mul_assoc (u * f) (a - s • localizedZ Y)
      (localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)), mul_sub, sub_mul, h2]
  have hJ : J (s • (localizedZ Y *
        (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)))) =
      algebraMap P A (MvPolynomial.C s * MvPolynomial.X false) *
        J (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) := by
    have hz2 : ∀ w : LocalizedBorelLoopCohomology Y ℂ, localizedZ Y * w =
        algebraMap P A (MvPolynomial.X false) • w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ => rw [mul_add, smul_add, hw₁, hw₂]
      | tmul a p =>
        rw [← borelLoopToRational_X, borelLoopToRational_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
          smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def,
          show algebraMap P (BorelLoopCohomologyRing Y ℂ) (MvPolynomial.X false) =
            Polynomial.X from borelLoopParamCenterHom_X_false Y _]
    have hs2 : ∀ w : LocalizedBorelLoopCohomology Y ℂ,
        s • w = algebraMap ℂ A s • w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ => rw [smul_add, smul_add, hw₁, hw₂]
      | tmul a p =>
        first
          | rfl
          | rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul]
            congr 1
            exact Algebra.smul_def s a
    have hCA : algebraMap P A (MvPolynomial.C s) = algebraMap ℂ A s := by
      have h1 : algebraMap ℂ P s = MvPolynomial.C s := by
        simp [MvPolynomial.algebraMap_eq]
      calc algebraMap P A (MvPolynomial.C s) = algebraMap P A (algebraMap ℂ P s) := by
            rw [← h1]
        _ = algebraMap ℂ A s := (IsScalarTower.algebraMap_apply ℂ P A s).symm
    calc J (s • (localizedZ Y *
            (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v))))
        = J (algebraMap ℂ A s • (algebraMap P A (MvPolynomial.X false) •
            (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)))) := by
          rw [hz2, hs2]
      _ = algebraMap ℂ A s •
            J (algebraMap P A (MvPolynomial.X false) •
              (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v))) := by
          rw [map_smul]
      _ = algebraMap ℂ A s • (algebraMap P A (MvPolynomial.X false) •
            J (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v))) := by
          rw [map_smul]
      _ = (algebraMap ℂ A s * algebraMap P A (MvPolynomial.X false)) •
            J (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) :=
          smul_smul _ _ _
      _ = (algebraMap ℂ A s * algebraMap P A (MvPolynomial.X false)) *
            J (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) :=
          smul_eq_mul _ _
      _ = algebraMap P A (MvPolynomial.C s * MvPolynomial.X false) *
            J (u * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y v)) := by
          rw [map_mul (algebraMap P A) (MvPolynomial.C s) (MvPolynomial.X false), hCA]
  rw [hτφ, h1, h3, map_sub, hJ]
  have hsub : ∀ a b : A, a - (a - b) = b := fun a b => by abel
  exact hsub _ _

theorem seidelComponentForm_degree_two_key_pull (k : ℤ) {Y Y' : Type} [TopologicalSpace Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (htriv : ∀ (t : ℂˣ) (z : Y), t • z = z)
    (F : LocalizedBorelLoopCohomology Y' ℂ →ₐ[A] LocalizedBorelLoopCohomology Y ℂ)
    (J : LocalizedBorelLoopCohomology Y ℂ →ₗ[A] A) (f : LocalizedBorelLoopCohomology Y ℂ)
    (h x y : LocalizedBorelLoopCohomology Y' ℂ) (s : ℂ)
    (ha : ∀ w : LocalizedBorelLoopCohomology Y ℂ, F h * w = w * F h)
    (hz : ∀ w : LocalizedBorelLoopCohomology Y ℂ, localizedZ Y * w = w * localizedZ Y)
    (hτ : localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y (F h)) =
      F h - s • localizedZ Y) :
    J (F (h * x) * f *
        localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y (F y))) -
      J (F x * f *
        localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y (F (h * y)))) =
    algebraMap P A (MvPolynomial.C s * MvPolynomial.X false) *
      J (F x * f *
        localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y (F y))) := by
  rw [map_mul F, map_mul F]
  exact seidelComponentForm_degree_two_key k htriv J f (F x) (F y) (F h) s ha hz hτ

theorem seidelComponentForm_degree_two_flipOrd : ∀ {Y : Type} [TopologicalSpace Y] (aOrd : OrdinaryCohomologyRing Y ℂ),
    letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
    letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
    localizedBorelLoopFlip Y (embedOrdinaryToLocalized Y aOrd) =
      embedOrdinaryToLocalized Y aOrd := by
  intro Y _ aOrd
  letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
  letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
  show localizedBorelLoopFlip Y (embedOrdinaryToLocalized Y aOrd) =
    embedOrdinaryToLocalized Y aOrd
  rw [(embedOrdinaryToLocalized_spec).1 Y aOrd,
    localizedBorelLoopFlip_trivialAction Y (fun _ _ => rfl) 1 aOrd, map_one]

theorem seidelComponentForm_degree_two_translateOrd (k : ℤ) : ∀ {Y : Type} [TopologicalSpace Y] (aOrd : OrdinaryCohomologyRing Y ℂ),
    letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
    letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
    localizedBorelTranslate Y (fun _ _ => rfl) k (embedOrdinaryToLocalized Y aOrd) =
      embedOrdinaryToLocalized Y aOrd := by
  intro Y _ aOrd
  letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
  letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
  show localizedBorelTranslate Y (fun _ _ => rfl) k (embedOrdinaryToLocalized Y aOrd) =
    embedOrdinaryToLocalized Y aOrd
  rw [(embedOrdinaryToLocalized_spec).1 Y aOrd,
    localizedBorelTranslate_hom_one Y (fun _ _ => rfl) k aOrd]

theorem seidelComponentForm_degree_two_flipLambda : ∀ {Y : Type} [TopologicalSpace Y],
    letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
    letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
    localizedBorelLoopFlip Y (localizedLambda Y) = localizedLambda Y := by
  intro Y _
  letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
  letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
  show localizedBorelLoopFlip Y (localizedLambda Y) = localizedLambda Y
  rw [localizedLambda_eq_tmul, localizedBorelLoopFlip_tmul, map_one, borelLoopNegateZ_C]

theorem seidelComponentForm_degree_two_centOrd : ∀ {Y : Type} [TopologicalSpace Y] (aOrd : OrdinaryCohomologyRing Y ℂ),
    letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
    letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
    (∀ q, q ≠ 2 → aOrd q = 0) → ∀ w : LocalizedBorelLoopCohomology Y ℂ,
      embedOrdinaryToLocalized Y aOrd * w = w * embedOrdinaryToLocalized Y aOrd := by
  intro Y _ aOrd
  letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
  letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
  intro ha w
  have ho : embedOrdinaryToLocalized Y aOrd =
      (1 : A) ⊗ₜ[P] (Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) :
        BorelLoopCohomologyRing Y ℂ) := by
    show embedOrdinaryToLocalized Y aOrd = _
    rw [(embedOrdinaryToLocalized_spec).1 Y aOrd,
      ← borelLoopToRational_C_ordinary Y (fun _ _ => rfl) aOrd, borelLoopToRational_apply]
  have hd : ∀ q, q ≠ 2 → (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) q = 0 := by
    intro q hq
    have haa : aOrd = DirectSum.of (fun k : ℕ =>
        ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type))
        2 (aOrd 2) := by
      ext t
      by_cases ht : t = 2
      · subst ht
        simp [DirectSum.of_apply]
      · rw [ha t ht, DirectSum.of_eq_of_ne 2 t _ ht]
    have h2 := ordinaryToBorelCohomology_apply_of Y (fun _ _ => rfl) 2 (aOrd 2)
    rw [haa, h2]
    exact DirectSum.of_eq_of_ne 2 q _ hq
  have hCcent : ∀ p : BorelLoopCohomologyRing Y ℂ,
      Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) * p =
        p * Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) := by
    intro p
    have hde : ∀ e : BorelCohomologyRing Y ℂ,
        Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) * Polynomial.C e =
          Polynomial.C e *
            Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) := by
      intro e
      rw [← Polynomial.C_mul, ← Polynomial.C_mul,
        borelCohomologyRing_degree_two_central Y ℂ _ e hd]
    induction p using Polynomial.induction_on with
    | C e => exact hde e
    | add p q hp hq => rw [mul_add, add_mul, hp, hq]
    | monomial n e ih =>
      have hcomm : Commute (Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd))
          (Polynomial.X ^ (n + 1) : BorelLoopCohomologyRing Y ℂ) :=
        ((Polynomial.commute_X _).symm.pow_right (n + 1))
      calc Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) *
              (Polynomial.C e * Polynomial.X ^ (n + 1))
          = (Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) *
              Polynomial.C e) * Polynomial.X ^ (n + 1) := (mul_assoc _ _ _).symm
        _ = (Polynomial.C e *
              Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd)) *
              Polynomial.X ^ (n + 1) := by rw [hde e]
        _ = Polynomial.C e *
              (Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) *
                Polynomial.X ^ (n + 1)) := mul_assoc _ _ _
        _ = Polynomial.C e *
              (Polynomial.X ^ (n + 1) *
                Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd)) := by
            rw [hcomm.eq]
        _ = (Polynomial.C e * Polynomial.X ^ (n + 1)) *
              Polynomial.C (ordinaryToBorelCohomology Y (fun _ _ => rfl) aOrd) :=
            (mul_assoc _ _ _).symm
  rw [ho]
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ => rw [mul_add, add_mul, hw₁, hw₂]
  | tmul s p =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, hCcent p]


theorem seidelComponentForm_degree_two_centPull {Y : Type} [TopologicalSpace Y]
    (xOrd : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ) :
    letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
    letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
    ∀ w : LocalizedBorelLoopCohomology Y ℂ,
      (embedOrdinaryToLocalized Y (DirectSum.of (fun q : ℕ =>
          ((TopCat.of Y).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 xOrd) +
        c • localizedLambda Y) * w =
        w * (embedOrdinaryToLocalized Y (DirectSum.of (fun q : ℕ =>
          ((TopCat.of Y).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 xOrd) +
        c • localizedLambda Y) := by
  intro w
  letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
  letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
  show (embedOrdinaryToLocalized Y (DirectSum.of (fun q : ℕ =>
        ((TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 xOrd) +
      c • localizedLambda Y) * w =
    w * (embedOrdinaryToLocalized Y (DirectSum.of (fun q : ℕ =>
        ((TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 xOrd) +
      c • localizedLambda Y)
  have ho : embedOrdinaryToLocalized Y (DirectSum.of (fun q : ℕ =>
        ((TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 xOrd) * w =
      w * embedOrdinaryToLocalized Y (DirectSum.of (fun q : ℕ =>
        ((TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 xOrd) :=
    seidelComponentForm_degree_two_centOrd _ (fun q hq =>
      DirectSum.of_eq_of_ne (β := fun q : ℕ =>
        ((TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 q xOrd hq) w
  rw [add_mul, mul_add, smul_mul_assoc,
    show w * (c • localizedLambda Y) = c • (w * localizedLambda Y) from
      Algebra.mul_smul_comm c w (localizedLambda Y), ho,
    localizedLambda_comm_localizedBorel _ w]

theorem seidelComponentForm_degree_two_translatePull (k : ℤ) {Y : Type} [TopologicalSpace Y]
    (xOrd : OrdinaryCohomologyRing Y ℂ) (c : ℂ) :
    letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
    letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
    localizedBorelTranslate Y (fun _ _ => rfl) k
        (localizedBorelLoopFlip Y
          (embedOrdinaryToLocalized Y xOrd + c • localizedLambda Y)) =
      (embedOrdinaryToLocalized Y xOrd + c • localizedLambda Y) -
        (c * (k : ℂ)) • localizedZ Y := by
  letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
  letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
  show localizedBorelTranslate Y (fun _ _ => rfl) k
        (localizedBorelLoopFlip Y
          (embedOrdinaryToLocalized Y xOrd + c • localizedLambda Y)) = _
  rw [map_add, map_smul, seidelComponentForm_degree_two_flipOrd,
    seidelComponentForm_degree_two_flipLambda, map_add, map_smul,
    seidelComponentForm_degree_two_translateOrd k,
    localizedBorelTranslate_lambda _ (fun _ _ => rfl) k, smul_sub, smul_smul,
    add_sub_assoc]

/-- Moving an equivariant class of degree two from one side of the fixed-component integral to the
other costs the loop parameter times the degree of the constant section. -/
@[blueprint "HodgeAtoms.seidelComponentForm_degree_two"]
theorem seidelComponentForm_degree_two (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (x y : L[X, I]),
      let h : L[X, I] := (1 : A) ⊗ₜ[P] (Polynomial.C (DirectSum.of (fun i : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
          BorelLoopCohomologyRing F[X, I] ℂ)
      seidelComponentForm X I r hr hcodim g k (h * x) y j -
          seidelComponentForm X I r hr hcodim g k x (h * y) j =
        algebraMap P A (MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)) * MvPolynomial.X false) *
          seidelComponentForm X I r hr hcodim g k x y j := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  letI : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    complexPoint_continuousSMul _
  intro ξ x y h
  have hh : h = (1 : A) ⊗ₜ[P] (Polynomial.C (DirectSum.of (fun i : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
          BorelLoopCohomologyRing F[X, I] ℂ) := rfl
  haveI : Smooth (Zc[X.over, I]).hom :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  haveI : Smooth (Blc[X.over, I]).hom :=
    AlgebraicGeometry.smooth_blowUpπ_comp_of_smooth' X.over.hom I
  haveI : AlgebraicGeometry.IsProjective (Zc[X.over, I]).hom :=
    closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  haveI : AlgebraicGeometry.IsProjective (Blc[X.over, I]).hom :=
    (blowup_projectivity (X := X.over) I).2
  haveI : AlgebraicGeometry.IsIntegral (Blc[X.over, I]).left :=
    (seidelFixedVarietyProperties X.over I r hr hcodim).2.1
  haveI : ConnectedSpace (Zc[X.over, I]).left :=
    inferInstanceAs (ConnectedSpace I.subscheme)
  haveI : PathConnectedSpace (ComplexPoint X.over) :=
    smoothConnectedProjectiveComplexPointsPathConnected X.over
  haveI : PathConnectedSpace (ComplexPoint Zc[X.over, I]) :=
    smoothConnectedProjectiveComplexPointsPathConnected Zc[X.over, I]
  haveI : PathConnectedSpace (ComplexPoint Blc[X.over, I]) :=
    smoothConnectedProjectiveComplexPointsPathConnected Blc[X.over, I]
  have hX : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g
      (CategoryTheory.Limits.coprod.inl ≫ CategoryTheory.Limits.coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hZ : ∀ (t : ℂˣ) (z : ComplexPoint Zc[X.over, I]),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g CategoryTheory.Limits.coprod.inr
      (iF := g.centerComponent) (by simp)
  have hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Blc[X.over, I]),
      Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt :=
    masterFixedInclusion_equivariant g
      (CategoryTheory.Limits.coprod.inr ≫ CategoryTheory.Limits.coprod.inl)
      (iF := g.special) (by simp)
  obtain ⟨xX, cX, hxX⟩ := borelTrivialAction_degree_two (ComplexPoint X.over) (fun _ _ => rfl)
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hX 2).hom ξ)
  obtain ⟨xZ, cZ, hxZ⟩ := borelTrivialAction_degree_two (ComplexPoint Zc[X.over, I])
    (fun _ _ => rfl)
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ 2).hom ξ)
  obtain ⟨xT, cT, hxT⟩ := borelTrivialAction_degree_two (ComplexPoint Blc[X.over, I])
    (fun _ _ => rfl)
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt 2).hom ξ)
  obtain ⟨χ, hχpair, hcX, hcZ, hcT⟩ := masterCharacter_fixed_directions X.over I r hr hcodim g
    hX hZ hXt ξ xX cX xZ cZ xT cT hxX hxZ hxT
  have hχchar : ∀ v : MasterCurveCoordinate N₁[X.over],
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ v =
        χ (MasterCurveCoordinate.finAddEquiv _ v) := by
    intro v
    obtain ⟨β, hβ⟩ := QuotientAddGroup.mk'_surjective
      (equivariantDivisorPairingKernel (ComplexPoint (masterBlowup X.over I))
        (borelGeneratedCurveSubgroup (masterBlowup X.over I)))
      ((masterCurveCoordinates X.over I r hr hcodim g).symm v)
    have hcoord : masterCurveCoordinates X.over I r hr hcodim g
        (QuotientAddGroup.mk'
          (equivariantDivisorPairingKernel (ComplexPoint (masterBlowup X.over I))
            (borelGeneratedCurveSubgroup (masterBlowup X.over I))) β) = v := by
      rw [hβ]
      exact AddEquiv.apply_symm_apply _ _
    have h1 := masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ β
    have h2 := hχpair β
    rw [← hcoord]
    exact h1.trans h2.symm
  have hsecX : χ (MasterCurveCoordinate.finAddEquiv _
      (masterSectionClass MasterFixedComponent.X k)) = (k : ℂ) * cX := by
    rw [masterSectionClass_X, MasterCurveCoordinate.finAddEquiv_apply]
    show χ (0, ![-k, 0, k]) = (k : ℂ) * cX
    have hsmul : ((0, ![-k, 0, k]) : N₁[X.over] × (Fin 3 → ℤ)) =
        k • ((0, ![-1, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
      refine Prod.ext (by simp only [Prod.smul_mk, smul_zero]) ?_
      simp only [Prod.smul_snd]
      funext i
      fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    rw [hsmul, map_zsmul, hcX, zsmul_eq_mul]
  have hsecZ : χ (MasterCurveCoordinate.finAddEquiv _
      (masterSectionClass MasterFixedComponent.Z k)) = (k : ℂ) * cZ := by
    rw [masterSectionClass_Z, MasterCurveCoordinate.finAddEquiv_apply]
    show χ (0, ![0, -k, k]) = (k : ℂ) * cZ
    have hsmul : ((0, ![0, -k, k]) : N₁[X.over] × (Fin 3 → ℤ)) =
        k • ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
      refine Prod.ext (by simp only [Prod.smul_mk, smul_zero]) ?_
      simp only [Prod.smul_snd]
      funext i
      fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    rw [hsmul, map_zsmul, hcZ, zsmul_eq_mul]
  have hsecT : χ (MasterCurveCoordinate.finAddEquiv _
      (masterSectionClass MasterFixedComponent.Xt k)) = (k : ℂ) * cT := by
    rw [masterSectionClass_Xt, MasterCurveCoordinate.finAddEquiv_apply]
    show χ (0, ![0, 0, k]) = (k : ℂ) * cT
    have hsmul : ((0, ![0, 0, k]) : N₁[X.over] × (Fin 3 → ℤ)) =
        k • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
      refine Prod.ext (by simp only [Prod.smul_mk, smul_zero]) ?_
      simp only [Prod.smul_snd]
      funext i
      fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    rw [hsmul, map_zsmul, hcT, zsmul_eq_mul]
  have hdecX : localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX h =
      embedOrdinaryToLocalized (ComplexPoint X.over) (DirectSum.of _ 2 xX) +
        cX • localizedLambda (ComplexPoint X.over) := by
    rw [hh]
    exact localizedBorelPullback_degree_two (ComplexPoint X.over)
      (Point.continuousMap g.infinityComponent) hX ξ xX cX hxX
  have hdecZ : localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ h =
      embedOrdinaryToLocalized (ComplexPoint Zc[X.over, I]) (DirectSum.of _ 2 xZ) +
        cZ • localizedLambda (ComplexPoint Zc[X.over, I]) := by
    rw [hh]
    exact localizedBorelPullback_degree_two (ComplexPoint Zc[X.over, I])
      (Point.continuousMap g.centerComponent) hZ ξ xZ cZ hxZ
  have hdecT : localizedBorelPullback (R := ℂ) (Point.continuousMap g.special) hXt h =
      embedOrdinaryToLocalized (ComplexPoint Blc[X.over, I]) (DirectSum.of _ 2 xT) +
        cT • localizedLambda (ComplexPoint Blc[X.over, I]) := by
    rw [hh]
    exact localizedBorelPullback_degree_two (ComplexPoint Blc[X.over, I])
      (Point.continuousMap g.special) hXt ξ xT cT hxT
  have happ := masterBorelRestrictionHom_apply X.over I g
  have happX : ∀ v, (masterBorelRestrictionHom X.over I g v).1 =
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX v :=
    fun v => congrArg Prod.fst (happ v)
  have happZ : ∀ v, (masterBorelRestrictionHom X.over I g v).2.1 =
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ v :=
    fun v => congrArg (fun p => p.2.1) (happ v)
  have happT : ∀ v, (masterBorelRestrictionHom X.over I g v).2.2 =
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.special) hXt v :=
    fun v => congrArg (fun p => p.2.2) (happ v)
  have hτφX : localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
        (localizedBorelLoopFlip (ComplexPoint X.over)
          (localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX h)) =
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX h -
        (cX * (k : ℂ)) • localizedZ (ComplexPoint X.over) := by
    rw [hdecX]
    exact seidelComponentForm_degree_two_translatePull k _ _
  have hτφZ : localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
        (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I])
          (localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ h)) =
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ h -
        (cZ * (k : ℂ)) • localizedZ (ComplexPoint Zc[X.over, I]) := by
    rw [hdecZ]
    exact seidelComponentForm_degree_two_translatePull k _ _
  have hτφT : localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
        (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I])
          (localizedBorelPullback (R := ℂ) (Point.continuousMap g.special) hXt h)) =
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.special) hXt h -
        (cT * (k : ℂ)) • localizedZ (ComplexPoint Blc[X.over, I]) := by
    rw [hdecT]
    exact seidelComponentForm_degree_two_translatePull k _ _
  have hcentX : ∀ w : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ,
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX h * w =
        w * localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX h := by
    intro w
    rw [hdecX]
    exact seidelComponentForm_degree_two_centPull _ _ w
  have hcentZ : ∀ w : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ,
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ h * w =
        w * localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ h := by
    intro w
    rw [hdecZ]
    exact seidelComponentForm_degree_two_centPull _ _ w
  have hcentT : ∀ w : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ,
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.special) hXt h * w =
        w * localizedBorelPullback (R := ℂ) (Point.continuousMap g.special) hXt h := by
    intro w
    rw [hdecT]
    exact seidelComponentForm_degree_two_centPull _ _ w
  have hcharX : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
      (masterSectionClass MasterFixedComponent.X k) = cX * (k : ℂ) := by
    rw [hχchar, hsecX, mul_comm]
  have hcharZ : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
      (masterSectionClass MasterFixedComponent.Z k) = cZ * (k : ℂ) := by
    rw [hχchar, hsecZ, mul_comm]
  have hcharT : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
      (masterSectionClass MasterFixedComponent.Xt k) = cT * (k : ℂ) := by
    rw [hχchar, hsecT, mul_comm]
  rw [seidelComponentForm_eq]
  fin_cases j
  · simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
    rw [happX (h * x), happX y, happX x, happX (h * y)]
    rw [hcharX]
    exact seidelComponentForm_degree_two_key_pull k (fun _ _ => rfl)
      (localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX)
      (masterComponentIntegralX X)
      (if k = -1 then
        ((seidelNormalFactorXUnit X.over I r hr hcodim g 0 *
          seidelNormalFactorXUnit X.over I r hr hcodim g (-1))⁻¹).val.val else 1)
      h x y (cX * (k : ℂ)) hcentX (fun w => localizedZ_comm_localizedBorel _ w) hτφX
  · simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
    rw [happZ (h * x), happZ y, happZ x, happZ (h * y)]
    rw [hcharZ]
    exact seidelComponentForm_degree_two_key_pull k (fun _ _ => rfl)
      (localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ)
      (masterComponentIntegralZ X I)
      (if k = -1 then
        ((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0 *
          seidelNormalFactorZNegUnit X.over I r hr hcodim g (-1))⁻¹).val.val
       else
        ((seidelNormalFactorZPosUnit X.over I r hr hcodim g 0 *
          seidelNormalFactorZPosUnit X.over I r hr hcodim g (-1))⁻¹).val.val)
      h x y (cZ * (k : ℂ)) hcentZ (fun w => localizedZ_comm_localizedBorel _ w) hτφZ
  · simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
    rw [happT (h * x), happT y, happT x, happT (h * y)]
    rw [hcharT]
    exact seidelComponentForm_degree_two_key_pull k (fun _ _ => rfl)
      (localizedBorelPullback (R := ℂ) (Point.continuousMap g.special) hXt)
      (masterComponentIntegralXt X I)
      (if k = -1 then 1 else
        ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0 *
          seidelNormalFactorXtUnit X.over I r hr hcodim g (-1))⁻¹).val.val)
      h x y (cT * (k : ℂ)) hcentT (fun w => localizedZ_comm_localizedBorel _ w) hτφT

end HodgeAtoms
