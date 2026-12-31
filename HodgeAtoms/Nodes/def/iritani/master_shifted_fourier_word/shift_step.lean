module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.translate
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier.cocycle
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The Chern multiplier at index zero is one, as an element of the ring. -/
theorem chernMultiplier_zero_val {B : Type*} [Ring B] (u : ℤ → (Subring.center B)ˣ) :
    (iritaniChernMultiplier u 0).1.1 = 1 := by
  rw [show iritaniChernMultiplier u 0 = 1 from rfl]
  simp

/-- The zero shift in the first ordinary coordinate direction is the zero element. -/
theorem ordinaryCoordinate_x_zero {A : Type*} [AddCommGroup A] :
    (⟨(0, ![(0 : ℤ), 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup A) = 0 := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext i
  fin_cases i <;> rfl

/-- The zero shift in the second ordinary coordinate direction is the zero element. -/
theorem ordinaryCoordinate_y_zero {A : Type*} [AddCommGroup A] :
    (⟨(0, ![0, (0 : ℤ), 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup A) = 0 := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext i
  fin_cases i <;> rfl

/-- The first ordinary coordinate shift is additive in the shift parameter. -/
theorem ordinaryCoordinate_x_add {A : Type*} [AddCommGroup A] (k : ℤ) :
    (⟨(0, ![k + 1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup A) =
      ⟨(0, ![k, 0, 0]), rfl⟩ + ⟨(0, ![(1 : ℤ), 0, 0]), rfl⟩ := by
  apply Subtype.ext
  simp only [AddSubgroup.coe_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  refine ⟨by simp, ?_⟩
  funext i
  fin_cases i <;> simp

/-- The second ordinary coordinate shift is additive in the shift parameter. -/
theorem ordinaryCoordinate_y_add {A : Type*} [AddCommGroup A] (k : ℤ) :
    (⟨(0, ![0, k + 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup A) =
      ⟨(0, ![0, k, 0]), rfl⟩ + ⟨(0, ![0, (1 : ℤ), 0]), rfl⟩ := by
  apply Subtype.ext
  simp only [AddSubgroup.coe_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  refine ⟨by simp, ?_⟩
  funext i
  fin_cases i <;> simp

/-- Translation moves the X normal factor index by the shift. -/
theorem normalFactorX_translate_index (k c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k).toRingHom
      (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit).1.1) =
    (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g (c + k)).1.choose_spec.unit).1.1) := by
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have e1 := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit_spec
  have e2 := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g (c + k)).1.choose_spec.unit_spec
  rw [e1, e2]
  exact (masterNormalFactors_translate X.over I g k c).1

/-- Translation moves the Z negative normal factor index by the shift. -/
theorem normalFactorZNeg_translate_index (k c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k).toRingHom
      (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit).1.1) =
    (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g (c + k)).2.1.choose_spec.unit).1.1) := by
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have e1 := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit_spec
  have e2 := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g (c + k)).2.1.choose_spec.unit_spec
  rw [e1, e2]
  exact (masterNormalFactors_translate X.over I g k c).2.2.1 _ _

/-- Translation moves the Z positive normal factor index by minus the shift. -/
theorem normalFactorZPos_translate_index (k c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k).toRingHom
      (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit).1.1) =
    (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g (c + -k)).2.2.1.choose_spec.unit).1.1) := by
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have e1 := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit_spec
  have e2 := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g (c + -k)).2.2.1.choose_spec.unit_spec
  rw [e1, e2, show c + -k = c - k by ring]
  exact (masterNormalFactors_translate X.over I g k c).2.1

/-- Translation moves the blowup normal factor index by minus the shift. -/
theorem normalFactorXt_translate_index (k c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) k).toRingHom
      (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit).1.1) =
    (((masterNormalFactors_central_and_isUnit X.over I r hr codimension g (c + -k)).2.2.2.choose_spec.unit).1.1) := by
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have e1 := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit_spec
  have e2 := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g (c + -k)).2.2.2.choose_spec.unit_spec
  rw [e1, e2, show c + -k = c - k by ring]
  exact (masterNormalFactors_translate X.over I g k c).2.2.2

/-- Translation by an algebra equivalence preserves centrality of elements. -/
theorem center_commute_of_algEquiv {B : Type*} [Ring B] [Algebra ℂ B] (t : B ≃ₐ[ℂ] B) (z : B)
    (hz : z ∈ Subring.center B) (w : B) : Commute (t z) w := by
  show t z * w = w * t z
  calc t z * w = t (z * t.symm w) := by rw [map_mul, AlgEquiv.apply_symm_apply]
    _ = t (t.symm w * z) := congrArg t ((Subring.mem_center_iff.mp hz (t.symm w)).symm)
    _ = w * t z := by rw [map_mul, AlgEquiv.apply_symm_apply]

/-- Rearranging a product when the second factor commutes with the third. -/
theorem mul_rearrange_of_commute {B : Type*} [Ring B] (a b c d e : B) (hbc : Commute b c) :
    a * b * (c * d) * e = a * c * (b * d * e) := by
  calc a * b * (c * d) * e = a * (b * (c * d)) * e := by rw [mul_assoc a b (c * d)]
    _ = a * (c * (b * d)) * e := by rw [← mul_assoc b c d, hbc.eq, mul_assoc c b d]
    _ = a * c * (b * d * e) := by rw [← mul_assoc a c (b * d), mul_assoc (a * c) (b * d) e]

/-- The X Chern multiplier cocycle at a successor shift. -/
theorem chernMultiplier_shift_succ_X (k : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ y : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ,
  (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit)
      (k + 1)).1.1 *
    localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) (k + 1) y =
  (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit)
      k).1.1 *
    localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
      ((iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit)
          1).1.1 *
        localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) 1 y) := by
  intro y
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have hcc := iritaniChernMultiplier_cocycle
    (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit)
    (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k).toRingHom k (fun c => normalFactorX_translate_index X I r hr codimension g k c) 1
  have hcoe : ∀ z : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ,
      (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k).toRingHom z =
        localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k z := fun z => rfl
  rw [hcoe] at hcc
  have hadd := (trivialActionLocalizedHom_spec (ComplexPoint X.over) (fun _ _ => rfl)).2.2.2.2.1 k 1 y
  rw [map_mul, hadd, ← mul_assoc, hcc]

/-- The Z Chern multiplier cocycle at a successor shift. -/
theorem chernMultiplier_shift_succ_Z (k : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    ∀ y : LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ,
  ((iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit)
      (k + 1)).1.1 *
    (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit)
      (-(k + 1))).1.1) *
    localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) (k + 1) y =
  ((iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit)
      k).1.1 *
    (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit)
      (-k)).1.1) *
    localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k
      (((iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit)
          1).1.1 *
        (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit)
          (-1)).1.1) *
        localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) 1 y) := by
  intro y
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have hcoe : ∀ z : LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ,
      (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k).toRingHom z =
        localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k z := fun z => rfl
  have hZN := iritaniChernMultiplier_cocycle
    (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit)
    (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k).toRingHom k (fun c => normalFactorZNeg_translate_index X I r hr codimension g k c) 1
  rw [hcoe] at hZN
  have hZP := iritaniChernMultiplier_cocycle
    (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit)
    (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k).toRingHom (-k) (fun c => normalFactorZPos_translate_index X I r hr codimension g k c) (-1)
  rw [hcoe, show (-k + -1 : ℤ) = -(k + 1) by ring] at hZP
  have hadd := (trivialActionLocalizedHom_spec (ComplexPoint Z[X.over,I]) (fun _ _ => rfl)).2.2.2.2.1 k 1 y
  rw [map_mul, map_mul, hadd, ← hZN, ← hZP]
  refine mul_rearrange_of_commute _ _ _ _ _ (center_commute_of_algEquiv _ _ ?_ _)
  exact Subtype.coe_prop _

/-- The blowup Chern multiplier cocycle at a successor shift. -/
theorem chernMultiplier_shift_succ_Xt (k : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    ∀ y : LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ,
  (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit)
      (-(k + 1))).1.1 *
    localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) (k + 1) y =
  (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit)
      (-k)).1.1 *
    localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) k
      ((iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit)
          (-1)).1.1 *
        localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) 1 y) := by
  intro y
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have hcc := iritaniChernMultiplier_cocycle
    (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit)
    (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) k).toRingHom (-k) (fun c => normalFactorXt_translate_index X I r hr codimension g k c) (-1)
  have hcoe : ∀ z : LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ,
      (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) k).toRingHom z =
        localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) k z := fun z => rfl
  rw [hcoe, show (-k + -1 : ℤ) = -(k + 1) by ring] at hcc
  have hadd := (trivialActionLocalizedHom_spec (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)).2.2.2.2.1 k 1 y
  rw [map_mul, hadd, ← mul_assoc, hcc]

/-- If the word of `R` at shift one equals the word of `R'` at shift zero, then for every
ordinary offset `o` and every integer `k`, the word of `R` at shift `k + 1` equals the word
of `R'` at shift `k`. -/
@[blueprint "master_shifted_fourier_word_shift_step"]
theorem masterShiftedFourierWord_shift_step (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {M : Type} (R R' : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
    (h : masterShiftedFourierWord X I r hr codimension g ω 0 1 R =
      masterShiftedFourierWord X I r hr codimension g ω 0 0 R')
    (o : masterOrdinaryCoordinateSubgroup N₁[X.over]) (k : ℤ) :
    masterShiftedFourierWord X I r hr codimension g ω o (k + 1) R =
      masterShiftedFourierWord X I r hr codimension g ω o k R' := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  funext l m
  have hword : ∀ (t : ℤ) (f : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
      (l' : masterOrdinaryCoordinateSubgroup N₁[X.over]) (m' : M),
      masterShiftedFourierWord X I r hr codimension g ω o t f l' m' =
        ((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 t)) (f m')).val).coeff (l' - o) :=
    fun t f l' m' => masterShiftedFourierWord_apply X I r hr codimension g ω o t f l' m'
  have hspec : ∀ (t : ℤ) (f : localizedRationalGiventalSpace X.over I r hr codimension g ω)
      (d : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      (masterBorelRestrictionHom X.over I g
        (((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 t)) f).val).coeff d)).1 =
        (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit)
          t).1.1 *
          localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t
            ((masterBorelRestrictionHom X.over I g
              ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω f).coeff
                (d - ⟨(0, ![t, 0, 0]), rfl⟩))).1) ∧
      (masterBorelRestrictionHom X.over I g
        (((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 t)) f).val).coeff d)).2.1 =
        ((iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit)
          t).1.1 *
          (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
            (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit)
            (-t)).1.1) *
          localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t
            ((masterBorelRestrictionHom X.over I g
              ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω f).coeff
                (d - ⟨(0, ![0, t, 0]), rfl⟩))).2.1) ∧
      (masterBorelRestrictionHom X.over I g
        (((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 t)) f).val).coeff d)).2.2 =
        (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit)
          (-t)).1.1 *
          localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t
            ((masterBorelRestrictionHom X.over I g
              ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω f).coeff
                d)).2.2) := by
    intro t f d
    have hs := ((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g ω t f _).mp
      (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ω t f)).2 d
    dsimp only [] at hs
    exact hs
  have hword' : ∀ (oo : masterOrdinaryCoordinateSubgroup N₁[X.over]) (t : ℤ)
      (f : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
      (l' : masterOrdinaryCoordinateSubgroup N₁[X.over]) (m' : M),
      masterShiftedFourierWord X I r hr codimension g ω oo t f l' m' =
        ((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 t)) (f m')).val).coeff (l' - oo) :=
    fun oo t f l' m' => masterShiftedFourierWord_apply X I r hr codimension g ω oo t f l' m'
  have hmX0 : (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit) 0).1.1 = 1 :=
    chernMultiplier_zero_val _
  have hmZN0 : (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit) 0).1.1 = 1 :=
    chernMultiplier_zero_val _
  have hmZP0 : (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit) 0).1.1 = 1 :=
    chernMultiplier_zero_val _
  have hmXt0 : (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit) 0).1.1 = 1 :=
    chernMultiplier_zero_val _
  have ht0X : ∀ y : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ,
      localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) 0 y = y :=
    (trivialActionLocalizedHom_spec (ComplexPoint X.over) (fun _ _ => rfl)).2.2.2.1
  have ht0Z : ∀ y : LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ,
      localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) 0 y = y :=
    (trivialActionLocalizedHom_spec (ComplexPoint Z[X.over,I]) (fun _ _ => rfl)).2.2.2.1
  have ht0Xt : ∀ y : LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ,
      localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) 0 y = y :=
    (trivialActionLocalizedHom_spec (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)).2.2.2.1
  have hx0 : (⟨(0, ![(0 : ℤ), 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 :=
    ordinaryCoordinate_x_zero
  have hy0 : (⟨(0, ![0, (0 : ℤ), 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 :=
    ordinaryCoordinate_y_zero
  have hxadd : (⟨(0, ![k + 1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      ⟨(0, ![k, 0, 0]), rfl⟩ + ⟨(0, ![(1 : ℤ), 0, 0]), rfl⟩ :=
    ordinaryCoordinate_x_add k
  have hyadd : (⟨(0, ![0, k + 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      ⟨(0, ![0, k, 0]), rfl⟩ + ⟨(0, ![0, (1 : ℤ), 0]), rfl⟩ :=
    ordinaryCoordinate_y_add k
  have hsubx : (l - o) - ⟨(0, ![k + 1, 0, 0]), rfl⟩ =
      ((l - o) - ⟨(0, ![k, 0, 0]), rfl⟩) - ⟨(0, ![(1 : ℤ), 0, 0]), rfl⟩ := by
    rw [hxadd]
    exact (sub_sub _ _ _).symm
  have hsuby : (l - o) - ⟨(0, ![0, k + 1, 0]), rfl⟩ =
      ((l - o) - ⟨(0, ![0, k, 0]), rfl⟩) - ⟨(0, ![0, (1 : ℤ), 0]), rfl⟩ := by
    rw [hyadd]
    exact (sub_sub _ _ _).symm
  have hX' : (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)))
        (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit) 1).1.1 *
      localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) 1
        ((masterBorelRestrictionHom X.over I g
          ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R m)).coeff
            ((l - o) - ⟨(0, ![k + 1, 0, 0]), rfl⟩))).1) =
    (masterBorelRestrictionHom X.over I g
      ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' m)).coeff
        ((l - o) - ⟨(0, ![k, 0, 0]), rfl⟩))).1 := by
    have hh : (masterBorelRestrictionHom X.over I g
        (masterShiftedFourierWord X I r hr codimension g ω 0 1 R ((l - o) - ⟨(0, ![k, 0, 0]), rfl⟩) m)).1 =
        (masterBorelRestrictionHom X.over I g
        (masterShiftedFourierWord X I r hr codimension g ω 0 0 R' ((l - o) - ⟨(0, ![k, 0, 0]), rfl⟩) m)).1 :=
      congrArg (fun y => (masterBorelRestrictionHom X.over I g y).1)
        (congrFun (congrFun h ((l - o) - ⟨(0, ![k, 0, 0]), rfl⟩)) m)
    rw [hword' 0 1 R _ m, hword' 0 0 R' _ m] at hh
    simp only [sub_zero] at hh
    rw [(hspec 1 (R m) ((l - o) - ⟨(0, ![k, 0, 0]), rfl⟩)).1,
      (hspec 0 (R' m) ((l - o) - ⟨(0, ![k, 0, 0]), rfl⟩)).1] at hh
    simp only [hmX0, ht0X, hx0, sub_zero, one_mul] at hh
    rw [← hsubx] at hh
    exact hh
  have hZ' : ((iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
        (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit) 1).1.1 *
      (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
        (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit) (-1)).1.1) *
      localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) 1
        ((masterBorelRestrictionHom X.over I g
          ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R m)).coeff
            ((l - o) - ⟨(0, ![0, k + 1, 0]), rfl⟩))).2.1) =
    (masterBorelRestrictionHom X.over I g
      ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' m)).coeff
        ((l - o) - ⟨(0, ![0, k, 0]), rfl⟩))).2.1 := by
    have hh : (masterBorelRestrictionHom X.over I g
        (masterShiftedFourierWord X I r hr codimension g ω 0 1 R ((l - o) - ⟨(0, ![0, k, 0]), rfl⟩) m)).2.1 =
        (masterBorelRestrictionHom X.over I g
        (masterShiftedFourierWord X I r hr codimension g ω 0 0 R' ((l - o) - ⟨(0, ![0, k, 0]), rfl⟩) m)).2.1 :=
      congrArg (fun y => (masterBorelRestrictionHom X.over I g y).2.1)
        (congrFun (congrFun h ((l - o) - ⟨(0, ![0, k, 0]), rfl⟩)) m)
    rw [hword' 0 1 R _ m, hword' 0 0 R' _ m] at hh
    simp only [sub_zero] at hh
    rw [(hspec 1 (R m) ((l - o) - ⟨(0, ![0, k, 0]), rfl⟩)).2.1,
      (hspec 0 (R' m) ((l - o) - ⟨(0, ![0, k, 0]), rfl⟩)).2.1] at hh
    simp only [hmZN0, hmZP0, neg_zero, mul_one, one_mul, ht0Z, hy0, sub_zero] at hh
    rw [← hsuby] at hh
    exact hh
  have hXt' : (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)))
        (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit) (-1)).1.1 *
      localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) 1
        ((masterBorelRestrictionHom X.over I g
          ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R m)).coeff
            (l - o))).2.2) =
    (masterBorelRestrictionHom X.over I g
      ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' m)).coeff
        (l - o))).2.2 := by
    have hh : (masterBorelRestrictionHom X.over I g
        (masterShiftedFourierWord X I r hr codimension g ω 0 1 R (l - o) m)).2.2 =
        (masterBorelRestrictionHom X.over I g
        (masterShiftedFourierWord X I r hr codimension g ω 0 0 R' (l - o) m)).2.2 :=
      congrArg (fun y => (masterBorelRestrictionHom X.over I g y).2.2)
        (congrFun (congrFun h (l - o)) m)
    rw [hword' 0 1 R _ m, hword' 0 0 R' _ m] at hh
    simp only [sub_zero] at hh
    rw [(hspec 1 (R m) (l - o)).2.2, (hspec 0 (R' m) (l - o)).2.2] at hh
    simp only [hmXt0, neg_zero, ht0Xt, one_mul] at hh
    exact hh
  rw [hword' o (k + 1) R l m, hword' o k R' l m]
  have happly : ∀ v : LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ,
      masterBorelRestrictionEquiv X.over I r hr codimension g v =
        masterBorelRestrictionHom X.over I g v :=
    fun v => masterBorelRestrictionEquiv_apply X.over I r hr codimension g v
  have hinj : Function.Injective (masterBorelRestrictionHom X.over I g) := by
    intro a b hab
    apply (masterBorelRestrictionEquiv X.over I r hr codimension g).injective
    rw [happly, happly]
    exact hab
  apply hinj
  refine Prod.ext_iff.mpr ⟨?_, Prod.ext_iff.mpr ⟨?_, ?_⟩⟩
  · rw [(hspec (k + 1) (R m) (l - o)).1, (hspec k (R' m) (l - o)).1]
    exact (chernMultiplier_shift_succ_X X I r hr codimension g k _).trans (by rw [hX'])
  · rw [(hspec (k + 1) (R m) (l - o)).2.1, (hspec k (R' m) (l - o)).2.1]
    exact (chernMultiplier_shift_succ_Z X I r hr codimension g k _).trans (by rw [hZ'])
  · rw [(hspec (k + 1) (R m) (l - o)).2.2, (hspec k (R' m) (l - o)).2.2]
    exact (chernMultiplier_shift_succ_Xt X I r hr codimension g k _).trans (by rw [hXt'])

end HodgeAtoms
