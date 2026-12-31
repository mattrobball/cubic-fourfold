module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants

public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterComponentIntegralX_center_ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterLocalizedPairing_center_lambda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.trivialAction_integral_ext
import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin_lambda
import HodgeAtoms.Nodes.def.iritani.ordinary_vanish_above_dimension
import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.infinity_component
import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.translate_rational
public noncomputable section


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over
local notation "L[" X "," I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The localized pairing with the unit on a support Gysin class from the center times the projective line vanishes. -/
@[blueprint "HodgeAtoms.masterLocalizedPairing_masterBorelSupportGysin_snd_snd_one"]
theorem masterLocalizedPairing_masterBorelSupportGysin_snd_snd_one :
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
    ∀ c : BorelCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ,
      masterLocalizedPairing X I r hr hcodim g
          (borelLoopToRational F[X, I] (Polynomial.C ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2 c)))
          (borelLoopToRational F[X, I] (Polynomial.C 1)) =
        0 := by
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
  let push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2
  let res := masterBorelRestriction (R := ℂ) X.over I g
  let f := fun a => masterComponentIntegralZ X I
    (borelLoopToRational (ComplexPoint Zc[X.over, I]) (Polynomial.C a))
  let l := fun a => masterComponentIntegralX X
    (borelLoopToRational (ComplexPoint X.over) (Polynomial.C (res (push a)).1))
  let t := algebraMap P A (MvPolynomial.X true)
  have hlin (D : Type) [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
      (J : LocalizedBorelLoopCohomology D ℂ →ₗ[A] A) (a : BorelCohomologyRing D ℂ) :
      J (borelLoopToRational D (Polynomial.C (borelLambda D ℂ * a))) =
        t * J (borelLoopToRational D (Polynomial.C a)) := by
    have ht : localizedLambda D = algebraMap A (LocalizedBorelLoopCohomology D ℂ) t := by
      rw [localizedLambda_def]
      exact (IsScalarTower.algebraMap_apply P A (LocalizedBorelLoopCohomology D ℂ) (MvPolynomial.X true)).symm
    rw [Polynomial.C_mul, borelLoopToRational_mul, borelLoopToRational_C_lambda,
      ht, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hres : (res (borelLambda F[X, I] ℂ)).1 = borelLambda (ComplexPoint X.over) ℂ := by
    unfold res
    refine (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g
      (borelLambda F[X, I] ℂ))).trans ?_
    exact borelCohomologyRingPullback_lambda (Y := ComplexPoint X.over) (Y' := F[X, I]) (R := ℂ) _ _
  letI hproj : IsProjective (I.subschemeι ≫ X.over.hom) := by
    obtain ⟨pres⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := pres.isClosedImmersion
    exact ⟨⟨{ ambientDimension := pres.ambientDimension
              immersion := I.subschemeι ≫ pres.immersion
              immersion_toBase := by rw [Category.assoc, pres.immersion_toBase] }⟩⟩
  let Z : SmoothProjectiveComplexVariety :=
    { scheme := I.subscheme, structureMap := I.subschemeι ≫ X.over.hom
      isIntegral := inferInstance, smooth := inferInstance, projective := hproj }
  let m := TopologicalSpace.dim I.subscheme
  letI : SmoothOfRelativeDimension m Z.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  intro c
  apply isUnit_parameter_localization.mul_left_cancel
  rw [mul_zero, masterLocalizedPairing_center_lambda, sub_eq_zero]
  refine trivialAction_integral_ext (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) f l
    (by intros; unfold f; rw [map_add, map_add, map_add])
    (by intros; unfold l; rw [map_add, map_add, Prod.fst_add, map_add, map_add, map_add])
    t (hlin _ (masterComponentIntegralZ X I)) ?_ m
    (ordinaryCohomologyRing_vanish_above_dimension Z m)
    (masterComponentIntegralX_center_ordinary X I r hr hcodim g) c
  intro a
  unfold l push
  rw [(masterBorelSupportGysin_mul_lambda X.over I r hr hcodim g).2, map_mul,
    Prod.fst_mul]
  erw [hres]
  exact hlin _ (masterComponentIntegralX X) _

end HodgeAtoms
