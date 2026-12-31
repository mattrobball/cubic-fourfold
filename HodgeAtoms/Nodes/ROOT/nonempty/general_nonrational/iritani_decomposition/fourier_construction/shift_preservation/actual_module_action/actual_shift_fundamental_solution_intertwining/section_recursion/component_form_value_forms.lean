module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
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

/-- Restriction of a constant loop class is the rational image of its Borel pullback. -/
theorem seidelLocalizedPullback_C {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    [MulAction ℂˣ Y] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y] [ContinuousSMul ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (a : BorelCohomologyRing Y' ℂ) :
    localizedBorelPullback (R := ℂ) f hf
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing Y' ℂ)) =
      borelLoopToRational Y (Polynomial.C (borelCohomologyRingPullback f hf a)) := by
  have h : borelLoopPullback f hf (Polynomial.C a) =
      Polynomial.C (borelCohomologyRingPullback f hf a) := by
    rw [borelLoopPullback_apply, Polynomial.map_C]
    rfl
  rw [borelLoopToRational_apply_one, ← h]
  exact congrFun (localizedBorelPullback_eq_lTensor f hf) _

/-- The infinity component form of two constant classes, in terms of their Borel restrictions. -/
theorem seidelComponentForm_const_X (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ (hw : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
        Point.continuousMap (Y := (W[X, I]).over) g.infinityComponent (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) g.infinityComponent x)
      (a b : BorelCohomologyRing F[X, I] ℂ),
      seidelComponentForm X I r hr hcodim g k
          ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
          ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) 0 =
        masterComponentIntegralX X
          (borelLoopToRational (ComplexPoint X.over) (Polynomial.C (borelCohomologyRingPullback
              (Point.continuousMap (Y := (W[X, I]).over) g.infinityComponent) hw a)) *
            (if k = -1 then ((seidelNormalFactorXUnit X.over I r hr hcodim g 0 *
            seidelNormalFactorXUnit X.over I r hr hcodim g (-1))⁻¹).val.val else 1) *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint X.over)
                (borelLoopToRational (ComplexPoint X.over) (Polynomial.C (borelCohomologyRingPullback
                  (Point.continuousMap (Y := (W[X, I]).over) g.infinityComponent) hw b))))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro hw a b
  have hr' : ∀ a : BorelCohomologyRing F[X, I] ℂ,
      (fun p => p.1) (masterBorelRestrictionHom X.over I g
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))) =
      borelLoopToRational (ComplexPoint X.over) (Polynomial.C (borelCohomologyRingPullback
        (Point.continuousMap (Y := (W[X, I]).over) g.infinityComponent) hw a)) := fun a =>
    (congrArg (fun p => p.1) (masterBorelRestrictionHom_apply X.over I g _)).trans
      (seidelLocalizedPullback_C
        (Point.continuousMap (Y := (W[X, I]).over) g.infinityComponent) hw a)
  refine (congrFun (congrFun (congrFun (seidelComponentForm_eq X I r hr hcodim g k) _) _) 0).trans ?_
  exact congrArg (masterComponentIntegralX X)
    (congrArg₂ (· * ·) (congrArg (· * _) (hr' a))
      (congrArg (fun z => localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
        (localizedBorelLoopFlip (ComplexPoint X.over) z)) (hr' b)))

/-- The centre component form of two constant classes, in terms of their Borel restrictions. -/
theorem seidelComponentForm_const_Z (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    ∀ (hw : ∀ (t : ℂˣ) (x : ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))),
        Point.continuousMap (Y := (W[X, I]).over) g.centerComponent (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) g.centerComponent x)
      (a b : BorelCohomologyRing F[X, I] ℂ),
      seidelComponentForm X I r hr hcodim g k
          ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
          ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) 1 =
        masterComponentIntegralZ X I
          (borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (Polynomial.C (borelCohomologyRingPullback
              (Point.continuousMap (Y := (W[X, I]).over) g.centerComponent) hw a)) *
            (if k = -1 then ((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0 *
            seidelNormalFactorZNegUnit X.over I r hr hcodim g (-1))⁻¹).val.val
          else ((seidelNormalFactorZPosUnit X.over I r hr hcodim g 0 *
            seidelNormalFactorZPosUnit X.over I r hr hcodim g (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
                (borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (Polynomial.C (borelCohomologyRingPullback
                  (Point.continuousMap (Y := (W[X, I]).over) g.centerComponent) hw b))))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  intro hw a b
  have hr' : ∀ a : BorelCohomologyRing F[X, I] ℂ,
      (fun p => p.2.1) (masterBorelRestrictionHom X.over I g
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))) =
      borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (Polynomial.C (borelCohomologyRingPullback
        (Point.continuousMap (Y := (W[X, I]).over) g.centerComponent) hw a)) := fun a =>
    (congrArg (fun p => p.2.1) (masterBorelRestrictionHom_apply X.over I g _)).trans
      (seidelLocalizedPullback_C
        (Point.continuousMap (Y := (W[X, I]).over) g.centerComponent) hw a)
  refine (congrFun (congrFun (congrFun (seidelComponentForm_eq X I r hr hcodim g k) _) _) 1).trans ?_
  exact congrArg (masterComponentIntegralZ X I)
    (congrArg₂ (· * ·) (congrArg (· * _) (hr' a))
      (congrArg (fun z => localizedBorelTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun _ _ => rfl) k
        (localizedBorelLoopFlip (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) z)) (hr' b)))

/-- The special component form of two constant classes, in terms of their Borel restrictions. -/
theorem seidelComponentForm_const_Xt (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    ∀ (hw : ∀ (t : ℂˣ) (x : ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))),
        Point.continuousMap (Y := (W[X, I]).over) g.special (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) g.special x)
      (a b : BorelCohomologyRing F[X, I] ℂ),
      seidelComponentForm X I r hr hcodim g k
          ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
          ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) 2 =
        masterComponentIntegralXt X I
          (borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (Polynomial.C (borelCohomologyRingPullback
              (Point.continuousMap (Y := (W[X, I]).over) g.special) hw a)) *
            (if k = -1 then 1 else ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0 *
            seidelNormalFactorXtUnit X.over I r hr hcodim g (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
                (borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (Polynomial.C (borelCohomologyRingPullback
                  (Point.continuousMap (Y := (W[X, I]).over) g.special) hw b))))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  intro hw a b
  have hr' : ∀ a : BorelCohomologyRing F[X, I] ℂ,
      (fun p => p.2.2) (masterBorelRestrictionHom X.over I g
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))) =
      borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (Polynomial.C (borelCohomologyRingPullback
        (Point.continuousMap (Y := (W[X, I]).over) g.special) hw a)) := fun a =>
    (congrArg (fun p => p.2.2) (masterBorelRestrictionHom_apply X.over I g _)).trans
      (seidelLocalizedPullback_C
        (Point.continuousMap (Y := (W[X, I]).over) g.special) hw a)
  refine (congrFun (congrFun (congrFun (seidelComponentForm_eq X I r hr hcodim g k) _) _) 2).trans ?_
  exact congrArg (masterComponentIntegralXt X I)
    (congrArg₂ (· * ·) (congrArg (· * _) (hr' a))
      (congrArg (fun z => localizedBorelTranslate (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun _ _ => rfl) k
        (localizedBorelLoopFlip (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) z)) (hr' b)))

end HodgeAtoms
