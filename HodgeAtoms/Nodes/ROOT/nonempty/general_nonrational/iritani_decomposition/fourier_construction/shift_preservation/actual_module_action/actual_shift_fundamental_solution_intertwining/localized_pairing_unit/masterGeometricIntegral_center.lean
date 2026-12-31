module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants

public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.trivialAction_integral_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.geometricBorelPairing_pure_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterGeometricIntegral_support_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin_lambda
import HodgeAtoms.Nodes.def.iritani.master_blowup_stable_map_target.dimensions
import HodgeAtoms.Nodes.def.iritani.ordinary_vanish_above_dimension
import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective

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

/-- The geometric pairing with the unit on a support Gysin class from the center times the projective line vanishes. -/
@[blueprint "HodgeAtoms.masterGeometricIntegral_center"]
theorem masterGeometricIntegral_center :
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
      algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization W[X, I]
            (masterTarget_action_coordinates g)).2.choose ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2 c) 1)) =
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
  let Z : SmoothProjectiveComplexVariety :=
    { scheme := I.subscheme
      structureMap := I.subschemeι ≫ X.over.hom
      projective := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι }
  let D := ComplexPoint Zc[X.over, I]
  let m := TopologicalSpace.dim I.subscheme
  let push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2
  let B := (geometricBorelFundamentalSolutionRealization W[X, I]
    (masterTarget_action_coordinates g)).2.choose
  let f := fun a => algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true) (B (push a) 1))
  obtain ⟨hadd, hlam⟩ := masterGeometricIntegral_support_linear X I g D push
    (masterBorelSupportGysin_mul_lambda X.over I r hr hcodim g).2
  let : SmoothOfRelativeDimension m Z.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  refine trivialAction_integral_ext D (fun _ _ => rfl) f (fun _ => 0) hadd
    (fun _ _ => (zero_add _).symm) _ hlam (fun _ => (mul_zero _).symm) m
    (ordinaryCohomologyRing_vanish_above_dimension Z m) ?_
  intro k hk a
  have hd : TopologicalSpace.dim W[X, I].over.left = m + r + 1 :=
    (masterBlowup_dimensions X I r hr hcodim).1.trans
      (congrArg (· + 1) (dim_X_eq_dim_center_add X I r hcodim))
  have hlt : k + 2 * r < 2 * TopologicalSpace.dim W[X, I].over.left := by omega
  have hP := (geometricBorelFundamentalSolutionRealization W[X, I]
    (masterTarget_action_coordinates g)).2.choose_spec.choose_spec.1
  have hvan (c : BorelCohomologyRing D ℂ)
      (hc : ∀ j, j ≠ k + 2 * r → push c j = 0) : f c = 0 := by
    have h := geometricBorelPairing_pure_unit W[X, I] (push c) (B (push c) 1)
      (hP _ _) (k + 2 * r) hlt.le hc
    unfold f
    rw [h, ite_eq_right hlt.ne, map_zero, map_zero]
  apply hvan
  intro j hj
  have hdeg (b : borelCohomology (ModuleCat.of ℂ ℂ) D k) :
      push (DirectSum.of (fun q : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) D q : Type)) k b) j = 0 := by
    obtain ⟨ξ, he⟩ := masterBorelSupportGysin_snd_snd_lof (R := ℂ) X.over I r hr hcodim g k b
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at he
    exact (congrArg (fun v : BorelCohomologyRing F[X, I] ℂ => v j) he).trans
      (DirectSum.of_eq_of_ne _ _ _ hj)
  exact (congrArg (fun x : BorelCohomologyRing D ℂ => push x j)
    (ordinaryToBorelCohomology_apply_of D (fun _ _ => rfl) k a)).trans (hdeg _)

end HodgeAtoms
