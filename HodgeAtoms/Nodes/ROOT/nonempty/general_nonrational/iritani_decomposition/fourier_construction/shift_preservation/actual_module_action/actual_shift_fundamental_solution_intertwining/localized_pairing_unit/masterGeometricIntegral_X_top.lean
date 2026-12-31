module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants

public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_polynomial
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.finiteBorelComplexGysin_pair_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
import HodgeAtoms.Nodes.def.iritani.closed_immersion_complex_points_smooth_embedding

public noncomputable section
open CategoryTheory.Limits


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

/-- The infinity Gysin of an ordinary top class integrates on the master
fibre to the integral of the original class. -/
@[blueprint "HodgeAtoms.masterGeometricIntegral_X_top"]
theorem masterGeometricIntegral_X_top :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let m := TopologicalSpace.dim X.scheme
    letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint X.over) :=
      complexChartRealCharts m (ComplexPoint X.over)
    ∀ a,
      let x := DirectSum.of (fun q : ℕ =>
        ((TopCat.of (ComplexPoint X.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) q : Type)) (2 * m) a
      ordinaryPoincarePairing W[X, I]
        (borelGlobalRes F[X, I] ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1
          (ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl) x)))
        (borelGlobalRes F[X, I] 1) =
      ordinaryComplexIntegral (ComplexPoint X.over) (2 * m)
        (complexChartTauOrientationData m (ComplexPoint X.over)) x := by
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
  dsimp only
  intro a
  let H := masterBorelSupportCharts X.over I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  letI : SmoothOfRelativeDimension (d + r + 1) W[X,I].over.hom :=
    smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have heq : TopologicalSpace.dim X.over.left = d + r :=
    SmoothOfRelativeDimension.dim_eq X.over.hom (d + r)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : SmoothOfRelativeDimension (d + r - r) (I.subschemeι ≫ X.over.hom) := by
    have h := dim_X_eq_dim_center_add X I r hcodim
    rw [show d + r - r = TopologicalSpace.dim I.subscheme by omega]
    exact SmoothOfRelativeDimension.of_isIntegral _
  letI : IsClosedImmersion g.infinityComponent.left :=
    supportGysin_infinityComponent_closed X I (d + r) r hr (by omega) hcodim g
  have he := closedImmersion_complexPoint_isSmoothEmbedding g.infinityComponent (d + r + 1) (d + r)
  rw [masterBorelSupportGysin_snd_fst_apply X.over I r hr hcodim g]
  exact finiteBorelComplexGysin_pair_unit X.over W[X,I] (d + r) hCharts.1 hCharts.2.2.2
    (Point.continuousMap g.infinityComponent)
    (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)) he (fun _ _ => rfl) _ heq a

end HodgeAtoms
