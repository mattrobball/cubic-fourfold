module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants

public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin

public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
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

/-- Integration on the infinity fibre of the constant coefficient of a center
Gysin class agrees with ordinary integration of its original top class. -/
@[blueprint "HodgeAtoms.masterCenter_eval_zero_integral"]
theorem masterCenter_eval_zero_integral :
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
    let n := TopologicalSpace.dim X.scheme
    let m := TopologicalSpace.dim I.subscheme
    letI : SmoothOfRelativeDimension n X.over.hom :=
      SmoothOfRelativeDimension.of_isIntegral X.over.hom
    letI : SmoothOfRelativeDimension m (Zc[X.over, I]).hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
    letI : IsProjective (Zc[X.over, I]).hom := by
      obtain ⟨pres⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
      have := pres.isClosedImmersion
      exact ⟨⟨{ ambientDimension := pres.ambientDimension
                immersion := I.subschemeι ≫ pres.immersion
                immersion_toBase := by rw [Category.assoc, pres.immersion_toBase]; rfl }⟩⟩
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts m (ComplexPoint Zc[X.over, I])
    let oX := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ := complexChartTauOrientationData m (ComplexPoint Zc[X.over, I])
    ∀ a : (TopCat.of (ComplexPoint Zc[X.over, I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * m),
      let x := DirectSum.of (fun j : ℕ =>
        ((TopCat.of (ComplexPoint Zc[X.over, I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) (2 * m) a
      let c := ordinaryToBorelCohomology (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) x
      let V := (masterBorelRestriction (R := ℂ) X.over I g
        ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2 c)).1
      let e := borelTrivialActionPolynomialEquiv (ComplexPoint X.over) (fun _ _ => rfl)
      ordinaryComplexIntegral (ComplexPoint Zc[X.over, I]) (2 * m) oZ x =
        ordinaryComplexIntegral (ComplexPoint X.over) (2 * n) oX ((e.symm V).coeff 0) := by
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
  let n := TopologicalSpace.dim X.scheme
  let m := TopologicalSpace.dim I.subscheme
  letI : SmoothOfRelativeDimension n X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : SmoothOfRelativeDimension m (Zc[X.over, I]).hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  letI : IsProjective (Zc[X.over, I]).hom := by
    obtain ⟨pres⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := pres.isClosedImmersion
    exact ⟨⟨{ ambientDimension := pres.ambientDimension
              immersion := I.subschemeι ≫ pres.immersion
              immersion_toBase := by rw [Category.assoc, pres.immersion_toBase]; rfl }⟩⟩
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts m (ComplexPoint Zc[X.over, I])
  let oX := complexChartTauOrientationData n (ComplexPoint X.over)
  let oZ := complexChartTauOrientationData m (ComplexPoint Zc[X.over, I])
  intro _ _ _ _ a
  let x := DirectSum.of (fun j : ℕ =>
    ((TopCat.of (ComplexPoint Zc[X.over, I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) (2 * m) a
  let c := ordinaryToBorelCohomology (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) x
  let eX := borelTrivialActionPolynomialEquiv (ComplexPoint X.over) (fun _ _ => rfl)
  let eZ := borelTrivialActionPolynomialEquiv (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl)
  have sx := borelTrivialActionPolynomialEquiv_spec (ComplexPoint X.over) (fun _ _ => rfl)
  have sz := borelTrivialActionPolynomialEquiv_spec (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl)
  have hd : n = m + r := dim_X_eq_dim_center_add X I r hcodim
  haveI : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom) := by
    rw [show n - r = m by omega]
    exact SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  have h := masterBorelSupportGysin_snd_snd_eval_zero_infinity X I n r hr (by omega)
    hcodim g eX sx.1 sx.2 eZ sz.1 sz.2 c
  have hz : (eZ.symm c).coeff 0 = x := by
    rw [show c = eZ (Polynomial.C x) from (sz.1 _).symm, eZ.symm_apply_apply, Polynomial.coeff_C_zero]
  let cn := masterCenterNormalData X I r hr hcodim
  let j : TopCat.of (ComplexPoint Zc[X.over, I]) ⟶ TopCat.of (ComplexPoint X.over) :=
    TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
  have hid : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) ((eZ.symm c).coeff 0) = x := by
    rw [hz]
    exact ordinaryCohomologyPullback_id _ _
  refine Eq.trans ?_ (congrArg (ordinaryComplexIntegral (ComplexPoint X.over) (2 * n) oX) h.symm)
  erw [hid]
  unfold x
  erw [DirectSum.toModule_lof]
  have aux (p : ℕ) (hp : p = m) [SmoothOfRelativeDimension p (Zc[X.over, I]).hom]
      (d : ℕ) (hd' : d = 2 * n) :
      letI := complexChartRealCharts p (ComplexPoint Zc[X.over, I])
      let opZ := complexChartTauOrientationData p (ComplexPoint Zc[X.over, I])
      ordinaryComplexIntegral (ComplexPoint Zc[X.over, I]) (2 * m) oZ x =
        ordinaryComplexIntegral (ComplexPoint X.over) (2 * n) oX
          (DirectSum.of (fun i : ℕ => ((TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i : Type)) d
            (bettiOrientedGysinPushforward ℂ (2 * p) (2 * n)
              (ComplexPoint Zc[X.over, I]) (ComplexPoint X.over) opZ oX j
              (2 * m) d (by omega) a)) := by
    subst p d
    exact (ordinaryComplexIntegral_bettiOrientedGysinPushforward oZ oX j a).symm
  letI : SmoothOfRelativeDimension (n - r) (Zc[X.over, I]).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom))
  exact aux (n - r) (by omega) (2 * m + 2 * r) (by omega)

end HodgeAtoms
