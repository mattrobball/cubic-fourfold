module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.type_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.integral_wedge_exact
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.of_real
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison.api
import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff

public section

open CategoryTheory AlgebraicGeometry TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- A closed real four-form whose complex class is of type `(2,2)` differs from a complex form of type
`(2,2)` by an exact form. -/
theorem exists_isOfType_add_mextDeriv (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4)
    (hb : F.complexClass b ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 2 2) :
    ∃ (u : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4)
      (η : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 3),
      u.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) 2 2 ∧
      (SmoothForm.mapCoeff Complex.ofRealCLM b.1).val = u.val + mextDeriv η.val := by
  have hcl : F.complexClass b = complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) F.Points 4
      (complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4 (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b)) :=
    (F.complexClass_def b).trans ((deRhamClass_ofReal F.Points 4 b).trans
      ((complexDeRhamComparison_ofReal 𝓘(ℝ, Fin 4 → ℂ) F.Points 4
        (deRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4 b)).symm.trans
        (congrArg _ (complexDeRhamCohomology.ofReal_mk 𝓘(ℝ, Fin 4 → ℂ) 4 b))))
  rw [deRhamClass_snd_eq_map_hodgePiece] at hb
  obtain ⟨c, hc, hcb⟩ := hb
  have hinj := (integrationComparison_bijective (E := Fin 4 → ℂ) F.Points).1 4
  have hceq := hinj.1 (hcb.trans hcl)
  obtain ⟨φ, hφ, hφc⟩ := (complexDeRhamCohomology.mem_hodgePiece_iff _ (by norm_num) c).1 hc
  have hex := (complexDeRhamCohomology.mk_eq_mk_iff 𝓘(ℝ, Fin 4 → ℂ) 4 _ φ).1 (hceq.symm.trans hφc.symm)
  rw [complexExactForms_succ] at hex
  obtain ⟨η, hη⟩ := hex
  refine ⟨φ.1, η, hφ, ?_⟩
  have h1 : mextDeriv η.val = (SmoothForm.mapCoeff Complex.ofRealCLM b.1).val - φ.1.val := by
    refine Eq.trans ?_ ((congrArg Subtype.val hη).trans ?_)
    · rw [complexMextDerivₗ_apply]
      simp
    · rw [Submodule.coe_sub, closedForms.coe_ofReal]
  rw [h1, add_sub_cancel]

/-- **Type kills the period.** Let `W` be a closed complex four-form on a smooth cubic fourfold, of
type `(4,0) + (3,1)` at every point, and `w` the real form obtained from `W` by a real linear map from
the complex numbers to the real numbers. If the class of a closed real four-form `b` is of type
`(2,2)`, then the integral of `w ∧ b` is zero. -/
@[blueprint "nl_type_kills_period"]
theorem pairing_eq_zero_of_type (W : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4)
    (hWc : mextDeriv W.val = 0)
    (hW : ∀ x : F.Points, let φ : (Fin 4 → ℂ) [⋀^Fin 4]→L[ℝ] ℂ := W.val x
      (Complex.I • ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).alternatingDerivation
        ((Complex.I • ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).alternatingDerivation φ) =
      (2 * (3 : ℕ) * Complex.I) •
        (Complex.I • ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).alternatingDerivation φ +
        (((3 : ℕ) : ℂ) ^ 2 - 1) • φ)
    (L : ℂ →L[ℝ] ℝ) (w b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4)
    (hw : w.1 = SmoothForm.mapCoeff L W)
    (hb : F.complexClass b ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 2 2) :
    F.pairing w b = 0 := by
  obtain ⟨u, η, hu, hub⟩ := F.exists_isOfType_add_mextDeriv b hb
  let μ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L).comp (ContinuousLinearMap.mul ℝ ℂ)
  have h1 : (SmoothForm.wedge w.1 b.1).val =
      RoughForm.wedgeWith μ W.val (SmoothForm.mapCoeff Complex.ofRealCLM b.1).val := by
    have hμ : (ContinuousLinearMap.mul ℝ ℝ).comp L =
        μ.bilinearComp (ContinuousLinearMap.id ℝ ℂ) Complex.ofRealCLM := by
      refine ContinuousLinearMap.ext fun z => ContinuousLinearMap.ext fun t => ?_
      change L z * t = L (z * (t : ℂ))
      rw [mul_comm z, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    rw [← SmoothForm.coe_wedgeWith, SmoothForm.wedge_def, hw, SmoothForm.wedgeWith_mapCoeff_left,
      SmoothForm.wedgeWith_mapCoeff_right, hμ]
  have h3 : RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) W.val u.val = 0 := by
    funext x
    have hux := hu.apply x
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hux
    exact (RoughForm.wedgeWith_apply' _ _ _ _).trans
      (pairedWedge_eq_zero_of_type (V := Fin 4 → ℂ) (k := 3) (p := 2) (by simp) (hW x) hux _)
  have h2 : RoughForm.wedgeWith μ W.val u.val = 0 := by
    have h := RoughForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℂ) μ
      (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℝ ℂ) L (fun _ _ => rfl) W.val u.val
    rw [h3, RoughForm.mapCoeff_zero, RoughForm.mapCoeff_id, RoughForm.mapCoeff_id] at h
    exact h.symm
  rw [F.pairing_def, h1, hub, RoughForm.wedgeWith_add_right, h2, zero_add]
  exact integralTopForm_wedgeWith_mextDeriv_eq_zero _ μ W hWc η

end HodgeAtoms.SmoothCubicEquation
