module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift.fermat
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.unitary_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.unitary_symmetry.invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.plane
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.type_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.fermat_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.unitary.dual_vector
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

public section

open MvPolynomial TauCeti Projectivization Matrix
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms.SmoothCubicEquation

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

variable {F : SmoothCubicEquation}

/-- **Derivative forms and unitary symmetries.** Let `S` and `S'` be the forms on the Fermat cubic
fourfold for the directions `G` and `G'`. If the unitary matrix `U` keeps the Fermat cubic and
`G ∘ U = c G'`, then the pullback of `S` under the symmetry given by `U` is `det U * c` times `S'`. -/
theorem mpullback_derivativeForm {S S' : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4}
    {G G' : MvPolynomial (Fin (3 + 1 + 2)) ℂ} (hS : HasConeValue S (fermatDerivativeValue G))
    (hS' : HasConeValue S' (fermatDerivativeValue G')) (hG : G.IsHomogeneous (2 + 1))
    {U : unitaryGroup (Fin (5 + 1)) ℂ}
    (hU : aeval (fun i => ∑ j, C (U.1 i j) * X j) (∑ i, X i ^ 3 : MvPolynomial (Fin (3 + 1 + 2)) ℂ) =
      ∑ i, X i ^ 3)
    {c : ℂ} (hc : aeval (fun i => ∑ j, C (U.1 i j) * X j) G = c • G')
    {φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points}
    (hφ : ∀ p, F.toProjective (φ p) = U • F.toProjective p) :
    SmoothForm.mpullback φ φ.contMDiff S = (U.1.det * c) • S' := by
  have h := (hS.mpullback hφ).eq (hS'.add_smul hS' (U.1.det * c) 0) fun x v => by
    have hx : U.1 *ᵥ (x : Fin (5 + 1) → ℂ) ≠ 0 := mem_puncturedSpace.1 (U • x).2
    have hx0 : (x : Fin (5 + 1) → ℂ) ≠ 0 := mem_puncturedSpace.1 x.2
    refine (fermatDerivativeValue_unitary U.2 hG hU hx v).trans ?_
    rw [hc, fermatDerivativeValue_smul c G' hx0]
    ring
  rw [h, zero_smul, add_zero]

/-- The derivative form of the Fermat cubic fourfold in the direction `X₀ X₂ X₄` is not exact. -/
theorem derivativeForm_ne_mextDeriv (hF : F.form = ∑ i, X i ^ 3)
    {S : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4}
    (hS : HasConeValue S (fermatDerivativeValue (X 0 * X 2 * X 4)))
    (η : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 3) : S.val ≠ mextDeriv η.val := by
  have h1 : (![1, 1, 1] : Fin (2 + 1) → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine F.not_exact_of_plane hF S
    (fun y => 32 / 27 * ‖y 0 * y 1 * y 2‖ ^ 2 / (∑ i, ‖y i‖ ^ 4) ^ 3) (fun y => by positivity)
    ⟨![1, 1, 1], mem_puncturedSpace.2 h1⟩ (by simp [Fin.sum_univ_three]; norm_num) ?_ η
  intro y e f x p u hx hxp hu
  rw [hasConeValue_iff] at hS
  have hy : (y : Fin (2 + 1) → ℂ) ≠ 0 := mem_puncturedSpace.1 y.2
  refine (congrArg Complex.re ((hS x p _ u hxp hu).trans ((congrArg (fun z =>
    fermatDerivativeValue (X 0 * X 2 * X 4) z _) hx).trans (fermatDerivativeValue_plane hy e f)))).trans
      (Complex.ofReal_re _)

/-- **The derivative forms for the products of three different variables are not exact.** -/
@[blueprint "nl_derivative_form_not_exact"]
theorem derivativeForm_prod_ne_mextDeriv (hF : F.form = ∑ i, X i ^ 3)
    (S : MvPolynomial (Fin (3 + 1 + 2)) ℂ → SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4)
    (hS : ∀ G : MvPolynomial (Fin (3 + 1 + 2)) ℂ, G.IsHomogeneous (2 + 1) →
      HasConeValue (S G) (fermatDerivativeValue G))
    {s : Finset (Fin 6)} (hs : s.card = 3) (η : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 3) :
    (S (∏ i ∈ s, X i)).val ≠ mextDeriv η.val := by
  intro hη
  have hhom (t : Finset (Fin 6)) (ht : t.card = 3) :
      (∏ i ∈ t, X i : MvPolynomial (Fin (3 + 1 + 2)) ℂ).IsHomogeneous (2 + 1) := by
    have h := IsHomogeneous.prod t (fun i => (X i : MvPolynomial (Fin (3 + 1 + 2)) ℂ)) (fun _ => 1)
      fun i _ => isHomogeneous_X ℂ i
    simpa [ht] using h
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq (s := s) (t := {0, 2, 4}) (by rw [hs]; rfl)
  let U : unitaryGroup (Fin (5 + 1)) ℂ := ⟨σ.permMatrix ℂ, permMatrix_mem_unitaryGroup σ⟩
  obtain ⟨φ, hφ⟩ := F.exists_unitary_diffeomorph U fun x => by
    rw [hF, ← eval_linearChange, fermatCubic_permMatrix σ]
  have ht : (∏ i ∈ ({0, 2, 4} : Finset (Fin 6)), X i : MvPolynomial (Fin (3 + 1 + 2)) ℂ) =
      X 0 * X 2 * X 4 := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      mul_assoc]
  have h024 := hhom {0, 2, 4} rfl
  have h := mpullback_derivativeForm (hS _ (hhom s hs)) (hS _ h024) (hhom s hs) (U := U)
    (fermatCubic_permMatrix σ) (c := 1) (by rw [one_smul, ← hσ]; exact prod_X_permMatrix σ s) hφ
  have hdet : U.1.det * 1 ≠ 0 := by
    rw [mul_one]
    exact (UnitaryGroup.det_isUnit U).ne_zero
  rw [ht] at h h024
  refine derivativeForm_ne_mextDeriv hF (hS _ h024)
    ((U.1.det * 1)⁻¹ • SmoothForm.mpullback φ φ.contMDiff η) ?_
  have h1 : S (∏ i ∈ s, X i) = complexMextDerivₗ 𝓘(ℝ, Fin 4 → ℂ) 3 η := Subtype.ext (by
    rw [complexMextDerivₗ_apply, hη]
    simp)
  have h2 : S (X 0 * X 2 * X 4) = complexMextDerivₗ 𝓘(ℝ, Fin 4 → ℂ) 3
      ((U.1.det * 1)⁻¹ • SmoothForm.mpullback φ φ.contMDiff η) := by
    rw [LinearMap.map_smul, eq_inv_smul_iff₀ hdet, ← h, h1, complexMextDerivₗ_apply,
      complexMextDerivₗ_apply]
    exact (SmoothForm.mextDerivₗ_mpullback φ φ.contMDiff 3 η).symm
  refine (congrArg Subtype.val h2).trans ?_
  rw [complexMextDerivₗ_apply]
  simp

/-- A closed complex four-form with class zero is exact. -/
theorem exists_mextDeriv_of_class_eq_zero
    (S : (HodgeAtoms.closedForms (Fin 4 → ℂ) F.Points).1 4)
    (h : (deRhamClass (E := Fin 4 → ℂ) F.Points).1 4 S = 0) :
    ∃ η : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 3, S.1.val = mextDeriv η.val := by
  rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap, HodgeAtoms.deRhamClassMap_eq] at h
  have h1 := ((integrationComparison_bijective (E := Fin 4 → ℂ) F.Points).1 4).1
    (h.trans (map_zero _).symm)
  have h2 := (complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, Fin 4 → ℂ) 4 S).1 h1
  rw [complexExactForms_succ] at h2
  obtain ⟨η, hη⟩ := h2
  refine ⟨η, (congrArg Subtype.val hη.symm).trans ?_⟩
  rw [complexMextDerivₗ_apply]
  simp

end HodgeAtoms.SmoothCubicEquation
