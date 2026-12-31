module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global

public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.trivialAction_integral_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.geometricBorelPairing_pure_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterGeometricIntegral_support_linear
import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api

import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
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

/-- For a divisor support map it suffices to compare ordinary top-degree
integrals after restricting the pushed class to the fibre. -/
@[blueprint "HodgeAtoms.masterGeometricIntegral_of_ordinary_top"]
theorem masterGeometricIntegral_of_ordinary_top
    (D : Type) [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    (htriv : ∀ (t : ℂˣ) (x : D), t • x = x)
    (m : ℕ) (hd : TopologicalSpace.dim W[X, I].over.left = m + 1)
    (hzero : ∀ x : OrdinaryCohomologyRing D ℂ, ∀ k, 2 * m < k → x k = 0)
    (J : LocalizedBorelLoopCohomology D ℂ →ₗ[A] A)
    (L : OrdinaryCohomologyRing D ℂ →ₗ[ℂ] ℂ)
    (hJ : ∀ x, J (trivialActionLocalizedHom D htriv (1 ⊗ₜ[ℂ] x)) = algebraMap ℂ A (L x))
    (hL : ∀ {k : ℕ}, k ≠ 2 * m → ∀ a, L (DirectSum.of (fun q : ℕ =>
      ((TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) k a) = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (push : BorelCohomologyRing D ℂ →ₗ[ℂ] BorelCohomologyRing F[X, I] ℂ),
      (∀ a, push (borelLambda D ℂ * a) = borelLambda F[X, I] ℂ * push a) →
      (∀ k (a : borelCohomology (ModuleCat.of ℂ ℂ) D k),
        ∃ ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] (k + 2),
          push (DirectSum.lof ℂ ℕ _ k a) = DirectSum.lof ℂ ℕ _ (k + 2) ξ) →
      (∀ a,
        let x := DirectSum.of (fun q : ℕ =>
          ((TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type))
            (2 * m) a
        ordinaryPoincarePairing W[X, I]
          (borelGlobalRes F[X, I] (push (ordinaryToBorelCohomology D htriv x)))
          (borelGlobalRes F[X, I] 1) = L x) →
      ∀ c, algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
        ((geometricBorelFundamentalSolutionRealization W[X, I]
          (masterTarget_action_coordinates g)).2.choose (push c) 1)) =
        J (borelLoopToRational D (Polynomial.C c)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro push hp hdeg htop
  let B := (geometricBorelFundamentalSolutionRealization W[X, I]
    (masterTarget_action_coordinates g)).2.choose
  let f := fun a => algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true) (B (push a) 1))
  let l := fun a => J (borelLoopToRational D (Polynomial.C a))
  let t := algebraMap P A (MvPolynomial.X true)
  obtain ⟨hadd, hlam⟩ := masterGeometricIntegral_support_linear X I g D push hp
  have hl (a : BorelCohomologyRing D ℂ) : l (borelLambda D ℂ * a) = t * l a := by
    have ht : localizedLambda D = algebraMap A (LocalizedBorelLoopCohomology D ℂ) t := by
      rw [localizedLambda_def]
      exact (IsScalarTower.algebraMap_apply P A (LocalizedBorelLoopCohomology D ℂ) (MvPolynomial.X true)).symm
    unfold l
    rw [Polynomial.C_mul, borelLoopToRational_mul, borelLoopToRational_C_lambda,
      ht, ← Algebra.smul_def, map_smul, smul_eq_mul]
  refine trivialAction_integral_ext D htriv f l hadd (by
    intro a b
    unfold l
    rw [map_add, map_add, map_add]) t hlam hl m hzero ?_
  intro k hk a
  let x := DirectSum.of (fun q : ℕ =>
    ((TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) k a
  let c := ordinaryToBorelCohomology D htriv x
  have hc : ∀ j, j ≠ k + 2 → push c j = 0 := by
    intro j hj
    have H (b : borelCohomology (ModuleCat.of ℂ ℂ) D k) :
        push (DirectSum.of (fun q : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) D q : Type)) k b) j = 0 := by
      obtain ⟨ξ, he⟩ := hdeg k b
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at he
      exact (congrArg (fun v : BorelCohomologyRing F[X, I] ℂ => v j) he).trans
        (DirectSum.of_eq_of_ne _ _ _ hj)
    exact (congrArg (fun y : BorelCohomologyRing D ℂ => push y j)
      (ordinaryToBorelCohomology_apply_of D htriv k a)).trans (H _)
  have hP := (geometricBorelFundamentalSolutionRealization W[X, I]
    (masterTarget_action_coordinates g)).2.choose_spec.choose_spec.1
  have hv := geometricBorelPairing_pure_unit W[X, I] (push c) (B (push c) 1)
    (hP _ _) (k + 2) (by omega) hc
  have he : l c = algebraMap ℂ A (L x) := by
    unfold l c
    rw [borelLoopToRational_apply, ← (trivialActionLocalizedHom_spec D htriv).1]
    exact hJ x
  change f c = l c
  unfold f
  rw [hv, he]
  by_cases h : k = 2 * m
  · subst k
    rw [ite_eq_left (by omega), Polynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply ℂ P A]
    exact congrArg (algebraMap ℂ A) (htop a)
  · rw [ite_eq_right (by omega), map_zero, map_zero, show L x = 0 from hL h a, map_zero]

end HodgeAtoms
