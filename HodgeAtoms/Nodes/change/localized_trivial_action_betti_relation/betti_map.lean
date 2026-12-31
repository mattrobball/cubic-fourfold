module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
import Mathlib.Algebra.Algebra.Hom.Rat

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable {A : Type} [CommRing A] [Algebra ℚ A]

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
variable {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
variable (hcoarse : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
variable (coefficients : Localization (equivariantChowDenominators.{0} r) →+* A)

local notation "Lloc" => Localization (equivariantChowDenominators.{0} r)

local notation "R" => EquivariantChowCoefficients.{0} r
local notation "Ch" => (fun d : ℕ => R ⊗[ℚ] rationalChowGroup (Base(G)).X (d : ℤ))
local notation "Bt" => (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))

/-- Extend the ordinary Betti cycle class over polynomial coefficients, doubling
the grading and using the prescribed coefficient homomorphism. -/
theorem trivialActionBettiValue_linearMap :
    ∃ f : DirectSum ℕ Ch →ₗ[ℚ] DirectSum ℕ Bt,
      ∀ (p : LocalizedTrivialActionBettiIndex r G) (c : R),
        f (DirectSum.lof ℚ ℕ Ch p.2.1 (c ⊗ₜ[ℚ] p.2.2)) =
          coefficients (algebraMap R Lloc c) •
            localizedTrivialActionBettiValue (A := A) r G hG hproper π hcoarse p := by
  let φ := (coefficients.comp (algebraMap R Lloc)).toRatAlgHom
  refine ⟨DirectSum.toModule ℚ ℕ _ (fun d =>
    (DirectSum.lof ℚ ℕ Bt (2 * d)).comp (TensorProduct.map φ.toLinearMap
      (properDMStackBettiCycleClass hG hproper π hcoarse d))), ?_⟩
  intro p c
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul,
    localizedTrivialActionBettiValue_apply, ← DirectSum.lof_eq_of A, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

end HodgeAtoms.Stack
