module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.monomial
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
local notation "Xtriv" => trivialEquivariantDMStack G hG r
local notation "Rpol" => EquivariantChowCoefficients.{0} r
local notation "inclLift" => (fun p : LocalizedTrivialActionBettiIndex r G =>
  DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Xtriv i) (p.2.1 : ℤ)
    (trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2))

local notation "Ch" => (fun d : ℕ => Rpol ⊗[ℚ] rationalChowGroup (Base(G)).X (d : ℤ))

theorem trivialActionChow_of_degree_retractions
    (recover : ∀ (m : ℕ) (v : ℤ),
      ∃ f : EquivariantChowGroup Xtriv v →ₗ[ℚ] DirectSum ℕ Ch,
        ∀ (p : LocalizedTrivialActionBettiIndex r G) (k : Fin r → ℕ),
          (∀ j, k j ≤ m) → (p.2.1 : ℤ) = v + ∑ j, (k j : ℤ) →
          ∃ y : EquivariantChowGroup Xtriv v,
            equivariantOpCap Xtriv (equivariantChowCoefficientMap Xtriv
              (characterTowerMonomial k)) (inclLift p) =
                DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Xtriv i) v y ∧
            f y = DirectSum.lof ℚ ℕ Ch p.2.1 (characterTowerMonomial k ⊗ₜ[ℚ] p.2.2))
    (s : Finset (LocalizedTrivialActionBettiIndex r G))
    (c : LocalizedTrivialActionBettiIndex r G → Rpol)
    (h : (∑ i ∈ s, equivariantOpCap Xtriv
      (equivariantChowCoefficientMap Xtriv (c i)) (inclLift i)) = 0) :
    (∑ i ∈ s, DirectSum.lof ℚ ℕ
      (fun d => Rpol ⊗[ℚ] rationalChowGroup (Base(G)).X (d : ℤ))
      i.2.1 (c i ⊗ₜ[ℚ] i.2.2)) = 0 := by
  classical
  obtain ⟨m, hm⟩ := characterMonomial_span s c
  choose f hf using recover m
  let F := DirectSum.toModule ℚ ℤ (DirectSum ℕ Ch) f
  let A := ((equivariantOpCap Xtriv).comp (equivariantChowCoefficientMap Xtriv)).toLinearMap
  have he (p : LocalizedTrivialActionBettiIndex r G) (hp : p ∈ s) :
      F (equivariantOpCap Xtriv (equivariantChowCoefficientMap Xtriv (c p)) (inclLift p)) =
        DirectSum.lof ℚ ℕ Ch p.2.1 (c p ⊗ₜ[ℚ] p.2.2) := by
    let u : Rpol →ₗ[ℚ] DirectSum ℕ Ch := F.comp (A.flip (inclLift p))
    let w : Rpol →ₗ[ℚ] DirectSum ℕ Ch :=
      (DirectSum.lof ℚ ℕ Ch p.2.1).comp ((TensorProduct.mk ℚ Rpol _).flip p.2.2)
    refine LinearMap.eqOn_span (f := u) (g := w) ?_ (hm p hp)
    rintro _ ⟨k, hk, rfl⟩
    let v := (p.2.1 : ℤ) - ∑ j, (k j : ℤ)
    obtain ⟨y, hy, hw⟩ := hf v p k hk (sub_add_cancel _ _).symm
    change F (equivariantOpCap Xtriv (equivariantChowCoefficientMap Xtriv
      (characterTowerMonomial k)) (inclLift p)) = _
    rw [hy]
    exact (DirectSum.toModule_lof ℚ (φ := f) v y).trans hw
  let F₀ : (equivariantChowTotalModule Xtriv : Type _) →ₗ[ℚ] DirectSum ℕ Ch := F
  have hz := congrArg F₀ h
  rw [map_sum F₀, map_zero] at hz
  exact (Finset.sum_congr rfl fun p hp => (he p hp).symm).trans hz

end HodgeAtoms.Stack
