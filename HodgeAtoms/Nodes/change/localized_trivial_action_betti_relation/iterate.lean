module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.monomial
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.iterated_projective_bundle
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import TauCeti.Algebra.BigOperators.Pi

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false
variable {r : ℕ} (Z : AffineEquivariantDMStack ℂ r)
local notation "inc" => DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Z i)

theorem equivariantOpCap_monomial_eval
    (D : StackOver (Spec (CommRingCat.of ℂ))) (hD : IsSeparatedDMFiniteType D)
    (H : Fin r → SheafOfModules.{1} (structureSheaf D.X.toSchPseudofunctor))
    [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf D.X.toSchPseudofunctor) (H j)]
    (v t : ℤ)
    (E : ∀ u : ℤ, v ≤ u → EquivariantChowGroup Z u →ₗ[ℚ] rationalChowGroup D.X (u+t))
    (step : ∀ (u : ℤ) (hu : v ≤ u-1) (j : Fin r) (y : EquivariantChowGroup Z u),
      ∃ z : EquivariantChowGroup Z (u-1),
        equivariantOpCap Z (equivariantChowCoefficientMap Z
          (equivariantChowCharacterGenerator (r := r) (Finsupp.single (ULift.up j.rev) 1)))
          (inc u y) = inc (u-1) z ∧
        E (u-1) hu z = rationalChowReindex (by omega)
          (firstChernChowOperation D hD (H j) (u+t) (E u (by omega) y)))
    (u : ℤ) (hu : v ≤ u) (x : EquivariantChowGroup Z u)
    (k : Fin r → ℕ) (w : ℤ) (hw : v ≤ w) (hk : u = w + ∑ j, (k j : ℤ)) :
    ∃ y : EquivariantChowGroup Z w,
      equivariantOpCap Z (equivariantChowCoefficientMap Z (characterTowerMonomial k))
        (inc u x) = inc w y ∧
      E w hw y = rationalChowReindex (by omega) (multiChernIter D hD H k (u+t) (E u hu x)) := by
  induction k using TauCeti.multiIndex_induction_add_single generalizing w with
  | zero =>
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, add_zero] at hk
    subst w
    refine ⟨x, ?_, ?_⟩
    · rw [show characterTowerMonomial (0 : Fin r → ℕ) = 1 from characterTowerMonomial_zero, map_one, map_one]
      rfl
    · have hz : multiChernIter D hD H 0 (u+t) (E u hu x) =
          rationalChowReindex (by simp) (E u hu x) := (multiChernIter_laws hD).1 H _ _
      rw [hz, rationalChowReindex_trans, rationalChowReindex_rfl]
  | add_single k j ih =>
    have hs : ∑ i, (((k + Pi.single j 1 : Fin r → ℕ) i : ℕ) : ℤ) = (∑ i, (k i : ℤ)) + 1 := by
      simp [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
    have he : (k + Pi.single j 1 : Fin r → ℕ) = Function.update k j (k j + 1) := by
      funext i
      by_cases h : i = j
      · subst i; simp
      · simp [h]
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, w = b-1 := ⟨w+1, by omega⟩
    obtain ⟨y, hy, hy'⟩ := ih b (by omega) (by omega)
    obtain ⟨z, hz, hz'⟩ := step b hw j y
    refine ⟨z, ?_, ?_⟩
    · rw [he, characterTowerMonomial_update, map_mul, map_mul]
      exact (congrArg (equivariantOpCap Z (equivariantChowCoefficientMap Z
        (equivariantChowCharacterGenerator (r := r) (Finsupp.single (ULift.up j.rev) 1)))) hy).trans hz
    · rw [hz', hy', firstChernChowOperation_reindex D hD (H j) (show u+t - ∑ i, (k i : ℤ) = b+t by omega) (by omega),
        (multiChernIter_laws hD).2.2.2.2 H k j, rationalChowReindex_trans, rationalChowReindex_trans]
      have hchange := (multiChernIter_laws hD).2.2.1 H he (u+t) (E u hu x)
      rw [hchange, rationalChowReindex_trans]

end HodgeAtoms.Stack
