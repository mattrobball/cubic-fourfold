module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "C₀" => ModuleCat.of ℂ ℂ

/-- Degreewise Lefschetz isomorphisms give the unique homogeneous preimages
in the direct sum needed by the Gysin argument. -/
theorem ordinaryLefschetz_of_singularCup (Z : Type) [TopologicalSpace Z]
    (n : ℕ) (w : (TopCat.of Z).singularCohomology C₀ ℂ C₀ 2)
    (hl : ∀ j : ℕ, 0 < j → ∀ _hj : j ≤ n, Function.Bijective
      ((TopCat.of Z).singularCup ℂ (λ_ C₀).inv (λ_ C₀).hom (2 * j) (n - j) (n + j)
        (by omega) ((singularCohomologyCupPower (TopCat.of Z) (K := ℂ) w).1 j))) :
    let l : OrdinaryCohomologyRing Z ℂ := DirectSum.of _ 2 w
    ∀ j : ℕ, (j : ℤ) ≤ n → ∀ x : OrdinaryCohomologyRing Z ℂ,
      (∀ i : ℕ, (i : ℤ) ≠ (n : ℤ) + j → x i = 0) →
      ∃! y : OrdinaryCohomologyRing Z ℂ,
        (∀ i : ℕ, (i : ℤ) ≠ (n : ℤ) - j → y i = 0) ∧ l ^ j * y = x := by
  intro l j hj x hx
  by_cases hj0 : j = 0
  · subst j
    simp only [Nat.cast_zero, add_zero, sub_zero, pow_zero, one_mul] at hx ⊢
    exact ⟨x, ⟨hx, rfl⟩, fun _ h => h.2⟩
  let O := fun k : ℕ => ((TopCat.of Z).singularCohomology C₀ ℂ C₀ k : Type)
  have single (r : ℕ) (z : OrdinaryCohomologyRing Z ℂ) (hz : ∀ i, i ≠ r → z i = 0) :
      z = DirectSum.of O r (z r) := by
    apply DirectSum.ext
    intro i
    by_cases hi : i = r
    · subst i
      rw [DirectSum.of_eq_same]
    rw [hz i hi, DirectSum.of_eq_of_ne (β := O) r i _ hi]
  let pw := singularCohomologyCupPower (TopCat.of Z) (K := ℂ) w
  let f := (TopCat.of Z).singularCup ℂ (λ_ C₀).inv (λ_ C₀).hom
    (2 * j) (n - j) (n + j) (by omega) (pw.1 j)
  have hf : Function.Bijective f := hl j (by omega) (by omega)
  have mul (z : O (n - j)) :
      l ^ j * DirectSum.of O (n - j) z = DirectSum.of O (n + j) (f z) := by
    have hpow : l ^ j = DirectSum.of O (2 * j) (pw.1 j) := (pw.2.2.2.1 j).symm
    rw [hpow]
    exact ordinaryCohomologyRing_of_mul_of Z (by omega : 2 * j + (n - j) = n + j) (pw.1 j) z
  obtain ⟨v, hv⟩ := hf.2 (x (n + j))
  have he := single (n + j) x (fun i hi => hx i (by omega))
  refine ⟨DirectSum.of O (n - j) v, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    exact DirectSum.of_eq_of_ne (β := O) (n - j) i v (by omega)
  · rw [mul, hv]
    exact he.symm
  · rintro z ⟨hz, h⟩
    have ez := single (n - j) z (fun i hi => hz i (by omega))
    rw [ez, mul] at h
    have ev : z (n - j) = v := hf.1 ((DirectSum.of_injective (β := O) (n + j)
      (h.trans he)).trans hv.symm)
    exact ez.trans (congrArg (DirectSum.of O (n - j)) ev)

end HodgeAtoms
