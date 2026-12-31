module

public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped DirectSum

universe u

namespace HodgeAtoms

/-- Homogeneous classes in the total singular cohomology ring commute up to the Koszul sign: the
sign is `-1` when both degrees are odd and `1` otherwise. -/
theorem singularCohomology_of_mul_of_koszul (X : TopCat.{u}) (k : Type u) [CommRing k] {p q : ℕ}
    (a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    DirectSum.of (fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))
        p a *
      DirectSum.of (fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))
        q b =
    (if Odd (p : ℤ) ∧ Odd (q : ℤ) then (-1 : ℤ) else 1) •
      (DirectSum.of (fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))
          q b *
        DirectSum.of (fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))
          p a) := by
  let H : ℕ → Type u := fun r => ↥(X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r)
  have hcomm := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{u} k) X k
    (μ := (λ_ (𝟙_ (ModuleCat.{u} k))).hom)
    (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
      Category.comp_id])
    (p := p) (q := q) (n := p + q) rfl a b
  have hdeg : ∀ (n : ℕ) (h : q + p = n),
      DirectSum.of H (q + p) (X.singularCup k (λ_ _).inv (λ_ _).hom q p (q + p) rfl b a) =
        DirectSum.of H n (X.singularCup k (λ_ _).inv (λ_ _).hom q p n h b a) := by
    rintro _ rfl
    rfl
  have hsign : (-1 : ℤ) ^ (p * q) = if Odd (p : ℤ) ∧ Odd (q : ℤ) then (-1 : ℤ) else 1 := by
    have hp : Odd (p : ℤ) ↔ Odd p := Int.odd_natCast p
    have hq : Odd (q : ℤ) ↔ Odd q := Int.odd_natCast q
    split_ifs with h
    · exact Odd.neg_one_pow (Nat.odd_mul.2 ⟨hp.1 h.1, hq.1 h.2⟩)
    · refine Even.neg_one_pow (Nat.not_odd_iff_even.1 fun hpq => h ?_)
      obtain ⟨hpOdd, hqOdd⟩ := Nat.odd_mul.1 hpq
      exact ⟨hp.2 hpOdd, hq.2 hqOdd⟩
  rw [← hsign, DirectSum.of_mul_of, DirectSum.of_mul_of]
  change DirectSum.of H (p + q) (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b) =
    (-1 : ℤ) ^ (p * q) •
      DirectSum.of H (q + p) (X.singularCup k (λ_ _).inv (λ_ _).hom q p (q + p) rfl b a)
  rw [hdeg (p + q) (Nat.add_comm q p)]
  have hcomm' : X.singularCup k (λ_ _).inv (λ_ _).hom q p (p + q) (Nat.add_comm q p) b a =
      (-1 : ℤ) ^ (p * q) • X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b := hcomm
  rw [hcomm', map_zsmul, smul_smul, ← mul_pow]
  simp

end HodgeAtoms
