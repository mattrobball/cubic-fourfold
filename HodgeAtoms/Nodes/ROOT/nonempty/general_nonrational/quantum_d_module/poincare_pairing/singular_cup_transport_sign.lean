module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Graded commutativity of the complex singular cup product, read through linear equivalences
to a graded family `H` and a linear functional on `⊕ H_k`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.singular_cup_transport_sign"]
theorem singular_cup_transport_sign (T : TopCat.{0}) (H : ℕ → Type) [∀ k, AddCommGroup (H k)]
    [∀ k, Module ℂ (H k)]
    (e : ∀ j : ℕ, (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) j).obj (Opposite.op T) ≃ₗ[ℂ] H j)
    (I : DirectSum ℕ H →ₗ[ℂ] ℂ) (p q : ℕ)
    (a : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p).obj
      (Opposite.op T))
    (b : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).obj
      (Opposite.op T)) :
    I (DirectSum.of H (p + q) (e (p + q)
        (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b))) =
      (-1 : ℂ) ^ (p * q) * I (DirectSum.of H (q + p) (e (q + p)
        (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom q p (q + p) rfl b a))) := by
  have hμ : (β_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ _)).hom ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
    rw [braiding_tensorUnit_left, Category.assoc, ← unitors_inv_equal, Iso.inv_hom_id,
      Category.comp_id]
  have hcast : ∀ (n : ℕ) (h : q + p = n),
      DirectSum.of H (q + p) (e (q + p)
        (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom q p (q + p) rfl b a)) =
      DirectSum.of H n (e n
        (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom q p n h b a)) := by
    rintro n rfl
    rfl
  have hc := T.singularCup_gradedComm_tensorUnit ℂ (C := ModuleCat.{0} ℂ)
    (M := 𝟙_ (ModuleCat.{0} ℂ)) hμ (rfl : p + q = p + q) a b
  have h2 : I (DirectSum.of H (q + p) (e (q + p)
      (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom q p (q + p) rfl b a))) =
      ((-1 : ℤ) ^ (p * q)) • I (DirectSum.of H (p + q) (e (p + q)
        (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b))) := by
    rw [hcast (p + q) (Nat.add_comm q p)]
    erw [hc]
    let f : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (p + q)).obj (Opposite.op T) →ₗ[ℂ] ℂ :=
      I.comp ((DirectSum.lof ℂ ℕ H (p + q)).comp (e (p + q)).toLinearMap)
    exact map_zsmul f ((-1 : ℤ) ^ (p * q)) _
  rw [h2, zsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

end HodgeAtoms
