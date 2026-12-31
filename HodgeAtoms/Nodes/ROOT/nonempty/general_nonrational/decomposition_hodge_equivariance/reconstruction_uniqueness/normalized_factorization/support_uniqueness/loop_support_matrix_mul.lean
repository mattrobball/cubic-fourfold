module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import Mathlib.Algebra.MonoidAlgebra.Support

public section

open TauCeti

namespace HodgeAtoms

local notation "LoopSeries[" parity "," energy "]" =>
  NovikovSeries (SuperMvPowerSeries parity (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ energy

/-- If every loop exponent of `X` satisfies `P`, every loop exponent of `Y` satisfies `Q`, and
`R (a + b)` holds whenever `P a` and `Q b` do, then every loop exponent of the matrix product
`X * Y` satisfies `R`. -/
theorem loopSupport_matrix_mul
    {V Γ M : Type*} [Fintype V] [LinearOrder Γ] [AddCommMonoid M]
    (parity : Γ → ZMod 2) (energy : M →+ ℝ) {P Q R : ℤ → Prop}
    (hPQR : ∀ a b, P a → Q b → R (a + b))
    (X Y : Matrix V V (LoopSeries[parity, energy]))
    (hX : ∀ i j d n a (z : ℤ), ¬ P z →
      ((((X i j).coeff d).coeff n).coeff a).coeff z = 0)
    (hY : ∀ i j d n a (z : ℤ), ¬ Q z →
      ((((Y i j).coeff d).coeff n).coeff a).coeff z = 0) :
    ∀ i j d n a (z : ℤ), ¬ R z →
      (((((X * Y) i j).coeff d).coeff n).coeff a).coeff z = 0 := by
  classical
  have h4 (f g : LaurentPolynomial ℂ) (hf : ∀ z : ℤ, ¬ P z → f.coeff z = 0)
      (hg : ∀ z : ℤ, ¬ Q z → g.coeff z = 0) (z : ℤ) (hz : ¬ R z) : (f * g).coeff z = 0 := by
    by_contra hne
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.1
      (AddMonoidAlgebra.support_coeff_mul_subset f g (Finsupp.mem_support_iff.2 hne))
    have haP : P a := by
      by_contra h
      exact Finsupp.mem_support_iff.1 ha (hf a h)
    have hbQ : Q b := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hb (hg b h)
    exact hz (hab ▸ hPQR a b haP hbQ)
  have h3 (f g : LaurentSeries (LaurentPolynomial ℂ))
      (hf : ∀ a (z : ℤ), ¬ P z → (f.coeff a).coeff z = 0)
      (hg : ∀ a (z : ℤ), ¬ Q z → (g.coeff a).coeff z = 0) :
      ∀ a (z : ℤ), ¬ R z → ((f * g).coeff a).coeff z = 0 := by
    intro a
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_induction _
      (fun s : LaurentPolynomial ℂ => ∀ z : ℤ, ¬ R z → s.coeff z = 0) ?_ ?_ ?_
    · intro s t hs ht z hz
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs z hz, ht z hz, add_zero]
    · intro z _
      rfl
    · intro q _
      exact h4 _ _ (hf q.1) (hg q.2)
  have h2 (f g : SuperMvPowerSeries parity (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ))))
      (hf : ∀ n a (z : ℤ), ¬ P z → ((f.coeff n).coeff a).coeff z = 0)
      (hg : ∀ n a (z : ℤ), ¬ Q z → ((g.coeff n).coeff a).coeff z = 0) :
      ∀ n a (z : ℤ), ¬ R z → (((f * g).coeff n).coeff a).coeff z = 0 := by
    intro n
    by_cases hn : OddSquarefree parity n
    · rw [SuperMvPowerSeries.coeff_mul f g hn]
      refine Finset.sum_induction _
        (fun s : LaurentSeries (LaurentPolynomial ℂ) =>
          ∀ a (z : ℤ), ¬ R z → (s.coeff a).coeff z = 0) ?_ ?_ ?_
      · intro s t hs ht a z hz
        rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs a z hz,
          ht a z hz, add_zero]
      · intro a z _
        rfl
      · intro q _
        have hid (k : ℕ) (y : LaurentSeries (LaurentPolynomial ℂ)) :
            ((AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
              (LaurentSeries (LaurentPolynomial ℂ))) ^ k) y = y :=
          (congrArg (fun φ : LaurentSeries (LaurentPolynomial ℂ) →ₐ[LaurentSeries
            (LaurentPolynomial ℂ)] LaurentSeries (LaurentPolynomial ℂ) => φ y) (one_pow k))
        rw [hid]
        have hprod := h3 (f.coeff q.1) (g.coeff q.2) (hf q.1) (hg q.2)
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent parity q.1 q.2)
          with hu | hu
        · rw [hu, one_smul]
          exact hprod
        · intro a z hz
          rw [hu, Units.neg_smul, one_smul, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg,
            Finsupp.neg_apply, hprod a z hz, neg_zero]
    · intro a z _
      rw [(f * g).coeff_eq_zero_of_not_oddSquarefree hn]
      rfl
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _
    (fun s : LoopSeries[parity, energy] =>
      ∀ d n a (z : ℤ), ¬ R z → (((s.coeff d).coeff n).coeff a).coeff z = 0) ?_ ?_ ?_
  · intro s t hs ht d n a z hz
    rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs d n a z hz, ht d n a z hz, add_zero]
  · intro d n a z _
    rw [NovikovSeries.coeff_zero]
    rfl
  · intro l _ d
    rw [NovikovSeries.coeff_mul]
    refine Finset.sum_induction _
      (fun s : SuperMvPowerSeries parity (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))) =>
        ∀ n a (z : ℤ), ¬ R z → ((s.coeff n).coeff a).coeff z = 0) ?_ ?_ ?_
    · intro s t hs ht n a z hz
      rw [SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs n a z hz, ht n a z hz, add_zero]
    · intro n a z _
      rfl
    · intro q _
      exact h2 _ _ (hX i l q.1) (hY l j q.2)

end HodgeAtoms
