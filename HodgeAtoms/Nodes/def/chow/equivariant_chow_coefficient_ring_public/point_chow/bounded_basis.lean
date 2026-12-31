module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

public section

namespace HodgeAtoms.Stack

/-- In the stable range the monomials indexed by the projective bundle formula
give a basis of the corresponding symmetric power. -/
theorem symmetricPower_bounded_basis {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {r n p : ℕ} (b : Module.Basis (Fin r) R M)
    (hp : p ≤ n) (d : ℤ) (hd : ((r * n : ℕ) : ℤ) - p = d) :
    let I := {α : Fin r → Fin (n + 1) //
      ((r * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = d}
    ∃ B : Module.Basis I R (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p),
      ∀ α : I, (B α).val = ∏ j, SymmetricAlgebra.ι R M (b j) ^ (α.val j).val := by
  classical
  intro I
  let e : I ≃ {f : Fin r →₀ ℕ // f.degree = p} :=
    { toFun := fun α => ⟨Finsupp.equivFunOnFinite.symm (fun j => (α.val j).val), by
        rw [Finsupp.degree_eq_sum]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        have h := α.property
        rw [← Nat.cast_sum] at h
        omega⟩
      invFun := fun f =>
        have hs : ∑ j, f.val j = p := (Finsupp.degree_eq_sum f.val).symm.trans f.property
        ⟨fun j => ⟨f.val j, by
          have h := Finset.single_le_sum (f := fun i => f.val i)
            (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
          omega⟩, by
          change ((r * n : ℕ) : ℤ) - ∑ j, (f.val j : ℤ) = d
          rw [← Nat.cast_sum, hs, hd]⟩
      left_inv := by
        intro α
        apply Subtype.ext
        funext j
        apply Fin.ext
        exact Finsupp.equivFunOnFinite_symm_apply_apply _ _
      right_inv := by
        intro f
        apply Subtype.ext
        exact Finsupp.equivFunOnFinite.symm_apply_apply f.val }
  let t := Sym.equivFinsuppDegree (Fin r) p
  refine ⟨(b.symmetricAlgebraHomogeneous p).reindex (t.trans e.symm), ?_⟩
  intro α
  rw [Module.Basis.reindex_apply]
  apply (SymmetricAlgebra.equivMvPolynomial b).injective
  rw [TauCeti.SymmetricAlgebra.equivMvPolynomial_symmetricAlgebraHomogeneous_apply]
  have ha : t ((t.trans e.symm).symm α) = e α := t.apply_symm_apply (e α)
  rw [show Sym.equivFinsuppDegree (Fin r) p _ = e α from ha, MvPolynomial.monomial_eq,
    map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  rfl

end HodgeAtoms.Stack
