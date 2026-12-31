module

public import TauCeti.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Fintype.BigOperators

public section
namespace HodgeAtoms

/-- Summing degreewise coordinates on one base and a family of center
copies recovers the sum of their images under the chosen linear maps. -/
theorem sum_split_degree_coordinates
    {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    {X Z : ℕ → Type} [∀ q, AddCommMonoid (X q)] [∀ q, Module R (X q)]
    [∀ q, AddCommMonoid (Z q)] [∀ q, Module R (Z q)]
    {ι κ : ℕ → Type} {J : Type} [Fintype J]
    [Fintype (Σ q, ι q)] [Fintype (Σ q, κ q)]
    [Fintype ((Σ q, ι q) ⊕ (Σ q, J × κ q))]
    (bx : ∀ q, Module.Basis (ι q) R (X q)) (bz : ∀ q, Module.Basis (κ q) R (Z q))
    (f : DirectSum ℕ X →ₗ[R] V) (g : J → DirectSum ℕ Z →ₗ[R] V)
    (x : DirectSum ℕ X) (z : J → DirectSum ℕ Z)
    (a : (Σ q, ι q) ⊕ (Σ q, J × κ q) → R)
    (hx : ∀ i : Σ q, ι q, a (.inl i) = (bx i.1).repr (x i.1) i.2)
    (hz : ∀ j (i : Σ q, κ q), a (.inr ⟨i.1,j,i.2⟩) = (bz i.1).repr (z j i.1) i.2) :
    let b : (Σ q, ι q) ⊕ (Σ q, J × κ q) → V := Sum.elim
      (fun i => f (DirectSum.of X i.1 (bx i.1 i.2)))
      (fun i => g i.2.1 (DirectSum.of Z i.1 (bz i.1 i.2.2)))
    ∑ i, a i • b i = f x + ∑ j, g j (z j) := by
  intro b
  have hs {M : ℕ → Type} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
      {η : ℕ → Type} [Fintype (Σ q, η q)] (d : ∀ q, Module.Basis (η q) R (M q))
      (u : DirectSum ℕ M →ₗ[R] V) (v : DirectSum ℕ M) :
      ∑ i : Σ q, η q, (d i.1).repr (v i.1) i.2 • u (DirectSum.of M i.1 (d i.1 i.2)) =
        u v := by
    have h := congrArg u ((DFinsupp.basis d).sum_repr v)
    rw [map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [map_smul, DFinsupp.basis_repr, DFinsupp.basis_apply,
      DirectSum.single_eq_lof R, DirectSum.lof_eq_of]
  let E : ((Σ q, ι q) ⊕ (J × (Σ q, κ q))) ≃ ((Σ q, ι q) ⊕ (Σ q, J × κ q)) :=
    Equiv.sumCongr (Equiv.refl _) {
      toFun := fun i => ⟨i.2.1, i.1, i.2.2⟩
      invFun := fun i => (i.2.1, ⟨i.1, i.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv E (fun i => a (E i) • b (E i)) (fun i => a i • b i)
    (fun _ => rfl), Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hs bx f x)
    exact congrArg (fun c => c • b (.inl i)) (hx i)
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hs bz (g j) (z j))
    exact congrArg (fun c => c • b (.inr ⟨i.1,j,i.2⟩)) (hz j i)

end HodgeAtoms
