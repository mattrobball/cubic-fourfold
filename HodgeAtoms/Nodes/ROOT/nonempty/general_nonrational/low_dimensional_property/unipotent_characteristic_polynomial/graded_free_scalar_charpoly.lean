module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite

public section

open DirectSum Finset Matrix Module Polynomial

variable {R : Type*} [CommRing R]
variable {K : ℕ}
variable {M : Fin (K + 1) → Type*}
variable [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
variable {I : Fin (K + 1) → Type*} [∀ k, Fintype (I k)]

/-- An endomorphism of a finite direct sum of finite free modules which acts by the scalar `u`
on each summand, and whose off-diagonal part lands in strictly higher summands, has
characteristic polynomial `(X - C u)` to the power of the total rank. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.unipotent_characteristic_polynomial.graded_free_scalar_charpoly"]
theorem graded_free_scalar_charpoly (b : ∀ k, Basis (I k) R (M k)) (u : R)
    (φ : (⨁ k, M k) →ₗ[R] ⨁ k, M k)
    (hφ : ∀ k j : Fin (K + 1), j ≤ k → ∀ x : M k,
      component R (Fin (K + 1)) M j
        ((φ - u • (LinearMap.id : (⨁ k, M k) →ₗ[R] ⨁ k, M k))
          (lof R (Fin (K + 1)) M k x)) = 0) :
    (have : ∀ k, Module.Free R (M k) := fun k => Module.Free.of_basis (b k)
     have : ∀ k, Module.Finite R (M k) := fun k => Module.Finite.of_basis (b k)
     φ.charpoly) =
      (X - C u) ^ ∑ k, Fintype.card (I k) := by
  have (k : Fin (K + 1)) : Module.Free R (M k) := Module.Free.of_basis (b k)
  have (k : Fin (K + 1)) : Module.Finite R (M k) := Module.Finite.of_basis (b k)
  have (k : Fin (K + 1)) : DecidableEq (I k) := Classical.decEq _
  have : DecidableEq (Σ k, I k) := Classical.decEq _
  let B : Basis (Σ k, I k) R (⨁ k, M k) := DFinsupp.basis b
  -- Reverse the grade order so the strictly-raising part is block-triangular.
  let grade : (Σ k, I k) → (Fin (K + 1))ᵒᵈ := fun s => OrderDual.toDual s.1
  let A : Matrix (Σ k, I k) (Σ k, I k) R := LinearMap.toMatrix B B φ
  have hrepr (x : ⨁ k, M k) (s : Σ k, I k) :
      B.repr x s = (b s.1).repr (x s.1) s.2 := by
    rfl
  have hbasis (t : Σ k, I k) :
      B t = lof R (Fin (K + 1)) M t.1 (b t.1 t.2) := by
    obtain ⟨k, a⟩ := t
    rw [Basis.apply_eq_iff]
    ext ⟨j, c⟩
    rw [hrepr]
    by_cases h : k = j
    · subst h
      rw [lof_apply, Basis.repr_self]
      by_cases hc : a = c
      · subst hc
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hc)]
        have hne : (⟨k, c⟩ : Σ i, I i) ≠ ⟨k, a⟩ := by
          intro heq
          exact hc (eq_of_heq (HEq.symm (Sigma.mk.inj heq).2))
        rw [Finsupp.single_eq_of_ne hne]
    · rw [← single_eq_lof, DFinsupp.single_eq_of_ne (Ne.symm h), map_zero, Finsupp.zero_apply]
      have hne : (⟨j, c⟩ : Σ k, I k) ≠ ⟨k, a⟩ := by
        intro heq
        exact h (congrArg Sigma.fst heq.symm)
      rw [Finsupp.single_eq_of_ne hne]
  have hentry (p q : Σ k, I k) (hpq : p.1 ≤ q.1) :
      A p q = if p = q then u else 0 := by
    obtain ⟨kp, ap⟩ := p
    obtain ⟨kq, aq⟩ := q
    change (LinearMap.toMatrix B B φ) ⟨kp, ap⟩ ⟨kq, aq⟩ = _
    rw [LinearMap.toMatrix_apply, hbasis ⟨kq, aq⟩, hrepr]
    have hy := hφ kq kp hpq (b kq aq)
    rw [LinearMap.sub_apply, map_sub, sub_eq_zero] at hy
    have hcoe :=
      apply_eq_component (R := R) (φ ((lof R (Fin (K + 1)) M kq) ((b kq) aq))) kp
    rw [hcoe, hy]
    have hcoe' :=
      (apply_eq_component (R := R)
        ((u • (LinearMap.id : (⨁ k, M k) →ₗ[R] ⨁ k, M k))
          ((lof R (Fin (K + 1)) M kq) ((b kq) aq))) kp).symm
    rw [hcoe', LinearMap.smul_apply, LinearMap.id_apply, DirectSum.smul_apply, map_smul,
      Finsupp.smul_apply]
    by_cases hgrade : kp = kq
    · subst hgrade
      rw [lof_apply, Basis.repr_self]
      by_cases hvec : (⟨kp, ap⟩ : Σ k, I k) = ⟨kp, aq⟩
      · have hap : ap = aq := eq_of_heq (Sigma.mk.inj hvec).2
        subst hap
        rw [Finsupp.single_eq_same, smul_eq_mul, mul_one, if_pos rfl]
      · have h2 : ap ≠ aq := by
          intro h
          apply hvec
          cases h
          rfl
        rw [Finsupp.single_eq_of_ne h2, smul_zero, if_neg hvec]
    · rw [← single_eq_lof, DFinsupp.single_eq_of_ne hgrade, map_zero, Finsupp.zero_apply,
        smul_zero, if_neg]
      intro h
      exact hgrade (congrArg Sigma.fst h)
  have htri : A.BlockTriangular grade := by
    intro row col hlt
    rw [OrderDual.toDual_lt_toDual] at hlt
    rw [hentry row col (le_of_lt hlt)]
    have hne : row ≠ col := fun h => (ne_of_lt hlt) (congrArg Sigma.fst h)
    simp [hne]
  have hblock (a : (Fin (K + 1))ᵒᵈ) :
      A.toSquareBlock grade a = diagonal fun _ : {s // grade s = a} => u := by
    ext p q
    simp only [toSquareBlock_def, toBlock_apply, Matrix.of_apply, diagonal_apply]
    have hfst : p.1.1 = q.1.1 :=
      OrderDual.toDual_inj.mp (p.2.trans q.2.symm)
    rw [hentry p.1 q.1 (le_of_eq hfst)]
    by_cases hpq : p.1 = q.1
    · have : p = q := Subtype.ext hpq
      simp [this]
    · have : p ≠ q := fun h => hpq (congrArg Subtype.val h)
      rw [if_neg hpq, if_neg this]
  have hcard :
      ∑ a ∈ univ.image grade, Fintype.card {s // grade s = a} =
        ∑ k, Fintype.card (I k) := by
    rw [← Fintype.card_sigma]
    rw [← Finset.card_univ (α := Σ k, I k)]
    rw [Finset.card_eq_sum_card_image grade Finset.univ]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Fintype.card_subtype fun s : Σ k, I k => grade s = a]
  dsimp only
  rw [← LinearMap.charpoly_toMatrix φ B]
  change A.charpoly = _
  rw [htri.charpoly, Finset.prod_congr rfl (fun a _ => by
    rw [hblock a, charpoly_diagonal, Finset.prod_const, Finset.card_univ])]
  rw [Finset.prod_pow_eq_pow_sum, hcard]
