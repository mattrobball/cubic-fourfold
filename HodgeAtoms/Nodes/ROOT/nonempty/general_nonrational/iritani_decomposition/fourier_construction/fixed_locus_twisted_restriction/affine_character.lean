module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
public import TauCeti.Algebra.Polynomial.Laurent.Basic

public section

open LaurentPolynomial TensorProduct

namespace HodgeAtoms

universe u

/-- A multiplicative scalar action of the rank-one torus, natural in all
algebras over a connected affine chart, has a unique integral weight.
Testing the universal unit also detects the action over nilpotents. -/
theorem bigJFixed_affine_character (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)]
    (s : ∀ (A : Type u) [CommRing A] [Algebra R A], Aˣ →* A)
    (hs : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (f : A →ₐ[R] B) (x : Aˣ), f (s A x) = s B (Units.map f.toMonoidHom x)) :
    ∃! n : ℤ, ∀ (A : Type u) [CommRing A] [Algebra R A] (x : Aˣ),
      s A x = ((x ^ n : Aˣ) : A) := by
  let P := LaurentPolynomial R
  let t : Pˣ := genericUnit R
  let p := s P t
  have h : IsGroupLikeElem R p := by
    constructor
    · let ε := Bialgebra.counitAlgHom R P
      change ε (s P t) = 1
      have he : Units.map ε.toMonoidHom t = 1 := by
        apply Units.ext
        change Coalgebra.counit (R := R) (t.val) = 1
        rw [show t.val = T 1 from genericUnit_val R, counit_T]
      rw [hs, he, map_one]
    · let Δ := Bialgebra.comulAlgHom R P
      let l : P →ₐ[R] P ⊗[R] P := Algebra.TensorProduct.includeLeft
      let r : P →ₐ[R] P ⊗[R] P := Algebra.TensorProduct.includeRight
      have hd : Units.map Δ.toMonoidHom t = Units.map l.toMonoidHom t * Units.map r.toMonoidHom t := by
        apply Units.ext
        change Coalgebra.comul (R := R) t.val =
          (t.val ⊗ₜ[R] (1 : P)) * ((1 : P) ⊗ₜ[R] t.val)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [show t.val = T 1 from genericUnit_val R, comul_T]
      change Δ (s P t) = p ⊗ₜ[R] p
      rw [hs, hd, map_mul, ← hs l, ← hs r]
      change (p ⊗ₜ[R] (1 : P)) * ((1 : P) ⊗ₜ[R] p) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  obtain ⟨n, hn, hu⟩ := (AddMonoidAlgebra.isGroupLikeElem_iff_eq_single p).mp h
  refine ⟨n, ?_, ?_⟩
  · intro A _ _ x
    let f : P →ₐ[R] A := TauCeti.laurentEval x
    have hf : Units.map f.toMonoidHom t = x := by
      apply Units.ext
      change f t.val = x.val
      rw [show t.val = T 1 from genericUnit_val R]
      exact TauCeti.laurentEval_T_one x
    have hpt : s P t = T n := hn
    have he := hs f t
    rw [hf, hpt] at he
    exact he.symm.trans (TauCeti.laurentEval_T x n)
  · intro m hm
    apply hu
    exact (hm P t).trans (genericUnit_zpow_val R m)

end HodgeAtoms
