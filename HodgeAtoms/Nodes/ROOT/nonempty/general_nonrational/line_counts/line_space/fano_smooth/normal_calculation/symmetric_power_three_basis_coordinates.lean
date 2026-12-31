module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- For a rank-two free module over a commutative ring, the degree-three symmetric power
has a basis indexed by `Fin 4` whose `i`-th coordinate of an element is the coefficient
of `X₀^(3 - i) X₁^i` in its polynomial coordinates in the dual basis. -/
@[blueprint "symmetric_power_three_basis_coordinates"]
theorem symmetric_power_three_basis_coordinates
    {D : Type*} [CommRing D] {M : Type*} [AddCommGroup M] [Module D M]
    (b : Module.Basis (Fin 2) D M)
    (z : TauCeti.SymmetricAlgebra.homogeneousSubmodule D M 3) :
    ∃ bm : Module.Basis (Fin 4) D (TauCeti.SymmetricAlgebra.homogeneousSubmodule D M 3),
      ∀ i : Fin 4,
        bm.repr z i =
          (SymmetricAlgebra.equivMvPolynomial b z.val).coeff
            (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) := by
  classical
  let m : Fin 4 → Fin 2 →₀ ℕ := fun i =>
    Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val
  have hmdeg : ∀ i : Fin 4, (m i).degree = 3 := by
    intro i
    simp only [m, map_add, Finsupp.degree_single]
    omega
  let f : Fin 4 → {d : Fin 2 →₀ ℕ // d.degree = 3} := fun i => ⟨m i, hmdeg i⟩
  have hdegree_two : ∀ d : Fin 2 →₀ ℕ, d.degree = d 0 + d 1 := by
    intro d
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext k
      fin_cases k <;> simp
    conv_lhs => rw [hd]
    simp [map_add, Finsupp.degree_single]
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h1 : (m i) 1 = (m j) 1 := congrArg (fun d => d.1 1) hij
      simp [m] at h1
      exact Fin.ext h1
    · intro d
      have hsum : d.1 0 + d.1 1 = 3 := by
        rw [← hdegree_two d.1]
        exact d.2
      have hi : d.1 1 < 4 := by omega
      let i : Fin 4 := ⟨d.1 1, hi⟩
      refine ⟨i, ?_⟩
      apply Subtype.ext
      apply Finsupp.ext
      intro k
      fin_cases k
      · have h0 : d.1 0 = 3 - d.1 1 := by omega
        simp [f, m, i, h0]
      · simp [f, m, i]
  let eIdx : Fin 4 ≃ Sym (Fin 2) 3 :=
    (Equiv.ofBijective f hf).trans (Sym.equivFinsuppDegree (Fin 2) 3).symm
  have heIdx_apply (i : Fin 4) :
      (Sym.equivFinsuppDegree (Fin 2) 3 (eIdx i)).val = m i := by
    dsimp only [eIdx, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  let bm : Module.Basis (Fin 4) D (TauCeti.SymmetricAlgebra.homogeneousSubmodule D M 3) :=
    (b.symmetricAlgebraHomogeneous 3).reindex eIdx.symm
  have hbm_apply (i : Fin 4) :
      bm i = b.symmetricAlgebraHomogeneous 3 (eIdx i) := by
    simp [bm, Module.Basis.reindex_apply]
  have himg (i : Fin 4) :
      SymmetricAlgebra.equivMvPolynomial b (bm i).val = MvPolynomial.monomial (m i) 1 := by
    rw [hbm_apply]
    rw [TauCeti.SymmetricAlgebra.equivMvPolynomial_symmetricAlgebraHomogeneous_apply]
    rw [heIdx_apply]
  have hm_inj : Function.Injective m := by
    intro i j hij
    have h1 : (m i) 1 = (m j) 1 := by rw [hij]
    simp [m] at h1
    exact Fin.ext h1
  refine ⟨bm, ?_⟩
  intro i
  have hzval : z.val = ∑ j : Fin 4, bm.repr z j • (bm j).val := by
    have h := congrArg Subtype.val (bm.sum_repr z)
    rw [← h]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ => rfl
  have hzpoly : SymmetricAlgebra.equivMvPolynomial b z.val =
      ∑ j : Fin 4, MvPolynomial.C (bm.repr z j) * MvPolynomial.monomial (m j) 1 := by
    conv_lhs => rw [hzval]
    simp only [map_sum, map_smul, himg]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hterm (j : Fin 4) :
      (MvPolynomial.C (bm.repr z j) * MvPolynomial.monomial (m j) (1 : D)).coeff (m i) =
        if m j = m i then bm.repr z j else 0 := by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    by_cases h : m j = m i
    · simp [h]
    · simp [h]
  rw [hzpoly, MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : m j ≠ m i := fun h => hji (hm_inj h)
    simp [hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end HodgeAtoms
