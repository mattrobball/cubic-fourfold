module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- A homogeneous degree-three polynomial in two variables over a commutative ring is
determined by its four degree-three coefficients; if a ring homomorphism to `ℂ` kills all
four, it kills the whole polynomial. -/
@[blueprint "symmetric_power_three_map_eq_zero"]
theorem symmetric_power_three_map_eq_zero
    {D : Type*} [CommRing D] {M : Type*} [AddCommGroup M] [Module D M]
    (b : Module.Basis (Fin 2) D M)
    (g : D →+* ℂ)
    (z : SymmetricAlgebra D M)
    (hP_hom : (SymmetricAlgebra.equivMvPolynomial b z).IsHomogeneous 3)
    (hcoeff : ∀ i : Fin 4,
      g ((SymmetricAlgebra.equivMvPolynomial b z).coeff
        (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val)) = 0) :
    MvPolynomial.map g (SymmetricAlgebra.equivMvPolynomial b z) = 0 := by
  classical
  let P : MvPolynomial (Fin 2) D := SymmetricAlgebra.equivMvPolynomial b z
  have hQ_hom : (MvPolynomial.map g P).IsHomogeneous 3 :=
    MvPolynomial.IsHomogeneous.map hP_hom g
  apply MvPolynomial.eq_zero_iff.mpr
  intro d
  by_cases hdeg : d.degree = 3
  · have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      apply Finsupp.ext
      intro k
      fin_cases k <;> simp
    have hsum : d 0 + d 1 = 3 := by
      have hdeg' : d.degree = d 0 + d 1 := by
        conv_lhs => rw [hd]
        simp [map_add, Finsupp.degree_single]
      omega
    let i : Fin 4 := ⟨d 1, by omega⟩
    have hdi : d = Finsupp.single (0 : Fin 2) (3 - i.val) +
        Finsupp.single (1 : Fin 2) i.val := by
      have h0 : d 0 = 3 - d 1 := by omega
      have hi : i.val = d 1 := rfl
      calc d = Finsupp.single (0 : Fin 2) (d 0) +
            Finsupp.single (1 : Fin 2) (d 1) := hd
        _ = Finsupp.single (0 : Fin 2) (3 - i.val) +
            Finsupp.single (1 : Fin 2) i.val := by
              rw [h0, hi]
    rw [hdi, MvPolynomial.coeff_map]
    exact hcoeff i
  · exact hQ_hom.coeff_eq_zero hdeg

/-- In the two-variable polynomial coordinates attached to a basis `w`, the symmetric-algebra
generator of a linear functional `φ` is the linear polynomial whose coefficients are its values
on the basis vectors. -/
@[blueprint "equivMvPolynomial_ι_eq_sum"]
theorem equivMvPolynomial_ι_eq_sum
    {D : Type*} [CommRing D] {M : Type*} [AddCommGroup M] [Module D M]
    (w : Module.Basis (Fin 2) D M) (φ : Module.Dual D M) :
    SymmetricAlgebra.equivMvPolynomial w.dualBasis
      (SymmetricAlgebra.ι D (Module.Dual D M) φ) =
      ∑ j : Fin 2, MvPolynomial.C (φ (w j)) * MvPolynomial.X j := by
  classical
  rw [SymmetricAlgebra.equivMvPolynomial_ι]
  have hexpand : φ = ∑ j : Fin 2, φ (w j) • w.dualBasis j := by
    conv_lhs => rw [← w.dualBasis.sum_repr φ]
    apply Finset.sum_congr rfl
    intro j _
    rw [Module.Basis.dualBasis_repr]
  conv_lhs => rw [hexpand]
  simp only [map_sum, map_smul, Module.Basis.constr_basis, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]

/-- Mapping coefficients along a ring homomorphism that commutes with the base field turns
the `aeval` polynomial attached to a linear functional into the `aeval` polynomial whose
variables carry the coefficient pairs obtained by evaluating the functional at the basis. -/
@[blueprint "map_aeval_equivMvPolynomial_ι_linear"]
theorem map_aeval_equivMvPolynomial_ι_linear
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 6) ℂ V)
    {D : Type*} [CommRing D] [Algebra ℂ D]
    {M : Type*} [AddCommGroup M] [Module D M]
    (w : Module.Basis (Fin 2) D M)
    (L : Module.Dual ℂ V →ₗ[ℂ] Module.Dual D M)
    {S : Type*} [CommRing S] [Algebra ℂ S]
    (g : D →+* S) (hg : g.comp (algebraMap ℂ D) = algebraMap ℂ S)
    (v : Fin 6 → Fin 2 → S)
    (hv : ∀ k j, g (L (b.dualBasis k) (w j)) = v k j)
    (P : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.map g (MvPolynomial.aeval
      (fun k => SymmetricAlgebra.equivMvPolynomial w.dualBasis
        (SymmetricAlgebra.ι D (Module.Dual D M) (L (b.dualBasis k)))) P) =
      MvPolynomial.aeval
        (fun k => ∑ j : Fin 2, MvPolynomial.C (v k j) * MvPolynomial.X j) P := by
  classical
  rw [MvPolynomial.map_aeval]
  have hbase : (MvPolynomial.map g).comp
      (algebraMap ℂ (MvPolynomial (Fin 2) D)) =
      algebraMap ℂ (MvPolynomial (Fin 2) S) := by
    apply RingHom.ext
    intro c
    change MvPolynomial.map g (MvPolynomial.C (algebraMap ℂ D c)) =
      MvPolynomial.C (algebraMap ℂ S c)
    rw [MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (by
      have h := RingHom.congr_fun hg c
      simpa using h)
  have hv' : (fun k => MvPolynomial.map g
        (SymmetricAlgebra.equivMvPolynomial w.dualBasis
          (SymmetricAlgebra.ι D (Module.Dual D M) (L (b.dualBasis k))))) =
      fun k => ∑ j : Fin 2, MvPolynomial.C (v k j) * MvPolynomial.X j := by
    funext k
    rw [equivMvPolynomial_ι_eq_sum w (L (b.dualBasis k))]
    simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    apply Finset.sum_congr rfl
    intro j _
    rw [hv k j]
  rw [hbase, hv']
  rfl

/-- The coefficient of the linear monomial in a linear polynomial in two variables is the
corresponding coefficient function value. -/
@[blueprint "coeff_linear_poly"]
theorem coeff_linear_poly {S : Type*} [CommRing S] (c : Fin 2 → S) (j : Fin 2) :
    (∑ i : Fin 2, MvPolynomial.C (c i) * MvPolynomial.X i).coeff
      (Finsupp.single j 1) = c j := by
  classical
  have hterm : ∀ i : Fin 2,
      (MvPolynomial.C (c i) * MvPolynomial.X i).coeff (Finsupp.single j 1) =
        if i = j then c i else 0 := by
    intro i
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases h : Finsupp.single i 1 = Finsupp.single j 1
    · have hij : i = j := (Finsupp.single_left_inj (by norm_num)).mp h
      subst hij
      simp
    · have hij : i ≠ j := fun he => h ((Finsupp.single_left_inj (by norm_num)).mpr he)
      simp [h, hij]
  rw [MvPolynomial.coeff_sum, Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq']
  simp

/-- If a linear equivalence sends the members of one basis to the corresponding members
of another, then it preserves the basis coordinates of every element. -/
@[blueprint "basis_repr_eq_of_linearEquiv"]
theorem basis_repr_eq_of_linearEquiv
    {D : Type*} [CommRing D]
    {N M : Type*} [AddCommGroup N] [Module D N] [AddCommGroup M] [Module D M]
    {ι : Type*} [Fintype ι]
    (e : N ≃ₗ[D] M) (bN : Module.Basis ι D N) (bM : Module.Basis ι D M)
    (hb : ∀ i, e (bN i) = bM i) (g : N) (m : M) (hg : e g = m) (i : ι) :
    bN.repr g i = bM.repr m i := by
  classical
  have h_e : e g = ∑ j, bN.repr g j • bM j := by
    calc e g = e (∑ j, bN.repr g j • bN j) := by
          rw [bN.sum_repr]
      _ = ∑ j, bN.repr g j • e (bN j) := by simp only [map_sum, map_smul]
      _ = ∑ j, bN.repr g j • bM j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hb j]
  rw [hg] at h_e
  have h := congrArg (fun x => bM.repr x i) h_e
  rw [Module.Basis.repr_sum_self] at h
  exact h.symm

end HodgeAtoms
