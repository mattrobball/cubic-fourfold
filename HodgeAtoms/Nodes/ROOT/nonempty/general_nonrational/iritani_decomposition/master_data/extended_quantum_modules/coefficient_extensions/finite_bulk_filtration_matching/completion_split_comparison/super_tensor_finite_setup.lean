module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree

public section

open scoped Classical DirectSum TensorProduct

namespace HodgeAtoms

/-- If every component of an element of `I`, computed through the canonical linear
equivalence from an internality proof, lies in `I`, then `I` is homogeneous for the
decomposition chosen from that internality proof. -/
private theorem internal_isHomogeneous_of_forall_component
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) (hInt : DirectSum.IsInternal 𝒜) (I : Ideal A)
    (h : ∀ (x : A), x ∈ I → ∀ w,
      (((DirectSum.component R ℤ (fun u => ↥(𝒜 u)) w)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜) hInt).symm x) : 𝒜 w) : A) ∈ I) :
    letI : DirectSum.Decomposition 𝒜 := hInt.chooseDecomposition
    DirectSum.SetLike.IsHomogeneous 𝒜 I := by
  letI : DirectSum.Decomposition 𝒜 := hInt.chooseDecomposition
  intro w x hx
  have hdec : DirectSum.decompose 𝒜 x =
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜) hInt).symm x := by
    apply hInt.1
    calc
      DirectSum.coeAddMonoidHom 𝒜 (DirectSum.decompose 𝒜 x) = x := by
        change (DirectSum.decompose 𝒜).symm (DirectSum.decompose 𝒜 x) = x
        exact Equiv.symm_apply_apply (DirectSum.decompose 𝒜) x
      _ = DirectSum.coeAddMonoidHom 𝒜 ((LinearEquiv.ofBijective
          (DirectSum.coeLinearMap 𝒜) hInt).symm x) := by
        symm
        change DirectSum.coeLinearMap 𝒜 ((LinearEquiv.ofBijective
          (DirectSum.coeLinearMap 𝒜) hInt).symm x) = x
        exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective
          (DirectSum.coeLinearMap 𝒜) hInt) x
  have hcoord : ((DirectSum.component R ℤ (fun u => ↥(𝒜 u)) w)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜) hInt).symm x) : 𝒜 w) =
      DirectSum.decompose 𝒜 x w :=
    congrArg (fun z : ⨁ u, 𝒜 u => z w) hdec.symm
  rw [← hcoord]
  exact h x hx w

/-- Internal grading, filtration ideal characterization, two-sidedness, homogeneity,
coefficient vanishing, and signed monomial basis multiplication for the finite-coordinate
super-polynomial tensor algebra `U = (R[z] ⊗ R[M]) ⊗ Pτ`. -/
theorem superTensorFiniteSetup_fin
    {R : Type*} [CommRing R]
    {M : Type} [AddCommMonoid M]
    (g : M →+ ℤ)
    (energy : M →+ ℝ)
    (henergy : ∀ β : M, 0 ≤ energy β)
    (L : ℕ)
    (e : Fin L → ℕ) :
    let C := TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)
    let Eτ := {i : Fin L // Even (e i)}
    let Oτ := {i : Fin L // Odd (e i)}
    let Pτ := NatBulkSuperPolynomialAlgebra R e
    let U := TensorProduct R C Pτ
    let t : Fin L → Pτ := natBulkGenerator R e
    let H : Ideal U := Ideal.span (Set.range fun i => (1 : C) ⊗ₜ[R] t i)
    let cBasis := (Polynomial.basisMonomials R).tensorProduct (AddMonoidAlgebra.basis M R)
    let uBasis := cBasis.tensorProduct ((MvPolynomial.basisMonomials Eτ R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra)
    let degreeτ (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) :=
      2 * (m.1.1 : ℤ) + g m.1.2 + (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
    let Udeg (w : ℤ) : Submodule R U := Submodule.span R (uBasis '' {m | degreeτ m = w})
    let FU (k : ℕ) : Ideal U := Ideal.span (uBasis '' {m | k ≤ energy m.1.2})
    let IU (n : ℕ) := FU (n + 1) ⊔ H ^ (n + 1)
    DirectSum.IsInternal Udeg ∧
    SetLike.GradedMonoid Udeg ∧
    (∀ n, IU (n + 1) ≤ IU n) ∧
    (∀ n, (IU n).IsTwoSided) ∧
    (∀ (hInt : DirectSum.IsInternal Udeg) n,
      letI : DirectSum.Decomposition Udeg := hInt.chooseDecomposition
      DirectSum.SetLike.IsHomogeneous Udeg (IU n)) ∧
    (∀ n (x : U), x ∈ IU n ↔
      ∀ m, energy m.1.2 < ((n + 1 : ℕ) : ℝ) →
        m.2.1.degree + m.2.2.card < n + 1 → uBasis.repr x m = 0) ∧
    (∀ m, ∃ n₀, ∀ x ∈ IU n₀, uBasis.repr x m = 0) ∧
    uBasis ((0, 0), (0, ∅)) = (1 : U) ∧
    (∀ (m₁ m₂ : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) (hd : Disjoint m₁.2.2 m₂.2.2),
      uBasis m₁ * uBasis m₂ =
        (Set.powersetCard.permOfDisjoint
          (s := (⟨m₁.2.2, rfl⟩ : Set.powersetCard Oτ m₁.2.2.card))
          (t := (⟨m₂.2.2, rfl⟩ : Set.powersetCard Oτ m₂.2.2.card)) hd).sign •
        uBasis ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2))) ∧
    (∀ (m₁ m₂ : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)), ¬Disjoint m₁.2.2 m₂.2.2 →
      uBasis m₁ * uBasis m₂ = 0) := by
  classical
  intro C Eτ Oτ Pτ U t H cBasis uBasis degreeτ Udeg FU IU
  let _ : Ring C := Algebra.TensorProduct.instRing
  let _ : Algebra R C := Algebra.TensorProduct.instAlgebra
  let _ : Ring Pτ := Algebra.TensorProduct.instRing
  let _ : Algebra R Pτ := Algebra.TensorProduct.instAlgebra
  let _ : Ring U := Algebra.TensorProduct.instRing
  let _ : Algebra R U := Algebra.TensorProduct.instAlgebra
  have hdeg_zero : (0 : Eτ →₀ ℕ).degree = 0 := map_zero _
  have hdeg_add : ∀ a b : Eτ →₀ ℕ, (a + b).degree = a.degree + b.degree := map_add _
  have hdeg_single : ∀ (a : Eτ) (k : ℕ), (Finsupp.single a k).degree = k := fun a k => by
    change ∑ i ∈ (Finsupp.single a k).support, Finsupp.single a k i = k
    by_cases hk : k = 0 <;> simp [hk]
  have span_basis_iff : ∀ (S : Set ((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ))) (x : U),
      x ∈ Submodule.span R (uBasis '' S) ↔ ∀ m, m ∉ S → uBasis.repr x m = 0 := by
    intro S x
    constructor
    · intro hx m hm
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨m', hm', rfl⟩
        rw [uBasis.repr_self, Finsupp.single_apply]
        simp [show m' ≠ m from fun heq => hm (heq ▸ hm')]
      | zero => simp
      | add y z _ _ ihy ihz => simp [ihy, ihz]
      | smul c y _ ih => simp [ih]
    · intro hx
      rw [← uBasis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨m, ?_, rfl⟩
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hm) (hx m hnot)
  have hIntU : DirectSum.IsInternal Udeg := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · intro w
      have hd : Disjoint {m | degreeτ m = w} {m | degreeτ m ≠ w} :=
        Set.disjoint_left.mpr fun m hm hn => hn hm
      apply (uBasis.linearIndependent.disjoint_span_image hd).mono_right
      refine iSup_le fun v => iSup_le fun hv => Submodule.span_mono (Set.image_mono ?_)
      intro m hm
      change degreeτ m ≠ w
      change degreeτ m = v at hm
      exact hm ▸ hv
    · apply le_antisymm le_top
      rw [← uBasis.span_eq, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact (le_iSup Udeg (degreeτ m)) (Submodule.subset_span ⟨m, rfl, rfl⟩)
  have cBasis_one : cBasis (0, 0) = (1 : C) := by
    simp only [cBasis, Module.Basis.tensorProduct_apply', Polynomial.coe_basisMonomials,
      AddMonoidAlgebra.basis_apply]
    change Polynomial.monomial 0 (1 : R) ⊗ₜ[R] AddMonoidAlgebra.single (0 : M) (1 : R) = 1
    rw [Polynomial.monomial_zero_left, map_one, ← AddMonoidAlgebra.one_def,
      ← Algebra.TensorProduct.one_def]
  have cBasis_mul : ∀ a b : ℕ × M, cBasis a * cBasis b = cBasis (a.1 + b.1, a.2 + b.2) := by
    intro a b
    simp only [cBasis, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
      Polynomial.coe_basisMonomials, AddMonoidAlgebra.basis_apply]
    rw [Polynomial.monomial_mul_monomial, one_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have uBasis_one : uBasis ((0, 0), (0, ∅)) = (1 : U) := by
    simp only [uBasis, Module.Basis.tensorProduct_apply', cBasis_one,
      MvPolynomial.coe_basisMonomials, ExteriorAlgebra.basis_apply]
    change (1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R] (1 : ExteriorAlgebra R (Oτ →₀ R))) = 1
    simp [Algebra.TensorProduct.one_def]
  have uBasis_mul_disjoint : ∀ (m₁ m₂ : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ))
      (hd : Disjoint m₁.2.2 m₂.2.2),
      uBasis m₁ * uBasis m₂ =
        (Set.powersetCard.permOfDisjoint
          (s := (⟨m₁.2.2, rfl⟩ : Set.powersetCard Oτ m₁.2.2.card))
          (t := (⟨m₂.2.2, rfl⟩ : Set.powersetCard Oτ m₂.2.2.card)) hd).sign •
        uBasis ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) := by
    intro m₁ m₂ hd
    let s : Set.powersetCard Oτ m₁.2.2.card := ⟨m₁.2.2, rfl⟩
    let s' : Set.powersetCard Oτ m₂.2.2.card := ⟨m₂.2.2, rfl⟩
    simp only [uBasis, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
      cBasis_mul, MvPolynomial.coe_basisMonomials]
    rw [MvPolynomial.monomial_mul_monomial, one_mul,
      ExteriorAlgebra.basis_mul_of_disjoint (Finsupp.basisSingleOne (R := R)) s s' hd,
      Units.smul_def, ← Int.cast_smul_eq_zsmul R, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      Int.cast_smul_eq_zsmul R, ← Units.smul_def]
    congr 2; congr 2
    exact Finset.disjUnion_eq_union m₁.2.2 m₂.2.2 hd
  have uBasis_mul_not_disjoint : ∀ (m₁ m₂ : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)),
      ¬Disjoint m₁.2.2 m₂.2.2 → uBasis m₁ * uBasis m₂ = 0 := by
    intro m₁ m₂ hnd
    let s : Set.powersetCard Oτ m₁.2.2.card := ⟨m₁.2.2, rfl⟩
    let s' : Set.powersetCard Oτ m₂.2.2.card := ⟨m₂.2.2, rfl⟩
    simp only [uBasis, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul]
    rw [ExteriorAlgebra.basis_mul_of_not_disjoint (Finsupp.basisSingleOne (R := R)) s s' hnd,
      TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  have honeU : (1 : U) ∈ Udeg 0 := by
    rw [← uBasis_one]
    exact Submodule.subset_span ⟨((0, 0), (0, ∅)), by
      simp [degreeτ, CountableSuperPolynomialAlgebra.monomialBidegree], rfl⟩
  have mulU : ∀ w v (x : Udeg w) (y : Udeg v), (x : U) * y ∈ Udeg (w + v) := by
    intro w v x y
    refine Submodule.span_induction (p := fun a _ => a * (y : U) ∈ Udeg (w + v)) ?_ ?_ ?_ ?_ x.2
    · rintro _ ⟨m, hm, rfl⟩
      refine Submodule.span_induction (p := fun b _ => uBasis m * b ∈ Udeg (w + v)) ?_ ?_ ?_ ?_ y.2
      · rintro _ ⟨n, hn, rfl⟩
        by_cases hd : Disjoint m.2.2 n.2.2
        · rw [uBasis_mul_disjoint m n hd, Units.smul_def]
          refine zsmul_mem (Submodule.subset_span ?_) _
          refine ⟨((m.1.1 + n.1.1, m.1.2 + n.1.2), (m.2.1 + n.2.1, m.2.2 ∪ n.2.2)), ?_, rfl⟩
          change degreeτ ((m.1.1 + n.1.1, m.1.2 + n.1.2), (m.2.1 + n.2.1, m.2.2 ∪ n.2.2)) = w + v
          rw [← hm, ← hn]
          simp only [degreeτ, CountableSuperPolynomialAlgebra.monomialBidegree, map_add, Nat.cast_add]
          rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [Nat.cast_add, add_mul]), Finset.sum_union hd]
          ring
        · rw [uBasis_mul_not_disjoint m n hd]; exact Submodule.zero_mem _
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have mk_twoSided_ideal : ∀ (S : Set ((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)))
      (_hclosed : ∀ (m n : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)), m ∈ S → Disjoint m.2.2 n.2.2 →
        ((m.1.1 + n.1.1, m.1.2 + n.1.2), (m.2.1 + n.2.1, m.2.2 ∪ n.2.2)) ∈ S),
      ∃ I : Ideal U, I.restrictScalars R = Submodule.span R (uBasis '' S) ∧ I.IsTwoSided := by
    intro S hclosed
    let Msub := Submodule.span R (uBasis '' S)
    have hmul_right : ∀ x ∈ Msub, ∀ y, x * y ∈ Msub := by
      intro x hx y
      have hy : y ∈ Submodule.span R (Set.range uBasis) := by rw [uBasis.span_eq]; trivial
      refine Submodule.span_induction (p := fun a _ => a * y ∈ Msub) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨m, hm, rfl⟩
        refine Submodule.span_induction (p := fun b _ => uBasis m * b ∈ Msub) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨n, rfl⟩
          by_cases hd : Disjoint m.2.2 n.2.2
          · rw [uBasis_mul_disjoint m n hd, Units.smul_def]
            exact zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem uBasis (hclosed m n hm hd))) _
          · rw [uBasis_mul_not_disjoint m n hd]; exact Submodule.zero_mem _
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    have hmul_left : ∀ y, ∀ x ∈ Msub, y * x ∈ Msub := by
      intro y x hx
      have hy : y ∈ Submodule.span R (Set.range uBasis) := by rw [uBasis.span_eq]; trivial
      refine Submodule.span_induction (p := fun a _ => y * a ∈ Msub) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨m, hm, rfl⟩
        refine Submodule.span_induction (p := fun b _ => b * uBasis m ∈ Msub) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨n, rfl⟩
          by_cases hd : Disjoint n.2.2 m.2.2
          · rw [uBasis_mul_disjoint n m hd, Units.smul_def]
            have hmem : ((n.1.1 + m.1.1, n.1.2 + m.1.2), (n.2.1 + m.2.1, n.2.2 ∪ m.2.2)) ∈ S := by
              rw [Nat.add_comm n.1.1 m.1.1, add_comm n.1.2 m.1.2, add_comm n.2.1 m.2.1,
                Finset.union_comm n.2.2 m.2.2]
              exact hclosed m n hm hd.symm
            exact zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem uBasis hmem)) _
          · rw [uBasis_mul_not_disjoint n m hd]; exact Submodule.zero_mem _
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    let I : Ideal U :=
      { carrier := Msub
        add_mem' := fun ha hb => Msub.add_mem ha hb
        zero_mem' := Msub.zero_mem
        smul_mem' := fun r x hx => hmul_left r x hx }
    refine ⟨I, rfl, ?_⟩
    constructor
    intro a b ha
    exact hmul_right a ha b
  have ht_even : ∀ (i : Fin L) (he : Even (e i)),
      (1 : C) ⊗ₜ[R] t i = uBasis ((0, 0), (Finsupp.single ⟨i, he⟩ 1, ∅)) := by
    intro i he
    have hZ : Even ((e i : ℤ)) := (Int.even_natCast (e i)).2 he
    have ht1 : t i = MvPolynomial.X ⟨i, he⟩ ⊗ₜ[R] (1 : ExteriorAlgebra R (Oτ →₀ R)) := by
      unfold t natBulkGenerator bulkGenerator
      simp [hZ, Algebra.TensorProduct.map_tmul, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X]
      rfl
    rw [ht1]
    simp only [uBasis, Module.Basis.tensorProduct_apply', cBasis_one,
      MvPolynomial.coe_basisMonomials, ExteriorAlgebra.basis_apply]
    congr 1
  have ht_odd : ∀ (i : Fin L) (ho : Odd (e i)),
      (1 : C) ⊗ₜ[R] t i = uBasis ((0, 0), (0, {⟨i, ho⟩})) := by
    intro i ho
    have hne : ¬Even (e i) := Nat.not_even_iff_odd.mpr ho
    have hZ : ¬Even ((e i : ℤ)) := by simpa [Int.even_natCast] using hne
    have ht1 : t i = (1 : MvPolynomial Eτ R) ⊗ₜ[R]
        ExteriorAlgebra.ι R (Finsupp.single ⟨i, ho⟩ (1 : R)) := by
      unfold t natBulkGenerator bulkGenerator
      simp [hZ, Algebra.TensorProduct.map_tmul]
      rfl
    rw [ht1]
    simp only [uBasis, Module.Basis.tensorProduct_apply', cBasis_one,
      MvPolynomial.coe_basisMonomials, TauCeti.ExteriorAlgebra.basis_singleton]
    rfl
  -- Ideal power helpers for H in the noncommutative ring U
  have hH_pow_le : ∀ {a b : ℕ}, a ≤ b → H ^ b ≤ H ^ a := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans ?_ ih
      rw [← Nat.add_assoc]
      by_cases h0 : a + k = 0
      · rw [h0, zero_add, Submodule.pow_one, Submodule.pow_zero, Ideal.one_eq_top]
        exact le_top
      · rw [Submodule.pow_succ' H h0]
        exact Ideal.mul_le_right
  have hH_mul_pow : ∀ {a b : ℕ} {x y : U}, x ∈ H ^ a → y ∈ H ^ b →
      (b = 0 → y = 1) → x * y ∈ H ^ (a + b) := by
    intro a b x y hx hy hy0
    by_cases hb : b = 0
    · subst hb; rw [hy0 rfl, mul_one, add_zero]; exact hx
    · rw [Submodule.pow_add H hb]; exact Submodule.mul_mem_mul hx hy
  let BadU (n : ℕ) : Set ((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) :=
    {m | ((n + 1 : ℕ) : ℝ) ≤ energy m.1.2 ∨ n + 1 ≤ m.2.1.degree + m.2.2.card}
  have hIU_span : ∀ n, (IU n).restrictScalars R = Submodule.span R (uBasis '' BadU n) ∧
      (IU n).IsTwoSided := by
    intro n
    have hclosed : ∀ (m m' : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)),
        m ∈ BadU n → Disjoint m.2.2 m'.2.2 →
        ((m.1.1 + m'.1.1, m.1.2 + m'.1.2), (m.2.1 + m'.2.1, m.2.2 ∪ m'.2.2)) ∈ BadU n := by
      intro m m' hm hd
      rcases hm with hE | hD
      · left; rw [map_add]; linarith [henergy m'.1.2]
      · right; rw [hdeg_add, Finset.card_union_of_disjoint hd]; omega
    obtain ⟨Ibad, hIbad_eq, hIbad_two⟩ := mk_twoSided_ideal (BadU n) hclosed
    have hIU_eq : IU n = Ibad := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rw [Ideal.span_le]
          rintro _ ⟨m, hm, rfl⟩
          change uBasis m ∈ Ibad.restrictScalars R
          rw [hIbad_eq]
          exact Submodule.subset_span ⟨m, Or.inl hm, rfl⟩
        · have hIdeg : ∀ k : ℕ, ∃ Ik : Ideal U,
              Ik.restrictScalars R =
                Submodule.span R (uBasis '' {m | k ≤ m.2.1.degree + m.2.2.card}) ∧
              Ik.IsTwoSided := fun k =>
            mk_twoSided_ideal {m | k ≤ m.2.1.degree + m.2.2.card} (fun m m' hm hd => by
              change k ≤ m.2.1.degree + m.2.2.card at hm
              change k ≤ (m.2.1 + m'.2.1).degree + (m.2.2 ∪ m'.2.2).card
              rw [hdeg_add, Finset.card_union_of_disjoint hd]
              omega)
          have hH_pow : ∀ k : ℕ, (H ^ k).restrictScalars R ≤
              Submodule.span R (uBasis '' {m | k ≤ m.2.1.degree + m.2.2.card}) := by
            intro k
            induction k with
            | zero =>
              intro x _
              rw [span_basis_iff]
              intro m hm
              exact absurd (Nat.zero_le _) hm
            | succ k ih =>
              obtain ⟨Ik1, hIk1_eq, _⟩ := hIdeg (k + 1)
              have hle : H ^ (k + 1) ≤ Ik1 := by
                rw [Submodule.pow_succ, Submodule.mul_le]
                intro a ha b hb
                have ha' : a ∈ Submodule.span R
                    (uBasis '' {m | k ≤ m.2.1.degree + m.2.2.card}) := ih ha
                have hb' : b ∈ Submodule.span R
                    (uBasis '' {m | 1 ≤ m.2.1.degree + m.2.2.card}) := by
                  obtain ⟨I1, hI1_eq, _⟩ := hIdeg 1
                  have hH1 : H ≤ I1 := by
                    rw [Ideal.span_le]
                    rintro _ ⟨i, rfl⟩
                    change (1 : C) ⊗ₜ[R] t i ∈ I1.restrictScalars R
                    rw [hI1_eq]
                    by_cases he : Even (e i)
                    · rw [ht_even i he]
                      exact Submodule.subset_span ⟨_, by simp [hdeg_single], rfl⟩
                    · have ho : Odd (e i) := Nat.not_even_iff_odd.mp he
                      rw [ht_odd i ho]
                      exact Submodule.subset_span ⟨_, by simp [hdeg_zero], rfl⟩
                  exact hI1_eq ▸ hH1 hb
                change a * b ∈ Ik1.restrictScalars R
                rw [hIk1_eq]
                refine Submodule.span_induction
                  (p := fun x _ => x * b ∈ Submodule.span R
                    (uBasis '' {m | k + 1 ≤ m.2.1.degree + m.2.2.card})) ?_ ?_ ?_ ?_ ha'
                · rintro _ ⟨m, hm, rfl⟩
                  refine Submodule.span_induction
                    (p := fun y _ => uBasis m * y ∈ Submodule.span R
                      (uBasis '' {m | k + 1 ≤ m.2.1.degree + m.2.2.card})) ?_ ?_ ?_ ?_ hb'
                  · rintro _ ⟨m', hm', rfl⟩
                    by_cases hd : Disjoint m.2.2 m'.2.2
                    · rw [uBasis_mul_disjoint m m' hd, Units.smul_def]
                      change k ≤ m.2.1.degree + m.2.2.card at hm
                      change 1 ≤ m'.2.1.degree + m'.2.2.card at hm'
                      refine zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem uBasis ?_)) _
                      change k + 1 ≤ (m.2.1 + m'.2.1).degree + (m.2.2 ∪ m'.2.2).card
                      rw [hdeg_add, Finset.card_union_of_disjoint hd]
                      omega
                    · rw [uBasis_mul_not_disjoint m m' hd]; exact Submodule.zero_mem _
                  · rw [mul_zero]; exact Submodule.zero_mem _
                  · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
                  · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
                · rw [zero_mul]; exact Submodule.zero_mem _
                · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
                · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
              intro x hx
              exact hIk1_eq ▸ hle hx
          intro x hx
          change x ∈ Ibad.restrictScalars R
          rw [hIbad_eq]
          exact Submodule.span_mono (Set.image_mono (fun m hm => Or.inr hm)) (hH_pow (n + 1) hx)
      · intro x hx
        have hx' : x ∈ Submodule.span R (uBasis '' BadU n) := hIbad_eq ▸ hx
        change x ∈ (IU n).restrictScalars R
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c _ _ ha => Submodule.smul_mem _ c ha) hx'
        rintro _ ⟨m, hm, rfl⟩
        rcases hm with hE | hD
        · exact Ideal.mem_sup_left (Ideal.subset_span ⟨m, hE, rfl⟩)
        · apply Ideal.mem_sup_right
          have hmem_even : ∀ α : Eτ →₀ ℕ,
              (1 : C) ⊗ₜ[R] (MvPolynomial.monomial α (1 : R) ⊗ₜ[R]
                (1 : ExteriorAlgebra R (Oτ →₀ R))) ∈ H ^ α.degree := by
            intro α
            induction α using Finsupp.induction with
            | zero =>
              rw [hdeg_zero, Submodule.pow_zero]
              exact Submodule.one_le.mp le_rfl
            | single_add a k α ha hk ih =>
              have hdeg : (Finsupp.single a k + α).degree = k + α.degree := by
                rw [hdeg_add, hdeg_single]
              rw [hdeg]
              have hpow_t_all : ∀ r : ℕ, ((1 : C) ⊗ₜ[R] t a.1) ^ r =
                  (1 : C) ⊗ₜ[R] (MvPolynomial.monomial (Finsupp.single a r) (1 : R) ⊗ₜ[R]
                    (1 : ExteriorAlgebra R (Oτ →₀ R))) := by
                intro r
                induction r with
                | zero => simp [Algebra.TensorProduct.one_def]; rfl
                | succ r ihr =>
                  rw [pow_succ, ihr, ht_even a.1 a.2]
                  simp only [uBasis, Module.Basis.tensorProduct_apply', cBasis_one,
                    Algebra.TensorProduct.tmul_mul_tmul, one_mul,
                    MvPolynomial.coe_basisMonomials, MvPolynomial.monomial_mul_monomial,
                    ExteriorAlgebra.basis_apply]
                  congr 1
                  change MvPolynomial.monomial (Finsupp.single a r + Finsupp.single a 1) (1 : R) ⊗ₜ[R]
                      (1 : ExteriorAlgebra R (Oτ →₀ R)) =
                    MvPolynomial.monomial (Finsupp.single a (r + 1)) (1 : R) ⊗ₜ[R]
                      (1 : ExteriorAlgebra R (Oτ →₀ R))
                  rw [← Finsupp.single_add]
              have hpow_t := hpow_t_all k
              have hmul_eq : (1 : C) ⊗ₜ[R] (MvPolynomial.monomial (Finsupp.single a k + α) (1 : R) ⊗ₜ[R]
                  (1 : ExteriorAlgebra R (Oτ →₀ R))) =
                  ((1 : C) ⊗ₜ[R] t a.1) ^ k *
                    ((1 : C) ⊗ₜ[R] (MvPolynomial.monomial α (1 : R) ⊗ₜ[R]
                      (1 : ExteriorAlgebra R (Oτ →₀ R)))) := by
                rw [hpow_t, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
                  Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul_monomial,
                  one_mul, one_mul]
              rw [hmul_eq]
              refine hH_mul_pow (Submodule.pow_mem_pow H (Ideal.subset_span ⟨a.1, rfl⟩) k) ih ?_
              intro hα0
              have hα : α = 0 := by
                ext x
                rw [Finsupp.zero_apply]
                by_contra hx0
                have hle : α x ≤ α.degree := by
                  change α x ≤ ∑ i ∈ α.support, α i
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hx0)
                omega
              subst hα
              change (1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                (1 : ExteriorAlgebra R (Oτ →₀ R))) = 1
              simp [Algebra.TensorProduct.one_def]
          have hExtEmpty : (1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
              (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra ∅) = (1 : U) := by
            have h := uBasis_one
            simp only [uBasis, Module.Basis.tensorProduct_apply', cBasis_one,
              MvPolynomial.coe_basisMonomials, MvPolynomial.monomial_zero'] at h
            exact h
          have hmem_odd : ∀ S : Finset Oτ,
              (1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra S) ∈ H ^ S.card := by
            intro S
            induction S using Finset.strongInduction with
            | H S ih =>
              by_cases hS : S = ∅
              · subst hS
                rw [Finset.card_empty, Submodule.pow_zero, hExtEmpty]
                exact Submodule.one_le.mp le_rfl
              · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hS
                have hih := ih (S.erase a) (Finset.erase_ssubset ha)
                have hcard : S.card = 1 + (S.erase a).card := by
                  have := Finset.card_erase_add_one ha; omega
                have hprod := TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase
                  (Finsupp.basisSingleOne (R := R) (ι := Oτ)) a S ha
                have hmul : ((1 : C) ⊗ₜ[R] t a.1) *
                    ((1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                      (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra (S.erase a))) =
                    (TauCeti.ExteriorAlgebra.basisEraseSign a S) •
                    ((1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                      (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra S)) := by
                  rw [ht_odd a.1 a.2]
                  simp only [uBasis, Module.Basis.tensorProduct_apply', cBasis_one,
                    Algebra.TensorProduct.tmul_mul_tmul, one_mul,
                    MvPolynomial.coe_basisMonomials, MvPolynomial.monomial_zero',
                    map_one, Subtype.eta]
                  have hprod' : (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra {a} *
                      (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra (S.erase a) =
                      TauCeti.ExteriorAlgebra.basisEraseSign a S •
                        (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra S := by
                    convert hprod
                  have htmul : (1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                      ((Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra {a} *
                        (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra (S.erase a))) =
                      (TauCeti.ExteriorAlgebra.basisEraseSign a S) •
                      ((1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                        (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra S)) := by
                    rw [hprod', Units.smul_def, ← Int.cast_smul_eq_zsmul R,
                      TensorProduct.tmul_smul, TensorProduct.tmul_smul,
                      Int.cast_smul_eq_zsmul R, ← Units.smul_def]
                  convert htmul
                have hsign_mem : (TauCeti.ExteriorAlgebra.basisEraseSign a S) •
                    ((1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                      (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra S)) ∈
                    H ^ S.card := by
                  rw [← hmul, hcard]
                  refine hH_mul_pow (by rw [Submodule.pow_one]; exact Ideal.subset_span ⟨a.1, rfl⟩) hih ?_
                  intro h0
                  rw [Finset.card_eq_zero.mp h0]
                  exact hExtEmpty
                have hinv := zsmul_mem hsign_mem (((TauCeti.ExteriorAlgebra.basisEraseSign a S)⁻¹ : ℤˣ) : ℤ)
                rw [← Units.smul_def, smul_smul, inv_mul_cancel, one_smul] at hinv
                exact hinv
          have hu_factor : uBasis m =
              (cBasis m.1 ⊗ₜ[R] (1 : Pτ)) *
                (((1 : C) ⊗ₜ[R] (MvPolynomial.monomial m.2.1 (1 : R) ⊗ₜ[R]
                  (1 : ExteriorAlgebra R (Oτ →₀ R)))) *
                 ((1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                  (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra m.2.2))) := by
            simp only [uBasis, Module.Basis.tensorProduct_apply',
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
              MvPolynomial.coe_basisMonomials]
          rw [hu_factor]
          have hprod_mem : ((1 : C) ⊗ₜ[R] (MvPolynomial.monomial m.2.1 (1 : R) ⊗ₜ[R]
              (1 : ExteriorAlgebra R (Oτ →₀ R)))) *
              ((1 : C) ⊗ₜ[R] ((1 : MvPolynomial Eτ R) ⊗ₜ[R]
                (Finsupp.basisSingleOne (R := R) (ι := Oτ)).ExteriorAlgebra m.2.2)) ∈
              H ^ (m.2.1.degree + m.2.2.card) := by
            refine hH_mul_pow (hmem_even m.2.1) (hmem_odd m.2.2) ?_
            intro h0
            rw [Finset.card_eq_zero.mp h0]
            exact hExtEmpty
          exact Ideal.mul_mem_left _ _ (hH_pow_le hD hprod_mem)
    rw [hIU_eq]
    exact ⟨hIbad_eq, hIbad_two⟩
  have hIU_desc : ∀ n, IU (n + 1) ≤ IU n := by
    intro n x hx
    change x ∈ (IU n).restrictScalars R
    rw [(hIU_span n).1]
    have hx' : x ∈ Submodule.span R (uBasis '' BadU (n + 1)) := (hIU_span (n + 1)).1 ▸ hx
    refine Submodule.span_mono (Set.image_mono ?_) hx'
    rintro m (hE | hD)
    · left; push_cast at hE ⊢; linarith
    · right; omega
  have hbasis_homog : ∀ {A : Type _} {ι : Type _} [Ring A] [Algebra R A]
      (B : Module.Basis ι R A) (wt : ι → ℤ)
      (hInt : DirectSum.IsInternal (fun u => Submodule.span R (B '' {m | wt m = u})))
      (I : Ideal A) (S : Set ι)
      (hI : I.restrictScalars R = Submodule.span R (B '' S))
      (x : A), x ∈ I → ∀ w,
      (((DirectSum.component R ℤ (fun u => ↥(Submodule.span R (B '' {m | wt m = u}))) w)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt).symm x) :
          Submodule.span R (B '' {m | wt m = w})) : A) ∈ I := by
    intro A ι _ _ B wt hInt I S hI x hx w
    let G := fun u => Submodule.span R (B '' {m | wt m = u})
    let eG : (⨁ u : ℤ, ↥(G u)) ≃ₗ[R] A :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hInt
    have hcomp_B : ∀ m : ι,
        ((DirectSum.component R ℤ (fun u => ↥(G u)) w (eG.symm (B m)) : G w) : A) =
          if wt m = w then B m else 0 := by
      intro m
      have hm : B m ∈ G (wt m) := Submodule.subset_span ⟨m, rfl, rfl⟩
      have he : eG.symm (B m) = DirectSum.of (fun u => ↥(G u)) (wt m) ⟨B m, hm⟩ := by
        apply eG.injective
        rw [eG.apply_symm_apply]
        change B m = DirectSum.coeLinearMap G (DirectSum.of (fun u => ↥(G u)) (wt m) ⟨B m, hm⟩)
        rw [DirectSum.coeLinearMap_of]
      rw [he, ← DirectSum.lof_eq_of R, DirectSum.component.of]
      by_cases hmw : wt m = w
      · subst hmw; simp
      · simp [hmw]
    have hx' : x ∈ Submodule.span R (B '' S) := hI ▸ hx
    clear hx
    change ((DirectSum.component R ℤ (fun u => ↥(G u)) w (eG.symm x) : G w) : A) ∈
      I.restrictScalars R
    rw [hI]
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨m, hm, rfl⟩
      rw [hcomp_B m]
      split_ifs
      · exact Submodule.subset_span ⟨m, hm, rfl⟩
      · exact Submodule.zero_mem _
    | zero =>
      rw [map_zero eG.symm, map_zero]
      exact Submodule.zero_mem _
    | add y z _ _ ihy ihz =>
      simp only [map_add, Submodule.coe_add]
      exact Submodule.add_mem _ ihy ihz
    | smul c y _ ih =>
      simp only [map_smul, SetLike.val_smul]
      exact Submodule.smul_mem _ c ih
  have hIU_hom : ∀ (hInt : DirectSum.IsInternal Udeg) n,
      letI : DirectSum.Decomposition Udeg := hInt.chooseDecomposition
      DirectSum.SetLike.IsHomogeneous Udeg (IU n) := fun hInt n =>
    internal_isHomogeneous_of_forall_component Udeg hInt (IU n) (fun x hx w =>
      hbasis_homog (A := U) (ι := ((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)))
        uBasis degreeτ hInt (IU n) (BadU n) (hIU_span n).1 x hx w)
  have hgraded : SetLike.GradedMonoid Udeg :=
    { one_mem := honeU
      mul_mem := fun {i j} {gi gj} hgi hgj => mulU i j ⟨gi, hgi⟩ ⟨gj, hgj⟩ }
  have hIU_iff : ∀ n (x : U), x ∈ IU n ↔
      ∀ m, energy m.1.2 < ((n + 1 : ℕ) : ℝ) →
        m.2.1.degree + m.2.2.card < n + 1 → uBasis.repr x m = 0 := by
    intro n x
    change x ∈ (IU n).restrictScalars R ↔ _
    rw [(hIU_span n).1, span_basis_iff]
    constructor
    · intro h m hE hD
      apply h m
      rintro (hE' | hD')
      · linarith
      · omega
    · intro h m hm
      apply h m
      · exact lt_of_not_ge (fun hE => hm (Or.inl hE))
      · exact lt_of_not_ge (fun hD => hm (Or.inr hD))
  have hrawU_vanish : ∀ m, ∃ n₀, ∀ x ∈ IU n₀, uBasis.repr x m = 0 := by
    intro m
    obtain ⟨k, hk⟩ := exists_nat_gt (energy m.1.2)
    refine ⟨max k (m.2.1.degree + m.2.2.card), fun x hx => ?_⟩
    apply (hIU_iff _ x).mp hx m
    · have hle : (k : ℝ) ≤ ((max k (m.2.1.degree + m.2.2.card) + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (Nat.le_succ _)
      linarith
    · exact Nat.lt_succ_of_le (le_max_right _ _)
  exact ⟨hIntU, hgraded, hIU_desc, fun n => (hIU_span n).2, hIU_hom, hIU_iff, hrawU_vanish,
    uBasis_one, uBasis_mul_disjoint, uBasis_mul_not_disjoint⟩

end HodgeAtoms
