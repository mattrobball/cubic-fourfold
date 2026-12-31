module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.homogeneousComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- Degree preservation on the bulk factor: the substitution `φ` sends every
weighted homogeneous component of the countable bulk superpolynomial algebra
(signed degree `2 - d k` per generator, parity `d k` mod 2) into itself. -/
theorem bulkLinearSubstitutionSuperPolyGraded
    {d : {k : ℕ // 0 < k} → ℕ}
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (φ : TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) →ₐ[ℂ]
        TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))
    (hφ : ∀ k : {k : ℕ // 0 < k},
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j M k) :
    ∀ (w : ℤ × ZMod 2) (x : TensorProduct ℂ
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))),
      x ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w →
      φ x ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w := by
  classical
  let B : Module.Basis (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) ℂ
      (TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) :=
    (MvPolynomial.basisMonomials _ ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra
  let gdeg : {k : ℕ // 0 < k} → ℤ × ZMod 2 :=
    fun k => (2 - (d k : ℤ), if Even (d k) then 0 else 1)
  have hgdeg_even : ∀ {k : {k : ℕ // 0 < k}} (hk : Even (d k)),
      gdeg k = (2 - (d k : ℤ), 0) := by
    intro k hk
    show (2 - (d k : ℤ), if Even (d k) then (0 : ZMod 2) else 1) = _
    simp [hk]
  have hgdeg_odd : ∀ {k : {k : ℕ // 0 < k}} (hk : ¬ Even (d k)),
      gdeg k = (2 - (d k : ℤ), 1) := by
    intro k hk
    show (2 - (d k : ℤ), if Even (d k) then (0 : ZMod 2) else 1) = _
    simp [hk]
  have hcomp : ∀ w : ℤ × ZMod 2,
      CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w =
        Submodule.span ℂ (B '' {m | CountableSuperPolynomialAlgebra.monomialBidegree d m = w}) :=
    fun w => CountableSuperPolynomialAlgebra.homogeneousComponent.eq_def ℂ d w
  have hB : ∀ q : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)},
      B q = (MvPolynomial.monomial q.1 (1 : ℂ)) ⊗ₜ[ℂ]
        ((Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra q.2) := by
    intro q
    obtain ⟨e, F⟩ := q
    show ((MvPolynomial.basisMonomials _ ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra) (e, F) = _
    rw [Module.Basis.tensorProduct_apply]
    congr 1
  have hbasis_mem : ∀ q : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)},
      B q ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d
        (CountableSuperPolynomialAlgebra.monomialBidegree d q) := by
    intro q
    rw [hcomp]
    exact Submodule.subset_span ⟨q, rfl, rfl⟩
  have hmul_basis : ∀ m n : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)},
      B m * B n ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d
        (CountableSuperPolynomialAlgebra.monomialBidegree d m +
          CountableSuperPolynomialAlgebra.monomialBidegree d n) := by
    intro m n
    obtain ⟨e₁, F₁⟩ := m
    obtain ⟨e₂, F₂⟩ := n
    rw [hB, hB, Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul_monomial, mul_one]
    by_cases hd : Disjoint F₁ F₂
    · have hext0 := ExteriorAlgebra.basis_mul_of_disjoint
        (Finsupp.basisSingleOne (R := ℂ)) ⟨F₁, rfl⟩ ⟨F₂, rfl⟩ hd
      have hext : (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra F₁ *
          (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra F₂ =
          (Set.powersetCard.permOfDisjoint (s := ⟨F₁, rfl⟩) (t := ⟨F₂, rfl⟩) hd).sign •
            (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra (F₁ ∪ F₂) := by
        simpa [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union] using hext0
      have hbid : CountableSuperPolynomialAlgebra.monomialBidegree d (e₁ + e₂, F₁ ∪ F₂) =
          CountableSuperPolynomialAlgebra.monomialBidegree d (e₁, F₁) +
            CountableSuperPolynomialAlgebra.monomialBidegree d (e₂, F₂) := by
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def,
          CountableSuperPolynomialAlgebra.monomialBidegree_def,
          CountableSuperPolynomialAlgebra.monomialBidegree_def]
        apply Prod.ext
        · simp only [Prod.fst_add]
          rw [Finsupp.sum_add_index' (fun a => by simp) (fun a b₁ b₂ => by push_cast; ring),
            Finset.sum_union hd]
          ring
        · simp only [Prod.snd_add]
          rw [Finset.card_union_of_disjoint hd, Nat.cast_add]
      have hmem := hbasis_mem (e₁ + e₂, F₁ ∪ F₂)
      rw [hbid] at hmem
      rw [hext]
      have hsmul : ∀ (u : ℤˣ)
          (y : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)),
          u • y = (((u : ℤ) : ℂ)) • y := by
        intro u y
        rcases Int.units_eq_one_or u with h | h <;> simp [h]
      rw [hsmul, TensorProduct.tmul_smul]
      dsimp only
      rw [← hB (e₁ + e₂, F₁ ∪ F₂)]
      exact Submodule.smul_mem _ _ hmem
    · have hext : (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra F₁ *
          (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra F₂ = 0 :=
        ExteriorAlgebra.basis_mul_of_not_disjoint _ ⟨F₁, rfl⟩ ⟨F₂, rfl⟩ hd
      rw [hext]
      simp
  have hmul_mem : ∀ {w₁ w₂ : ℤ × ZMod 2}
      {x y : TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))},
      x ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w₁ →
      y ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d w₂ →
      x * y ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w₁ + w₂) := by
    intro w₁ w₂ x y hx hy
    rw [hcomp w₁] at hx
    rw [hcomp w₂] at hy
    rw [hcomp (w₁ + w₂)]
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨m, hm, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨n, hn, rfl⟩ := hy
            have hmn := hmul_basis m n
            rw [hcomp, hm, hn] at hmn
            exact hmn
        | zero => simp
        | add y₁ y₂ _ _ ih₁ ih₂ =>
            rw [mul_add]
            exact add_mem ih₁ ih₂
        | smul r y _ ih =>
            rw [mul_smul_comm]
            exact Submodule.smul_mem _ r ih
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
        rw [add_mul]
        exact add_mem ih₁ ih₂
    | smul r x _ ih =>
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ r ih
  have hone_mem : (1 : TensorProduct ℂ
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) ∈
      CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d 0 := by
    have h := hbasis_mem (0, ∅)
    have hBeq : B (0, ∅) = 1 := by
      rw [hB]
      simp [Module.Basis.exteriorAlgebra_eq_prod_map_sort, Algebra.TensorProduct.one_def]
    have hbid0 : CountableSuperPolynomialAlgebra.monomialBidegree d
        ((0 : {a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ), ∅) = 0 := by
      rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
      simp [Finsupp.sum]
    rwa [hBeq, hbid0] at h
  have hgen_mem : ∀ k : {k : ℕ // 0 < k},
      natBulkGenerator ℂ d k ∈
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (gdeg k) := by
    intro k
    by_cases hk : Even (d k)
    · have h1 : natBulkGenerator ℂ d k =
          B (Finsupp.single ⟨k, hk⟩ 1, ∅) := by
        rw [hB, natBulkGenerator_of_even ℂ d k hk]
        congr 1
        simp [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
      have hbid : CountableSuperPolynomialAlgebra.monomialBidegree d
          (Finsupp.single ⟨k, hk⟩ 1, ∅) = gdeg k := by
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def, hgdeg_even hk]
        simp [Finsupp.sum_single_index]
      have h2 := hbasis_mem (Finsupp.single ⟨k, hk⟩ 1, ∅)
      rwa [hbid, ← h1] at h2
    · have hko : Odd (d k) := Nat.not_even_iff_odd.mp hk
      have h1 : natBulkGenerator ℂ d k = B (0, {⟨k, hko⟩}) := by
        rw [hB, natBulkGenerator_of_odd ℂ d k hko]
        congr 1
        simp
      have hbid : CountableSuperPolynomialAlgebra.monomialBidegree d
          (0, {⟨k, hko⟩}) = gdeg k := by
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def, hgdeg_odd hk]
        simp [Finsupp.sum]
      have h2 := hbasis_mem (0, {⟨k, hko⟩})
      rwa [hbid, ← h1] at h2
  have hsubst_mem : ∀ k : {k : ℕ // 0 < k},
      bulkLinearSubstitution (natBulkGenerator ℂ d) j M k ∈
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (gdeg k) := by
    intro k
    by_cases hmem : ∃ γ, j γ = k
    · obtain ⟨γ, hγ⟩ := hmem
      rw [← hγ, bulkLinearSubstitution_apply_of_mem _ j M hj γ]
      apply sum_mem
      intro α _
      by_cases hMα : M γ α = 0
      · rw [hMα, zero_smul]
        exact zero_mem _
      · have hdeg : d (j α) = d (j γ) := (hM γ α hMα).symm
        have hg : gdeg (j α) = gdeg (j γ) := by
          show (2 - (d (j α) : ℤ), if Even (d (j α)) then (0 : ZMod 2) else 1) =
            (2 - (d (j γ) : ℤ), if Even (d (j γ)) then (0 : ZMod 2) else 1)
          rw [hdeg]
        rw [← hg]
        exact Submodule.smul_mem _ _ (hgen_mem _)
    · rw [bulkLinearSubstitution_apply_of_not_mem _ j M k hmem]
      exact hgen_mem k
  have hpow_mem : ∀ {k : {k : ℕ // 0 < k}}
      {x : TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))},
      x ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (gdeg k) →
      ∀ n : ℕ, x ^ n ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d
        (n • gdeg k) := by
    intro k x hx n
    induction n with
    | zero => simpa using hone_mem
    | succ n ih =>
        rw [add_nsmul, one_nsmul, pow_succ]
        exact hmul_mem ih hx
  have hlist_mem : ∀ l : List ((ℤ × ZMod 2) ×
        TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))),
      (∀ p ∈ l, p.2 ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d p.1) →
      (l.map Prod.snd).prod ∈
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (l.map Prod.fst).sum := by
    intro l
    induction l with
    | nil =>
        intro _
        simpa using hone_mem
    | cons p l ih =>
        intro hp
        have hp0 := hp p (by simp)
        have ih' := ih (fun q hq => hp q (List.mem_cons.mpr (Or.inr hq)))
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact hmul_mem hp0 ih'
  have hbasis_eq : ∀ q : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)},
      B q =
        ((q.1.support.sort.map fun a => (natBulkGenerator ℂ d a.1) ^ (q.1 a)).prod) *
          ((q.2.sort.map fun o => natBulkGenerator ℂ d o.1).prod) := by
    intro q
    obtain ⟨e, F⟩ := q
    have heven : (MvPolynomial.monomial e (1 : ℂ)) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) =
        ((e.support.sort.map fun a => (natBulkGenerator ℂ d a.1) ^ (e a)).prod) := by
      have hprod : ((e.support.sort.map fun a =>
            (natBulkGenerator ℂ d a.1) ^ (e a)).prod) =
          Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ)
            (A := MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
            (B := ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))
            ((e.support.sort.map fun a => (MvPolynomial.X a) ^ (e a)).prod) := by
        rw [map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
        show (natBulkGenerator ℂ d a.1) ^ (e a) =
          Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ)
            (A := MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
            (B := ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))
            ((MvPolynomial.X a) ^ (e a))
        rw [map_pow, Algebra.TensorProduct.includeLeft_apply,
          ← natBulkGenerator_of_even ℂ d a.1 a.2]
      rw [hprod, Algebra.TensorProduct.includeLeft_apply]
      congr 1
      rw [← MvPolynomial.prod_X_pow_eq_monomial,
        ← List.prod_toFinset _ (Finset.sort_nodup _ _)]
      simp [Finset.sort_toFinset]
    have hodd : (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ]
        ((Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra F) =
        ((F.sort.map fun o => natBulkGenerator ℂ d o.1).prod) := by
      have hprod : ((F.sort.map fun o => natBulkGenerator ℂ d o.1).prod) =
          Algebra.TensorProduct.includeRight (R := ℂ)
            (A := MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
            ((F.sort.map fun o => ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ))).prod) := by
        rw [map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun o _ => ?_)
        show natBulkGenerator ℂ d o.1 =
          Algebra.TensorProduct.includeRight (R := ℂ)
            (A := MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
            (ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ)))
        rw [Algebra.TensorProduct.includeRight_apply,
          ← natBulkGenerator_of_odd ℂ d o.1 o.2]
      rw [hprod, Algebra.TensorProduct.includeRight_apply,
        Module.Basis.exteriorAlgebra_eq_prod_map_sort, List.map_map]
      congr 1
    rw [hB, ← heven, ← hodd, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  intro w x hx
  rw [hcomp w] at hx
  rw [hcomp w]
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      have hqw : CountableSuperPolynomialAlgebra.monomialBidegree d q = w := hq
      obtain ⟨e, F⟩ := q
      rw [hbasis_eq, map_mul, map_list_prod, map_list_prod]
      have heven_mem : (((e.support.sort.map fun a =>
            (natBulkGenerator ℂ d a.1) ^ (e a)).map φ).prod) ∈
          CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d
            ((e.support.sort.map fun a => (e a) • gdeg a.1).sum) := by
        have h := hlist_mem (e.support.sort.map fun a =>
          ((e a) • gdeg a.1, φ ((natBulkGenerator ℂ d a.1) ^ (e a)))) (by
          intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨a, _, rfl⟩ := hp
          rw [map_pow, hφ]
          exact hpow_mem (hsubst_mem a.1) (e a))
        simpa [List.map_map, Function.comp_def] using h
      have hodd_mem : (((F.sort.map fun o => natBulkGenerator ℂ d o.1).map φ).prod) ∈
          CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d
            ((F.sort.map fun o => gdeg o.1).sum) := by
        have h := hlist_mem (F.sort.map fun o =>
          (gdeg o.1, φ (natBulkGenerator ℂ d o.1))) (by
          intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨o, _, rfl⟩ := hp
          rw [hφ]
          exact hsubst_mem o.1)
        have hsnd : ((F.sort.map fun o =>
              (gdeg o.1, φ (natBulkGenerator ℂ d o.1))).map Prod.snd) =
            ((F.sort.map fun o => natBulkGenerator ℂ d o.1).map φ) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun o _ => rfl
        have hfst : ((F.sort.map fun o =>
              (gdeg o.1, φ (natBulkGenerator ℂ d o.1))).map Prod.fst) =
            (F.sort.map fun o => gdeg o.1) := by
          rw [List.map_map]
          exact List.map_congr_left fun o _ => rfl
        rw [hsnd, hfst] at h
        exact h
      have hsE : (e.support.sort.map fun a => (e a) • gdeg a.1).sum =
          ∑ a ∈ e.support, (e a) • gdeg a.1 := by
        rw [← List.sum_toFinset _ (Finset.sort_nodup _ _)]
        simp [Finset.sort_toFinset]
      have hsO : (F.sort.map fun o => gdeg o.1).sum =
          ∑ o ∈ F, gdeg o.1 := by
        rw [← List.sum_toFinset _ (Finset.sort_nodup _ _)]
        simp [Finset.sort_toFinset]
      have htot : (e.support.sort.map fun a => (e a) • gdeg a.1).sum +
            (F.sort.map fun o => gdeg o.1).sum =
          CountableSuperPolynomialAlgebra.monomialBidegree d (e, F) := by
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def, hsE, hsO]
        have hE1 : (∑ a ∈ e.support, ((e a) • gdeg a.1).1) =
            ∑ a ∈ e.support, ((e a : ℤ)) * (2 - (d a.1 : ℤ)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [hgdeg_even a.2]
        have hO1 : (∑ o ∈ F, (gdeg o.1).1) =
            ∑ o ∈ F, (2 - (d o.1 : ℤ)) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          have ho : ¬ Even (d o.1) := Nat.not_even_iff_odd.mpr o.2
          simp [hgdeg_odd ho]
        have hE2 : (∑ a ∈ e.support, ((e a) • gdeg a.1).2) = 0 := by
          rw [Finset.sum_congr rfl (g := fun _ => (0 : ZMod 2))
            (fun a _ => by simp [hgdeg_even a.2])]
          exact Finset.sum_const_zero
        have hO2 : (∑ o ∈ F, (gdeg o.1).2) = ((F.card : ℕ) : ZMod 2) := by
          rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2))
            (fun o _ => by
              have ho : ¬ Even (d o.1) := Nat.not_even_iff_odd.mpr o.2
              simp [hgdeg_odd ho]),
            Finset.sum_const, nsmul_eq_mul, mul_one]
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.fst_sum]
          rw [hE1, hO1]
          rfl
        · simp only [Prod.snd_add, Prod.snd_sum]
          rw [hE2, hO2]
          simp
      have hmem := hmul_mem heven_mem hodd_mem
      rw [htot, hcomp, hqw] at hmem
      exact hmem
  | zero => simp
  | add x y _ _ ih₁ ih₂ =>
      rw [map_add]
      exact add_mem ih₁ ih₂
  | smul r x _ ih =>
      have hsm : φ (r • x) = r • φ x := by
        simp
      rw [hsm]
      exact Submodule.smul_mem _ r ih

end HodgeAtoms
