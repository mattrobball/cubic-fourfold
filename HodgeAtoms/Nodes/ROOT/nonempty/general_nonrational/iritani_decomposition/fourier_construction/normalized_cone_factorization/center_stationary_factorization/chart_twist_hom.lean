module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.koszul_word
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.Data.Multiset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical

public noncomputable section
open scoped TensorProduct DirectSum Topology
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BBase[" d "]" =>
  ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]
local notation "gen[" d "," e "," j "]" =>
  (if h : Even (d (e j)) then
    (Finsupp.single (⟨e j, h⟩ : EvenIdx[d]) 1, (∅ : Finset OddIdx[d]))
  else ((0 : EvenIdx[d] →₀ ℕ), ({⟨e j, Nat.not_even_iff_odd.mp h⟩} : Finset OddIdx[d])))


variable {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d)
    {N : ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))

local notation "Chart" => ↥(chartSubalgebra tgt e bound hb0 hsup)
local notation "Gr" => chartSubalgebraGrading tgt e bound hb0 hsup

/-- The even part of the exponent of the monomial `m`, transported from `J` to the even bulk
indices along `e`. -/
noncomputable def chartEvenExp {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) : EvenIdx[d] →₀ ℕ :=
  (Finsupp.domCongr e m).subtypeDomain (fun p => Even (d p))

/-- The odd part of the exponent of the monomial `m`, transported from `J` to the odd bulk
indices along `e`. -/
noncomputable def chartOddExp {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) : OddIdx[d] →₀ ℕ :=
  (Finsupp.domCongr e m).subtypeDomain (fun p => Odd (d p))

/-- The split bulk data of the monomial `m`: the even exponent function and the odd exponent
function. -/
noncomputable def chartNuC {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) : CBulk[d] :=
  (chartEvenExp d e m, chartOddExp d e m)

/-- The odd coordinates of `m`, as a finite set of odd bulk indices. -/
noncomputable def chartOddFinset {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) : Finset OddIdx[d] :=
  (chartOddExp d e m).support

/-- The bulk basis index of the monomial `m`: the even exponent function and the finite set of
odd coordinates. -/
noncomputable def chartNu {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d] :=
  (chartEvenExp d e m, chartOddFinset d e m)

/-- The odd coordinates of `m`, listed in increasing order along `e` in `J`. -/
noncomputable def chartOddWord {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) : List (Lex (Fin N × ℕ)) :=
  ((chartOddFinset d e m).sort (· ≤ ·)).map fun n => e.symm n.val

/-- The `j`-th bulk generator of the completed ring, split into its even and odd parts. -/
noncomputable def chartGen {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (j : Lex (Fin N × ℕ)) : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d] :=
  if h : Even (d (e j)) then (Finsupp.single ⟨e j, h⟩ 1, ∅)
  else ((0 : EvenIdx[d] →₀ ℕ), ({⟨e j, Nat.not_even_iff_odd.mp h⟩} : Finset OddIdx[d]))

/-- The Koszul sign of sorting the odd coordinates of `m` written in the order of the labels
into the order of the numbering, as a complex number. -/
noncomputable def chartEpsilon {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (m : Lex (Fin N × ℕ) →₀ ℕ) : ℂ :=
  ((bulkKoszulSign θ (chartOddWord d e m).get : ℤ) : ℂ)

variable (b : Module.Basis OddIdx[d] ℂ (OddIdx[d] →₀ ℂ))

/-- The exterior basis on the empty set is the unit. -/
theorem chartExtBasis_empty :
    b.ExteriorAlgebra (∅ : Finset OddIdx[d]) = 1 := by
  classical
  rw [ExteriorAlgebra.basis_apply_ofCard (b := b) (n := 0) (s_card := Finset.card_empty)]
  show ExteriorAlgebra.ιMulti ℂ 0 (⇑b ∘ _) = 1
  rw [ExteriorAlgebra.ιMulti_apply]
  simp

/-- The exterior basis on a singleton is the single exterior product. -/
theorem chartExtBasis_singleton (a : OddIdx[d]) :
    b.ExteriorAlgebra {a} = ExteriorAlgebra.ι ℂ (b a) := by
  classical
  rw [ExteriorAlgebra.basis_apply_ofCard (b := b) (n := 1) (s_card := Finset.card_singleton _)]
  show ExteriorAlgebra.ιMulti ℂ 1 (⇑b ∘ Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard (Finset.card_singleton _))) = ExteriorAlgebra.ι ℂ (b a)
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  congr 1
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- The exterior basis element over a finite set of indices is the product of the single
exterior products listed in increasing order. -/
theorem chartExtBasis_sort_prod (s : Finset OddIdx[d]) :
    b.ExteriorAlgebra s = ((s.sort (· ≤ ·)).map fun a => ExteriorAlgebra.ι ℂ (b a)).prod := by
  classical
  rw [ExteriorAlgebra.basis_apply_ofCard (b := b) (s_card := rfl)]
  show ExteriorAlgebra.ιMulti ℂ s.card (⇑b ∘ ⇑(Finset.orderEmbOfFin s rfl)) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  congr 1
  rw [show (fun i : Fin s.card => ExteriorAlgebra.ι ℂ
        ((⇑b ∘ ⇑(Finset.orderEmbOfFin s rfl)) i)) =
      (fun a => ExteriorAlgebra.ι ℂ (b a)) ∘
        (fun i : Fin s.card => s.sort[i]'(by rw [Finset.length_sort]; exact i.isLt)) from by
    funext i
    simp [Function.comp_apply, Finset.orderEmbOfFin_apply]]
  rw [← List.map_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_ofFn, Fin.getElem_fin]

/-- The even monomial basis is multiplicative. -/
theorem chartMvBasis_mul (p q : EvenIdx[d] →₀ ℕ) :
    MvPolynomial.basisMonomials EvenIdx[d] ℂ p * MvPolynomial.basisMonomials EvenIdx[d] ℂ q =
      MvPolynomial.basisMonomials EvenIdx[d] ℂ (p + q) := by
  classical
  rw [show MvPolynomial.basisMonomials EvenIdx[d] ℂ p = MvPolynomial.monomial p 1 from by
    rw [MvPolynomial.coe_basisMonomials]]
  rw [show MvPolynomial.basisMonomials EvenIdx[d] ℂ q = MvPolynomial.monomial q 1 from by
    rw [MvPolynomial.coe_basisMonomials]]
  rw [show MvPolynomial.basisMonomials EvenIdx[d] ℂ (p + q) = MvPolynomial.monomial (p + q) 1 from by
    rw [MvPolynomial.coe_basisMonomials]]
  rw [MvPolynomial.monomial_mul_monomial, one_mul]

/-- The even part of the tensor basis is multiplicative. -/
theorem chartTensorBasis_even_mul (p q : EvenIdx[d] →₀ ℕ) :
    BBase[d] (p, ∅) * BBase[d] (q, ∅) = BBase[d] (p + q, ∅) := by
  classical
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply,
    chartExtBasis_empty (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))]
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  rw [show (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) * 1 = 1 from one_mul _]
  rw [chartMvBasis_mul p q]

/-- The empty even monomial is the unit. -/
theorem chartTensorBasis_even_zero :
    BBase[d] ((0 : EvenIdx[d] →₀ ℕ), ∅) = 1 := by
  classical
  rw [Module.Basis.tensorProduct_apply,
    chartExtBasis_empty (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))]
  rw [show (MvPolynomial.basisMonomials EvenIdx[d] ℂ) 0 = 1 by
    rw [MvPolynomial.coe_basisMonomials]; simp]
  exact map_one Algebra.TensorProduct.includeLeftRingHom

/-- The zero even monomial is the unit. -/
theorem chartMvBasis_zero :
    MvPolynomial.basisMonomials EvenIdx[d] ℂ 0 = 1 := by
  classical
  rw [MvPolynomial.coe_basisMonomials]; simp

/-- The unit of the even polynomial ring tensored with an exterior basis element is the
tensor basis element at empty even exponent. -/
theorem chartTensorBasis_one_tmul (s : Finset OddIdx[d]) :
    (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra s) =
      BBase[d] ((0 : EvenIdx[d] →₀ ℕ), s) := by
  classical
  rw [Module.Basis.tensorProduct_apply, chartMvBasis_zero]

/-- The Koszul exponent of a singleton against an indicator counts the smaller elements. -/
theorem chartKoszulSingleIndicator (i : OddIdx[d]) (t : Finset OddIdx[d]) :
    TauCeti.koszulExponent (fun _ : OddIdx[d] => (1 : ZMod 2))
        (Finsupp.single i 1) (Finsupp.indicator t fun _ _ => 1) =
      (t.filter (fun j => j < i)).card := by
  have hsupp : (Finsupp.indicator t (fun _ _ => (1 : ℕ))).support ⊆ ↑t := by
    intro a ha
    rw [Finsupp.mem_support_iff] at ha
    by_contra hat
    exact ha (by simp [Finsupp.indicator] at hat ⊢; exact hat)
  have h0 : ∀ γ : OddIdx[d], (Finsupp.indicator t (fun _ _ => (1 : ℕ))).sum
      (fun η n => if η < γ ∧ (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then n * (0 : ℕ) else 0) = 0 := by
    intro γ
    rw [Finsupp.sum_of_support_subset _ hsupp _
      (fun η _ => by by_cases hηi : η < γ <;> simp [hηi])]
    apply Finset.sum_eq_zero
    intro η hη
    by_cases hηi : η < γ <;> simp [hηi, Finsupp.indicator_of_mem hη]
  rw [TauCeti.koszulExponent_apply, Finsupp.sum_single_index (h0 i),
    Finsupp.sum_of_support_subset _ hsupp _
      (fun η _ => by by_cases hηi : η < i <;> simp [hηi]), Finset.card_filter]
  apply Finset.sum_congr rfl
  intro η hη
  simp [Finsupp.indicator_of_mem hη]

/-- A unit of `ℤ` acts on a complex module as its complex cast. -/
theorem chartUnits_smul_cast (u : ℤˣ) (x : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) :
    u • x = ((u : ℤ) : ℂ) • x :=
  (smul_left_cancel_iff u).mpr rfl

/-- Insertion into a finset does not depend on the decidable equality instance. -/
theorem chartFinset_insert_inst_congr {α : Type} (inst1 inst2 : DecidableEq α) (a : α)
    (s : Finset α) :
    @Insert.insert α (Finset α) (@Finset.instInsert α inst1) a s =
      @Insert.insert α (Finset α) (@Finset.instInsert α inst2) a s := by
  ext x
  simp only [Finset.mem_insert]

/-- The product of two exterior basis monomials at disjoint odd index sets is the odd
monomial sign times the basis monomial at the union. -/
theorem chartExtBasis_mul_of_disjoint {s t : Finset OddIdx[d]} (h : Disjoint s t) :
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra s *
      (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra t =
    ((oddMonomialSign d s t : ℤ) : ℂ) •
      (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra (s ∪ t) := by
  classical
  induction s using Finset.induction generalizing t with
  | empty =>
    have hind0 : Finsupp.indicator (∅ : Finset OddIdx[d]) (fun _ _ => (1 : ℕ)) = 0 := by
      ext a
      simp [Finsupp.indicator]
    rw [Finset.empty_union, chartExtBasis_empty (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])),
      one_mul, oddMonomialSign_def, hind0, map_zero]
    simp
  | insert i s hi ih =>
    have ht : Disjoint (insert i s) t := h
    have hi_t : i ∉ t := Finset.disjoint_left.mp ht (Finset.mem_insert_self i s)
    have hst : Disjoint s t := (Finset.disjoint_insert_left.mp ht).2
    set b := Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]) with hb
    have hι : ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra s =
        (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ) •
          b.ExteriorAlgebra (insert i s) := by
      rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right hi, chartUnits_smul_cast,
        chartFinset_insert_inst_congr (fun a b => LinearOrder.toDecidableEq a b) inferInstance]
    have hsign2 : ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra (s ∪ t) =
        (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i (s ∪ t)) : ℤˣ) : ℤ) : ℂ) •
          b.ExteriorAlgebra (insert i (s ∪ t)) := by
      have hnotmem : i ∉ s ∪ t := by simp [Finset.mem_union, hi, hi_t]
      rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right hnotmem, chartUnits_smul_cast,
        chartFinset_insert_inst_congr (fun a b => LinearOrder.toDecidableEq a b) inferInstance]
    have hfilter_insert : ∀ (u : Finset OddIdx[d]),
        (insert i u).filter (fun j => j < i) = u.filter (fun j => j < i) := by
      intro u
      ext a
      by_cases ha : a = i
      · subst ha
        simp
      · simp [Finset.mem_filter, Finset.mem_insert, ha]
    have he1 : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ) =
        (-1 : ℂ) ^ (s.filter (fun j => j < i)).card := by
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilter_insert]
      simp
    have he2 : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i (s ∪ t)) : ℤˣ) : ℤ) : ℂ) =
        (-1 : ℂ) ^ ((s.filter (fun j => j < i)).card + (t.filter (fun j => j < i)).card) := by
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilter_insert]
      have hdisj : Disjoint (s.filter (fun j => j < i)) (t.filter (fun j => j < i)) :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hst)
      rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj, pow_add]
      simp [pow_add]
    have hsign_int : oddMonomialSign d (insert i s) t =
        (-1 : ℤ) ^ (t.filter (fun j => j < i)).card * oddMonomialSign d s t := by
      have hind : Finsupp.indicator (insert i s) (fun _ _ => (1 : ℕ)) =
          Finsupp.indicator s (fun _ _ => (1 : ℕ)) + Finsupp.single i 1 := by
        ext a
        by_cases ha : a = i
        · subst ha
          simp [Finsupp.indicator, hi]
        · by_cases has : a ∈ s <;> simp [Finsupp.indicator, ha, has]
      rw [oddMonomialSign_def d (insert i s) t, oddMonomialSign_def d s t, hind]
      simp only [map_add, AddMonoidHom.add_apply]
      rw [chartKoszulSingleIndicator, pow_add, mul_comm]
    have hscalar : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ *
          ((oddMonomialSign d s t : ℤ) : ℂ) *
          (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i (s ∪ t)) : ℤˣ) : ℤ) : ℂ) =
        ((oddMonomialSign d (insert i s) t : ℤ) : ℂ) := by
      have hsq : ((-1 : ℂ) ^ (s.filter (fun j => j < i)).card) *
          ((-1 : ℂ) ^ (s.filter (fun j => j < i)).card) = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨(s.filter (fun j => j < i)).card, rfl⟩
      have hinv : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ =
          (-1 : ℂ) ^ (s.filter (fun j => j < i)).card := by
        rw [he1, ← inv_pow]
        simp only [inv_neg, inv_one]
      rw [hinv, he2, hsign_int]
      push_cast
      rw [pow_add]
      have key : (-1 : ℂ) ^ (s.filter (fun j => j < i)).card *
            ((oddMonomialSign d s t : ℤ) : ℂ) *
            ((-1 : ℂ) ^ (s.filter (fun j => j < i)).card *
              (-1 : ℂ) ^ (t.filter (fun j => j < i)).card) =
          ((oddMonomialSign d s t : ℤ) : ℂ) * (-1 : ℂ) ^ (t.filter (fun j => j < i)).card *
            (((-1 : ℂ) ^ (s.filter (fun j => j < i)).card) *
              ((-1 : ℂ) ^ (s.filter (fun j => j < i)).card)) := by ring
      rw [key, hsq, mul_one]
      ring
    have hcne : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ) ≠ 0 := by
      rw [he1]
      exact pow_ne_zero _ (by norm_num)
    have hB : b.ExteriorAlgebra (insert i s) =
        (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ •
          (ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra s) := by
      rw [hι, smul_smul, inv_mul_cancel₀ hcne, one_smul]
    calc b.ExteriorAlgebra (insert i s) * b.ExteriorAlgebra t
        = ((((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ •
            (ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra s)) * b.ExteriorAlgebra t := by
          rw [hB]
      _ = (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ •
            (ExteriorAlgebra.ι ℂ (b i) * (b.ExteriorAlgebra s * b.ExteriorAlgebra t)) := by
          rw [smul_mul_assoc, mul_assoc]
      _ = (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ •
            (ExteriorAlgebra.ι ℂ (b i) *
              (((oddMonomialSign d s t : ℤ) : ℂ) • b.ExteriorAlgebra (s ∪ t))) := by
          rw [ih hst]
      _ = ((((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ *
            ((oddMonomialSign d s t : ℤ) : ℂ)) •
            (ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra (s ∪ t)) := by
          rw [mul_smul_comm, smul_smul]
      _ = ((((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ *
            ((oddMonomialSign d s t : ℤ) : ℂ) *
            (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i (s ∪ t)) : ℤˣ) : ℤ) : ℂ)) •
            b.ExteriorAlgebra (insert i (s ∪ t)) := by
          rw [hsign2, smul_smul]
      _ = ((oddMonomialSign d (insert i s) t : ℤ) : ℂ) •
            b.ExteriorAlgebra ((insert i s) ∪ t) := by
          rw [hscalar]
          have hunion : insert i (s ∪ t) = (insert i s) ∪ t := by
            ext a
            simp only [Finset.mem_insert, Finset.mem_union, or_assoc]
          rw [hunion]

/-- The product of two odd tensor basis elements at disjoint index sets is the odd monomial
sign times the basis element at the union. -/
theorem chartTensorBasis_odd_mul {s t : Finset OddIdx[d]} (h : Disjoint s t) :
    BBase[d] ((0 : EvenIdx[d] →₀ ℕ), s) * BBase[d] ((0 : EvenIdx[d] →₀ ℕ), t) =
      ((oddMonomialSign d s t : ℤ) : ℂ) • BBase[d] ((0 : EvenIdx[d] →₀ ℕ), s ∪ t) := by
  classical
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply, chartMvBasis_zero]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [chartExtBasis_mul_of_disjoint h, TensorProduct.tmul_smul, chartTensorBasis_one_tmul]

/-- An even tensor basis element commutes past an odd tensor basis element. -/
theorem chartTensorBasis_even_odd_mul (p : EvenIdx[d] →₀ ℕ) (t : Finset OddIdx[d]) :
    BBase[d] (p, ∅) * BBase[d] ((0 : EvenIdx[d] →₀ ℕ), t) = BBase[d] (p, t) := by
  classical
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply,
    chartExtBasis_empty (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])),
    chartMvBasis_zero]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- An odd tensor basis element commutes past an even tensor basis element. -/
theorem chartTensorBasis_odd_even_mul (p : EvenIdx[d] →₀ ℕ) (s : Finset OddIdx[d]) :
    BBase[d] ((0 : EvenIdx[d] →₀ ℕ), s) * BBase[d] (p, ∅) = BBase[d] (p, s) := by
  classical
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply,
    chartExtBasis_empty (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])),
    chartMvBasis_zero]
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The product of two tensor basis elements with disjoint odd index sets is the odd monomial
sign times the basis element at the sum of the even exponents and the union of the odd index
sets. -/
theorem chartTensorBasis_mul_of_disjoint {p q : EvenIdx[d] →₀ ℕ} {s t : Finset OddIdx[d]}
    (h : Disjoint s t) :
    BBase[d] (p, s) * BBase[d] (q, t) =
      ((oddMonomialSign d s t : ℤ) : ℂ) • BBase[d] (p + q, s ∪ t) := by
  classical
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply, Algebra.TensorProduct.tmul_mul_tmul, chartMvBasis_mul,
    chartExtBasis_mul_of_disjoint h, TensorProduct.tmul_smul]

/-- A complex-cast integer scalar on the bulk algebra is the integer scalar. -/
theorem chartZsmul_cast (n : ℤ) (x : MvPolynomial EvenIdx[d] ℂ ⊗[ℂ]
    ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) :
    ((n : ℂ)) • x = n • x := Int.cast_smul_eq_zsmul (R := ℂ) n x

/-- The value of the split even exponent at an even index is the exponent at the
corresponding label. -/
theorem chartEvenExp_apply {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) (a : EvenIdx[d]) :
    chartEvenExp d e m a = m (e.symm a.val) := by
  show (Finsupp.domCongr e m).subtypeDomain _ a = m (e.symm a.val)
  rw [Finsupp.subtypeDomain_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- The value of the split odd exponent at an odd index is the exponent at the
corresponding label. -/
theorem chartOddExp_apply {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) (a : OddIdx[d]) :
    chartOddExp d e m a = m (e.symm a.val) := by
  show (Finsupp.domCongr e m).subtypeDomain _ a = m (e.symm a.val)
  rw [Finsupp.subtypeDomain_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- Membership in the odd index set of the monomial is positivity of the exponent at the
corresponding label. -/
theorem chartOddFinset_mem {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) (a : OddIdx[d]) :
    a ∈ chartOddFinset d e m ↔ m (e.symm a.val) ≠ 0 := by
  show a ∈ (chartOddExp d e m).support ↔ m (e.symm a.val) ≠ 0
  rw [Finsupp.mem_support_iff, chartOddExp_apply]

/-- A finite sum of finitely supported functions, evaluated pointwise. -/
theorem chartFinsetSum_apply_finsupp {α β : Type} [DecidableEq α] {M : Type}
    [AddCommMonoid M] (s : Finset α) (f : α → β →₀ M) (j : β) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finsupp.add_apply, ih, Finset.sum_insert has]

/-- The sum of the singles over the sorted support of a monomial is the monomial. -/
theorem chartSupportSumSingle {α : Type} [DecidableEq α] (m : α →₀ ℕ) :
    m.support.sum (fun a => Finsupp.single a (m a)) = m := by
  classical
  ext j
  rw [chartFinsetSum_apply_finsupp]
  by_cases hj : j ∈ m.support
  · rw [Finset.sum_eq_single j (fun a _ haj => Finsupp.single_eq_of_ne' haj) (fun hj' => absurd hj hj'),
      Finsupp.single_eq_same]
  · have hj0 : m j = 0 := by
      by_contra h'
      exact hj (Finsupp.mem_support_iff.mpr h')
    rw [hj0]
    refine Finset.sum_eq_zero fun a ha => ?_
    have haj : a ≠ j := fun h => hj (h ▸ ha)
    rw [Finsupp.single_eq_of_ne' haj]

/-- A sum over a sorted list is a sum over the underlying finset. -/
theorem chartListSumMapSort {α : Type} [LinearOrder α] {M : Type} [AddCommMonoid M]
    (s : Finset α) (g : α → M) :
    ((s.sort (· ≤ ·)).map g).sum = ∑ a ∈ s, g a := by
  classical
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- The sum of the singles over the sorted support of a monomial is the monomial. -/
theorem chartListSupportSumSingle {α : Type} [LinearOrder α] (m : α →₀ ℕ) :
    ((m.support.sort (· ≤ ·)).map fun a => Finsupp.single a (m a)).sum = m := by
  rw [chartListSumMapSort, chartSupportSumSingle]

/-- A product of tensored-in units is a tensored-in product. -/
theorem chartProd_tmul (l : List (ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))) :
    (l.map fun x => (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] x).prod =
      (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] l.prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, List.prod_nil,
      ← Algebra.TensorProduct.includeLeftRingHom_apply]; exact map_one Algebra.TensorProduct.includeLeftRingHom
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- A product of even tensor basis elements is the basis element at the sum of the
even exponents. -/
theorem chartTensorBasis_even_prod (l : List (EvenIdx[d] →₀ ℕ)) :
    (l.map fun p => BBase[d] (p, (∅ : Finset OddIdx[d]))).prod = BBase[d] (l.sum, ∅) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.sum_nil]
    exact chartTensorBasis_even_zero.symm
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons, ih, chartTensorBasis_even_mul]

/-- A product of odd tensor basis elements over a sorted list of singletons is the basis
element at the union. -/
theorem chartTensorBasis_odd_prod (s : Finset OddIdx[d]) :
    ((s.sort (· ≤ ·)).map fun a => BBase[d] ((0 : EvenIdx[d] →₀ ℕ), {a})).prod =
      BBase[d] ((0 : EvenIdx[d] →₀ ℕ), s) := by
  classical
  have key : ∀ a, BBase[d] ((0 : EvenIdx[d] →₀ ℕ), {a}) =
      (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        (ExteriorAlgebra.ι ℂ
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) a)) := by
    intro a
    rw [← chartTensorBasis_one_tmul, chartExtBasis_singleton]
  have hm : (s.sort (· ≤ ·)).map (fun a => (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) a)) =
      List.map (fun x => (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] x)
        (List.map (fun a => ExteriorAlgebra.ι ℂ
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) a)) (s.sort (· ≤ ·))) := by
    rw [List.map_map]
    rfl
  rw [List.map_congr_left (fun a _ => key a), hm, chartProd_tmul,
    ← chartExtBasis_sort_prod (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) s,
    chartTensorBasis_one_tmul]

/-- The exponent of a monomial with odd exponents at most one splits into the even part and
one letter per odd coordinate. -/
theorem chartAddSingle_split {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) (hm : ∀ j, Odd (d (e j)) → m j ≤ 1) :
    m = (chartEvenExp d e m).sum (fun n k => Finsupp.single (e.symm n.val) k) +
      ∑ n ∈ chartOddFinset d e m, Finsupp.single (e.symm n.val) 1 := by
  classical
  ext j
  rw [Finsupp.add_apply, Finsupp.sum_apply]
  by_cases hpar : Odd (d (e j))
  · have heven0 : (chartEvenExp d e m).sum
        (fun n k => (Finsupp.single (e.symm n.val) k) j) = 0 := by
      show (chartEvenExp d e m).support.sum
          (fun a => Finsupp.single (e.symm a.val) (chartEvenExp d e m a) j) = 0
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h : e.symm a.val = j
      · have h1 : e j = a.val := by rw [← h, Equiv.apply_symm_apply]
        have heven : Even (d (e j)) := by rw [h1]; exact a.2
        exact absurd heven (Nat.not_even_iff_odd.mpr hpar)
      · rw [Finsupp.single_eq_of_ne' h]
    rw [heven0, zero_add, chartFinsetSum_apply_finsupp]
    by_cases hmj : m j = 0
    · have h0 : (∑ n ∈ chartOddFinset d e m, (Finsupp.single (e.symm n.val) 1) j) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        by_cases h : e.symm a.val = j
        · have ha' : m (e.symm a.val) ≠ 0 := (chartOddFinset_mem d e m a).mp ha
          rw [h] at ha'
          exact absurd hmj ha'
        · rw [Finsupp.single_eq_of_ne' h]
      rw [hmj, h0]
    · have hmj1 : m j = 1 :=
        le_antisymm (hm j hpar) (Nat.one_le_iff_ne_zero.mpr hmj)
      have h1 : (∑ n ∈ chartOddFinset d e m, (Finsupp.single (e.symm n.val) 1) j) = 1 := by
        rw [Finset.sum_eq_single (⟨e j, hpar⟩ : OddIdx[d])]
        · simp [Equiv.symm_apply_apply]
        · intro a _ hane
          by_cases h : e.symm a.val = j
          · have hval : a.val = e j := by
              have := congrArg e h
              simpa using this
            exact absurd (Subtype.ext hval) hane
          · rw [Finsupp.single_eq_of_ne' h]
        · intro hno
          have hmem : ⟨e j, hpar⟩ ∈ chartOddFinset d e m := by
            rw [chartOddFinset_mem]
            simp only [Equiv.symm_apply_apply]
            exact hmj
          exact absurd hmem hno
      rw [hmj1, h1]
  · have hodd0 : (∑ n ∈ chartOddFinset d e m, (Finsupp.single (e.symm n.val) 1) j) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h : e.symm a.val = j
      · have h2 : a.val = e j := by rw [← h, Equiv.apply_symm_apply]
        have hodd : Odd (d (e j)) := by rw [← h2]; exact a.2
        exact absurd hodd hpar
      · rw [Finsupp.single_eq_of_ne' h]
    rw [chartFinsetSum_apply_finsupp, hodd0, add_zero]
    by_cases hmj : m j = 0
    · have h0 : (chartEvenExp d e m).sum
          (fun n k => (Finsupp.single (e.symm n.val) k) j) = 0 := by
        show (chartEvenExp d e m).support.sum
            (fun a => Finsupp.single (e.symm a.val) (chartEvenExp d e m a) j) = 0
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [chartEvenExp_apply]
        by_cases h : e.symm a.val = j
        · rw [h, hmj, Finsupp.single_zero, Finsupp.zero_apply]
        · rw [Finsupp.single_eq_of_ne' h]
      rw [hmj, h0]
    · have hEven : Even (d (e j)) := Nat.not_odd_iff_even.mp hpar
      have ha₀mem : (⟨e j, hEven⟩ : EvenIdx[d]) ∈ (chartEvenExp d e m).support := by
        rw [Finsupp.mem_support_iff, chartEvenExp_apply]
        simp only [Equiv.symm_apply_apply]
        exact hmj
      have hane0 : ∀ a ∈ (chartEvenExp d e m).support, a ≠ ⟨e j, hEven⟩ →
          Finsupp.single (e.symm a.val) (chartEvenExp d e m a) j = 0 := by
        intro a _ hane
        by_cases h : e.symm a.val = j
        · have h3 : a.val = e j := by rw [← h, Equiv.apply_symm_apply]
          exact absurd (Subtype.ext h3) hane
        · rw [Finsupp.single_eq_of_ne' h]
      show m j = (chartEvenExp d e m).support.sum
          (fun a => Finsupp.single (e.symm a.val) (chartEvenExp d e m a) j)
      rw [Finset.sum_eq_single ⟨e j, hEven⟩ hane0 (fun hno => absurd ha₀mem hno)]
      rw [chartEvenExp_apply]
      simp only [Equiv.symm_apply_apply, Finsupp.single_eq_same]

/-- The even exponent function splits the exponent of a sum. -/
theorem chartEvenExp_add {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m₁ m₂ : Lex (Fin N × ℕ) →₀ ℕ) :
    chartEvenExp d e (m₁ + m₂) = chartEvenExp d e m₁ + chartEvenExp d e m₂ := by
  ext a
  simp [chartEvenExp]

/-- The odd exponent function splits the exponent of a sum. -/
theorem chartOddExp_add {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m₁ m₂ : Lex (Fin N × ℕ) →₀ ℕ) :
    chartOddExp d e (m₁ + m₂) = chartOddExp d e m₁ + chartOddExp d e m₂ := by
  ext a
  simp [chartOddExp]

/-- The split bulk data of a sum is the sum of the split bulk data. -/
theorem chartNuC_add {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m₁ m₂ : Lex (Fin N × ℕ) →₀ ℕ) :
    chartNuC d e (m₁ + m₂) = chartNuC d e m₁ + chartNuC d e m₂ := by
  refine Prod.ext ?_ ?_ <;> simp [chartNuC, chartEvenExp_add, chartOddExp_add]

/-- The chart bulk monomial reindexed along `e` recovers the exponent of `m` from its split
data. -/
theorem chartBulkToM_chartNuC {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) :
    chartBulkToM e (chartNuC d e m) = m := by
  classical
  ext j
  rw [chartBulkToM_apply]
  by_cases hEven : Even (d (e j))
  · rw [chartBulkExponent_apply_of_even _ hEven]
    show (chartEvenExp d e m) ⟨e j, hEven⟩ = m j
    simp [chartEvenExp, Equiv.symm_apply_apply]
  · rw [chartBulkExponent_apply_of_not_even _ hEven]
    show (chartOddExp d e m) ⟨e j, Nat.not_even_iff_odd.mp hEven⟩ = m j
    simp [chartOddExp, Equiv.symm_apply_apply]


local notation "J" => Lex (Fin N × ℕ)
local notation "bulk[" m "]" =>
  ((Finset.sort (Finsupp.support m) (· ≤ ·)).map fun j => BBase[d] gen[d,e,j] ^ (m j)).prod
local notation "raw[" k "," q "," m "]" =>
  ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] bulk[m])

/-- The odd exponent part of a good monomial is at most one. -/
theorem chartOddExp_le_one {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (hθ : ∀ j, Odd (θ j) ↔ Odd (d (e j)))
    (m : Lex (Fin N × ℕ) →₀ ℕ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    ∀ a, chartOddExp d e m a ≤ 1 := by
  intro a
  rw [chartOddExp_apply]
  apply hm
  rw [hθ, Equiv.apply_symm_apply]
  exact a.2

/-- The split bulk map `chartNuC` is a left inverse of `chartBulkToM`. -/
theorem chartNuC_chartBulkToM {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (b : CBulk[d]) :
    chartNuC d e (chartBulkToM e b) = b := by
  unfold chartNuC
  refine Prod.ext ?_ ?_
  · ext a
    rw [chartEvenExp_apply, chartBulkToM_apply, Equiv.apply_symm_apply,
      chartBulkExponent_apply_of_even b a.2]
  · ext a
    rw [chartOddExp_apply, chartBulkToM_apply, Equiv.apply_symm_apply,
      chartBulkExponent_apply_of_not_even b (Nat.not_even_iff_odd.mpr a.2)]

open scoped Classical in
/-- The Koszul sorting sign of a bulk monomial for good monomials, and `1` otherwise. -/
noncomputable def chartEps {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (m : Lex (Fin N × ℕ) →₀ ℕ) : ℂ :=
  if ∀ j, Odd (θ j) → m j ≤ 1 then chartEpsilon d e θ m else 1

theorem chartEps_of_good {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (m : Lex (Fin N × ℕ) →₀ ℕ)
    (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    chartEps d e θ m = chartEpsilon d e θ m := by
  unfold chartEps
  rw [if_pos hm]

theorem chartEpsilon_sq {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (m : Lex (Fin N × ℕ) →₀ ℕ) :
    chartEpsilon d e θ m * chartEpsilon d e θ m = 1 := by
  unfold chartEpsilon
  rw [bulkKoszulSign_pow_eq]
  push_cast
  rw [← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

theorem chartEpsilon_ne_zero {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (m : Lex (Fin N × ℕ) →₀ ℕ) :
    chartEpsilon d e θ m ≠ 0 := by
  intro h
  have hsq := chartEpsilon_sq d e θ m
  rw [h, zero_mul] at hsq
  exact zero_ne_one hsq

theorem chartOddExp_zero {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos) :
    chartOddExp d e (0 : Lex (Fin N × ℕ) →₀ ℕ) = 0 := by
  ext a
  rw [chartOddExp_apply]
  simp

theorem chartOddFinset_zero {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos) :
    chartOddFinset d e (0 : Lex (Fin N × ℕ) →₀ ℕ) = ∅ := by
  unfold chartOddFinset
  rw [chartOddExp_zero]
  simp

theorem chartOddWord_zero {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos) :
    chartOddWord d e (0 : Lex (Fin N × ℕ) →₀ ℕ) = [] := by
  unfold chartOddWord
  rw [chartOddFinset_zero]
  simp

theorem chartEpsilon_zero {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) :
    chartEpsilon d e θ (0 : Lex (Fin N × ℕ) →₀ ℕ) = 1 := by
  unfold chartEpsilon
  rw [chartOddWord_zero]
  exact_mod_cast bulkKoszulSign_empty θ ([] : List (Lex (Fin N × ℕ))).get

theorem chartEps_zero {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) :
    chartEps d e θ (0 : Lex (Fin N × ℕ) →₀ ℕ) = 1 := by
  rw [chartEps_of_good]
  · exact chartEpsilon_zero d e θ
  · intro j hj
    simp

theorem chartEps_ne_zero {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (m : Lex (Fin N × ℕ) →₀ ℕ) :
    chartEps d e θ m ≠ 0 := by
  unfold chartEps
  split_ifs with hm
  · exact chartEpsilon_ne_zero d e θ m
  · exact one_ne_zero

theorem chartGen_eq_even {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (j : Lex (Fin N × ℕ)) (h : Even (d (e j))) :
    gen[d,e,j] = (Finsupp.single (⟨e j, h⟩ : EvenIdx[d]) 1, (∅ : Finset OddIdx[d])) := by
  rw [dif_pos h]

theorem chartGen_eq_odd {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (j : Lex (Fin N × ℕ)) (h : ¬ Even (d (e j))) :
    gen[d,e,j] =
      ((0 : EvenIdx[d] →₀ ℕ), ({⟨e j, Nat.not_even_iff_odd.mp h⟩} : Finset OddIdx[d])) := by
  rw [dif_neg h]

theorem chartGen_even_symm {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (a : EvenIdx[d]) :
    gen[d,e,e.symm a.val] = (Finsupp.single a 1, (∅ : Finset OddIdx[d])) := by
  have h : Even (d (e (e.symm a.val))) := by
    rw [Equiv.apply_symm_apply]
    exact a.2
  rw [chartGen_eq_even d e (e.symm a.val) h]
  have hval : (⟨e (e.symm a.val), h⟩ : EvenIdx[d]) = a :=
    Subtype.ext (Equiv.apply_symm_apply e a.val)
  rw [hval]

theorem chartGen_odd_symm {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (n : OddIdx[d]) :
    gen[d,e,e.symm n.val] =
      ((0 : EvenIdx[d] →₀ ℕ), ({n} : Finset OddIdx[d])) := by
  have h : ¬ Even (d (e (e.symm n.val))) := by
    rw [Equiv.apply_symm_apply]
    exact Nat.not_even_iff_odd.mpr n.2
  rw [chartGen_eq_odd d e (e.symm n.val) h]
  have hval : (⟨e (e.symm n.val), Nat.not_even_iff_odd.mp h⟩ : OddIdx[d]) = n :=
    Subtype.ext (Equiv.apply_symm_apply e n.val)
  rw [hval]

theorem chartBBase_odd_singleton (n : OddIdx[d]) :
    BBase[d] ((0 : EvenIdx[d] →₀ ℕ), ({n} : Finset OddIdx[d])) =
      (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        (ExteriorAlgebra.ι ℂ
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n)) := by
  rw [← chartTensorBasis_one_tmul (d := d) ({n} : Finset OddIdx[d])]
  rw [chartExtBasis_singleton (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n]

theorem chartBBase_odd_mul_swap (n m : OddIdx[d]) :
    BBase[d] ((0 : EvenIdx[d] →₀ ℕ), ({n} : Finset OddIdx[d])) *
        BBase[d] ((0 : EvenIdx[d] →₀ ℕ), ({m} : Finset OddIdx[d])) =
      (-1 : ℂ) • (BBase[d] ((0 : EvenIdx[d] →₀ ℕ), ({m} : Finset OddIdx[d])) *
        BBase[d] ((0 : EvenIdx[d] →₀ ℕ), ({n} : Finset OddIdx[d]))) := by
  have hswap := ExteriorAlgebra.ι_add_mul_swap (R := ℂ)
    ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n)
    ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) m)
  have hneg : ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n) *
      ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) m) =
      -(ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) m) *
        ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n)) :=
    eq_neg_of_add_eq_zero_left hswap
  simp only [chartBBase_odd_singleton n, chartBBase_odd_singleton m,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  calc (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        ((ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n)) *
          (ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) m))) =
      (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        (-((ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) m)) *
          (ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n)))) := by
        rw [hneg]
    _ = -((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        ((ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) m)) *
          (ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n)))) := by
        rw [TensorProduct.tmul_neg]
    _ = (-1 : ℂ) • ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        ((ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) m)) *
          (ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) n)))) := by
        exact (neg_one_smul ℂ _).symm

theorem chartGenBasis_mul_swap {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (hθ : ∀ j, Odd (θ j) ↔ Odd (d (e j)))
    (a b : Lex (Fin N × ℕ)) :
    BBase[d] gen[d,e,a] * BBase[d] gen[d,e,b] =
      (if Odd (θ a) ∧ Odd (θ b) then (-1 : ℂ) else 1) •
        (BBase[d] gen[d,e,b] * BBase[d] gen[d,e,a]) := by
  by_cases ha : Odd (θ a) <;> by_cases hb : Odd (θ b)
  · have hda : Odd (d (e a)) := (hθ a).mp ha
    have hdb : Odd (d (e b)) := (hθ b).mp hb
    rw [if_pos ⟨ha, hb⟩, chartGen_eq_odd d e a (Nat.not_even_iff_odd.mpr hda),
      chartGen_eq_odd d e b (Nat.not_even_iff_odd.mpr hdb)]
    simpa using chartBBase_odd_mul_swap (d := d) (⟨e a, hda⟩ : OddIdx[d])
      (⟨e b, hdb⟩ : OddIdx[d])
  · have hda : Odd (d (e a)) := (hθ a).mp ha
    have hevenb : Even (d (e b)) := by
      by_contra h
      exact hb ((hθ b).mpr (Nat.not_even_iff_odd.mp h))
    rw [if_neg (fun h => hb h.2), one_smul,
      chartGen_eq_odd d e a (Nat.not_even_iff_odd.mpr hda),
      chartGen_eq_even d e b hevenb]
    rw [chartTensorBasis_odd_even_mul, chartTensorBasis_even_odd_mul]
  · have hevena : Even (d (e a)) := by
      by_contra h
      exact ha ((hθ a).mpr (Nat.not_even_iff_odd.mp h))
    have hdb : Odd (d (e b)) := (hθ b).mp hb
    rw [if_neg (fun h => ha h.1), one_smul,
      chartGen_eq_even d e a hevena,
      chartGen_eq_odd d e b (Nat.not_even_iff_odd.mpr hdb)]
    rw [chartTensorBasis_even_odd_mul, chartTensorBasis_odd_even_mul]
  · have hevena : Even (d (e a)) := by
      by_contra h
      exact ha ((hθ a).mpr (Nat.not_even_iff_odd.mp h))
    have hevenb : Even (d (e b)) := by
      by_contra h
      exact hb ((hθ b).mpr (Nat.not_even_iff_odd.mp h))
    rw [if_neg (fun h => ha h.1), one_smul,
      chartGen_eq_even d e a hevena, chartGen_eq_even d e b hevenb]
    rw [chartTensorBasis_even_mul, chartTensorBasis_even_mul]
    exact congrArg (fun z => BBase[d] (z, (∅ : Finset OddIdx[d])))
      (add_comm (Finsupp.single (⟨e a, hevena⟩ : EvenIdx[d]) 1)
        (Finsupp.single (⟨e b, hevenb⟩ : EvenIdx[d]) 1))

theorem chartGenBasis_mul_swap_zsmul {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (hθ : ∀ j, Odd (θ j) ↔ Odd (d (e j)))
    (a b : Lex (Fin N × ℕ)) :
    BBase[d] gen[d,e,a] * BBase[d] gen[d,e,b] =
      (if Odd (θ a) ∧ Odd (θ b) then (-1 : ℤ) else 1) •
        (BBase[d] gen[d,e,b] * BBase[d] gen[d,e,a]) := by
  rw [chartGenBasis_mul_swap d e θ hθ a b]
  by_cases h : Odd (θ a) ∧ Odd (θ b)
  · simp only [if_pos h]
    simpa using (chartZsmul_cast (-1) (BBase[d] gen[d,e,b] * BBase[d] gen[d,e,a]))
  · simp only [if_neg h]
    simpa using (chartZsmul_cast (1 : ℤ) (BBase[d] gen[d,e,b] * BBase[d] gen[d,e,a]))

theorem chartBBase_gen_even_pow {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (a : EvenIdx[d]) (k : ℕ) :
    BBase[d] (Finsupp.single a 1, (∅ : Finset OddIdx[d])) ^ k =
      BBase[d] (Finsupp.single a k, (∅ : Finset OddIdx[d])) := by
  induction k with
  | zero =>
      rw [pow_zero, Finsupp.single_zero, chartTensorBasis_even_zero]
  | succ k ih =>
      rw [pow_succ, ih, chartTensorBasis_even_mul, Finsupp.single_add]

theorem chartBulkWord_factor {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) :
    (List.map (fun a => BBase[d] gen[d,e,e.symm a.val] ^ chartEvenExp d e m a)
        ((chartEvenExp d e m).support.sort (· ≤ ·))).prod *
      (List.map (fun a => BBase[d] gen[d,e,e.symm a.val])
        ((chartOddFinset d e m).sort (· ≤ ·))).prod =
      BBase[d] (chartEvenExp d e m, chartOddFinset d e m) := by
  classical
  have heven : (List.map (fun a => BBase[d] gen[d,e,e.symm a.val] ^ chartEvenExp d e m a)
        ((chartEvenExp d e m).support.sort (· ≤ ·))).prod =
      BBase[d] (chartEvenExp d e m, (∅ : Finset OddIdx[d])) := by
    have hmap : List.map (fun a => BBase[d] gen[d,e,e.symm a.val] ^ chartEvenExp d e m a)
          ((chartEvenExp d e m).support.sort (· ≤ ·)) =
        List.map (fun p => BBase[d] (p, (∅ : Finset OddIdx[d])))
          (List.map (fun a => Finsupp.single a (chartEvenExp d e m a))
            ((chartEvenExp d e m).support.sort (· ≤ ·))) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply]
      rw [chartGen_even_symm d e a]
      exact chartBBase_gen_even_pow d e a (chartEvenExp d e m a)
    rw [hmap, chartTensorBasis_even_prod]
    rw [chartListSupportSumSingle (chartEvenExp d e m)]
  have hodd : (List.map (fun a => BBase[d] gen[d,e,e.symm a.val])
        ((chartOddFinset d e m).sort (· ≤ ·))).prod =
      BBase[d] ((0 : EvenIdx[d] →₀ ℕ), chartOddFinset d e m) := by
    have hmap : List.map (fun a => BBase[d] gen[d,e,e.symm a.val])
          ((chartOddFinset d e m).sort (· ≤ ·)) =
        List.map (fun a => BBase[d] ((0 : EvenIdx[d] →₀ ℕ), ({a} : Finset OddIdx[d])))
          ((chartOddFinset d e m).sort (· ≤ ·)) := by
      apply List.map_congr_left
      intro a ha
      rw [chartGen_odd_symm d e a]
    rw [hmap, chartTensorBasis_odd_prod]
  rw [heven, hodd, chartTensorBasis_even_odd_mul]

theorem chartBulk_eq_superMonomial {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) :
    ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
        fun j => BBase[d] gen[d,e,j] ^ (m j)).prod =
      superMonomial (fun j => BBase[d] gen[d,e,j]) m := by
  classical
  let x : Lex (Fin N × ℕ) → NatBulkSuperPolynomialAlgebra ℂ d := fun j => BBase[d] gen[d,e,j]
  let L : List (Lex (Fin N × ℕ)) :=
    (m.support.sort (· ≤ ·)).flatMap fun a => List.replicate (m a) a
  have hLpair : L.Pairwise (· ≤ ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    refine (Finset.pairwise_sort _ (· ≤ ·)).imp fun {a b} hab p hp q hq => ?_
    rw [List.eq_of_mem_replicate hp, List.eq_of_mem_replicate hq]
    exact hab
  have hLmult : (L : Multiset (Lex (Fin N × ℕ))) = m.toMultiset := by
    have h1 := Multiset.coe_bind (m.support.sort (· ≤ ·))
      (fun a => List.replicate (m a) a)
    rw [← h1, Finset.sort_eq]
    simp_rw [Multiset.coe_replicate]
    rw [Finsupp.toMultiset_apply]
    have step : (m.support.val.map fun a => (m a) • ({a} : Multiset (Lex (Fin N × ℕ)))).sum
        = m.sum fun a n => n • ({a} : Multiset (Lex (Fin N × ℕ))) := rfl
    have step2 : m.support.val.bind (fun a => Multiset.replicate (m a) a)
        = (m.support.val.map fun a => Multiset.replicate (m a) a).sum := rfl
    have hss : (m.support.val.map fun a => Multiset.replicate (m a) a)
        = m.support.val.map fun a => (m a) • ({a} : Multiset (Lex (Fin N × ℕ))) := by
      congr 1
      funext a
      exact (Multiset.nsmul_singleton a (m a)).symm
    rw [step2, hss, step]
  have hsort : m.toMultiset.sort (· ≤ ·) = L :=
    ((Multiset.eq_sort_iff (· ≤ ·)).mpr ⟨hLpair, hLmult⟩).symm
  have hrepl : ∀ (l : List (Lex (Fin N × ℕ))),
      ((l.flatMap fun a => List.replicate (m a) a).map x).prod =
        (l.map fun a => x a ^ (m a)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, List.map_cons, List.prod_cons, ih]
  rw [superMonomial_def, hsort]
  have h := hrepl (m.support.sort (· ≤ ·))
  dsimp only [x, L] at h ⊢
  exact h.symm

theorem chartBulk_eq_eps_smul_basis {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ)
    (hθ : ∀ j, Odd (θ j) ↔ Odd (d (e j)))
    (m : Lex (Fin N × ℕ) →₀ ℕ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
        fun j => BBase[d] gen[d,e,j] ^ (m j)).prod =
      chartEps d e θ m • BBase[d] (chartEvenExp d e m, chartOddFinset d e m) := by
  classical
  have hsplit := chartAddSingle_split d e m (fun j hj => hm j ((hθ j).mpr hj))
  let f : Lex (Fin N × ℕ) → NatBulkSuperPolynomialAlgebra ℂ d :=
    fun j => BBase[d] gen[d,e,j]
  have hw : ∀ n : Pos, Odd (θ (e.symm n)) ↔ Odd (d n) := by
    intro n
    rw [hθ]
    simp
  have hf : ∀ a b, f a * f b =
      (if Odd (θ a) ∧ Odd (θ b) then (-1 : ℤ) else 1) • (f b * f a) :=
    fun a b => chartGenBasis_mul_swap_zsmul d e θ hθ a b
  have hword := bulkWord_eq_koszulSign_smul_sorted e.symm θ hw f hf
    (chartEvenExp d e m, chartOddFinset d e m) m hsplit
  have hfactor := chartBulkWord_factor d e m
  rw [hfactor] at hword
  have hcast : BBase[d] (chartEvenExp d e m, chartOddFinset d e m) =
      chartEpsilon d e θ m •
        ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
          fun j => BBase[d] gen[d,e,j] ^ (m j)).prod := by
    rw [hword]
    unfold chartEpsilon chartOddWord
    let ℓ := (((chartOddFinset d e m).sort (· ≤ ·)).map fun n => e.symm n.val).get
    exact (chartZsmul_cast (bulkKoszulSign θ ℓ)
      ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
        fun j => BBase[d] gen[d,e,j] ^ (m j)).prod).symm
  rw [chartEps_of_good d e θ m hm]
  calc ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
          fun j => BBase[d] gen[d,e,j] ^ (m j)).prod
      = (1 : ℂ) • ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
          fun j => BBase[d] gen[d,e,j] ^ (m j)).prod := (one_smul _ _).symm
    _ = (chartEpsilon d e θ m * chartEpsilon d e θ m) •
          ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
            fun j => BBase[d] gen[d,e,j] ^ (m j)).prod := by
        rw [chartEpsilon_sq d e θ m]
    _ = chartEpsilon d e θ m • (chartEpsilon d e θ m •
          ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
            fun j => BBase[d] gen[d,e,j] ^ (m j)).prod) := by rw [mul_smul]
    _ = chartEpsilon d e θ m • BBase[d] (chartEvenExp d e m, chartOddFinset d e m) := by
        rw [← hcast]

theorem chartOddFinset_union {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m₁ m₂ : Lex (Fin N × ℕ) →₀ ℕ) :
    chartOddFinset d e (m₁ + m₂) = chartOddFinset d e m₁ ∪ chartOddFinset d e m₂ := by
  ext a
  simp only [Finset.mem_union, chartOddFinset, Finsupp.mem_support_iff, chartOddExp_add,
    Finsupp.add_apply]
  constructor
  · intro h
    by_cases h1 : chartOddExp d e m₁ a = 0
    · right
      intro h2
      exact h (by rw [h1, h2, add_zero])
    · exact Or.inl h1
  · rintro (h1 | h2)
    · intro hsum
      exact h1 (by omega)
    · intro hsum
      exact h2 (by omega)

theorem chartOddFinset_disjoint {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ) (hθ : ∀ j, Odd (θ j) ↔ Odd (d (e j)))
    {m₁ m₂ : Lex (Fin N × ℕ) →₀ ℕ}
    (h₁ : ∀ j, Odd (θ j) → m₁ j ≤ 1) (h₂ : ∀ j, Odd (θ j) → m₂ j ≤ 1)
    (h₁₂ : ∀ j, Odd (θ j) → (m₁ + m₂) j ≤ 1) :
    Disjoint (chartOddFinset d e m₁) (chartOddFinset d e m₂) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  have hne1 : chartOddExp d e m₁ a ≠ 0 := by
    rw [chartOddExp_apply]
    exact (chartOddFinset_mem d e m₁ a).mp ha1
  have hne2 : chartOddExp d e m₂ a ≠ 0 := by
    rw [chartOddExp_apply]
    exact (chartOddFinset_mem d e m₂ a).mp ha2
  have hpos1 : 0 < chartOddExp d e m₁ a := Nat.pos_of_ne_zero hne1
  have hpos2 : 0 < chartOddExp d e m₂ a := Nat.pos_of_ne_zero hne2
  have hsum : chartOddExp d e (m₁ + m₂) a =
      chartOddExp d e m₁ a + chartOddExp d e m₂ a := by
    rw [chartOddExp_add, Finsupp.add_apply]
  have hle := chartOddExp_le_one d e θ hθ (m₁ + m₂) h₁₂ a
  rw [hsum] at hle
  omega

theorem chartBBase_repr_self_smul (p : EvenIdx[d] →₀ ℕ) (s : Finset OddIdx[d]) (c : ℂ) :
    (BBase[d]).repr (c • BBase[d] (p, s)) (p, s) = c := by
  rw [map_smul, Module.Basis.repr_self]
  simp

theorem chartEpsilon_mul {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (θ : Lex (Fin N × ℕ) → ℤ)
    (hθ : ∀ j, Odd (θ j) ↔ Odd (d (e j)))
    {m₁ m₂ : Lex (Fin N × ℕ) →₀ ℕ}
    (h₁ : ∀ j, Odd (θ j) → m₁ j ≤ 1) (h₂ : ∀ j, Odd (θ j) → m₂ j ≤ 1)
    (h₁₂ : ∀ j, Odd (θ j) → (m₁ + m₂) j ≤ 1) :
    chartEpsilon d e θ m₁ * chartEpsilon d e θ m₂ *
        ((oddMonomialSign d (chartOddFinset d e m₁) (chartOddFinset d e m₂) : ℤ) : ℂ) =
      ((-1 : ℂ) ^ bulkCrossExp θ m₁ m₂) * chartEpsilon d e θ (m₁ + m₂) := by
  classical
  have hdisj := chartOddFinset_disjoint d e θ hθ h₁ h₂ h₁₂
  have hunion := chartOddFinset_union d e m₁ m₂
  have hBprod : BBase[d] (chartEvenExp d e m₁, chartOddFinset d e m₁) *
      BBase[d] (chartEvenExp d e m₂, chartOddFinset d e m₂) =
      ((oddMonomialSign d (chartOddFinset d e m₁) (chartOddFinset d e m₂) : ℤ) : ℂ) •
        BBase[d] (chartEvenExp d e (m₁ + m₂), chartOddFinset d e (m₁ + m₂)) := by
    rw [chartTensorBasis_mul_of_disjoint hdisj, chartEvenExp_add, hunion]
  let f : Lex (Fin N × ℕ) → NatBulkSuperPolynomialAlgebra ℂ d :=
    fun j => BBase[d] gen[d,e,j]
  have hf : ∀ a b, f a * f b = superSwapSign θ a b • (f b * f a) := by
    intro a b
    dsimp only [f]
    rw [superSwapSign_def]
    exact chartGenBasis_mul_swap d e θ hθ a b
  have hsuper : superMonomial (fun j => BBase[d] gen[d,e,j]) m₁ *
      superMonomial (fun j => BBase[d] gen[d,e,j]) m₂ =
      ((-1 : ℂ) ^ bulkCrossExp θ m₁ m₂) •
        superMonomial (fun j => BBase[d] gen[d,e,j]) (m₁ + m₂) := by
    dsimp only [f] at hf ⊢
    exact superMonomial_mul θ f hf m₁ m₂
  let B : (m : Lex (Fin N × ℕ) →₀ ℕ) → NatBulkSuperPolynomialAlgebra ℂ d :=
    fun m => ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
      fun j => BBase[d] gen[d,e,j] ^ (m j)).prod
  have hprod_super : B m₁ * B m₂ =
      ((-1 : ℂ) ^ bulkCrossExp θ m₁ m₂) • B (m₁ + m₂) := by
    dsimp only [B]
    rw [chartBulk_eq_superMonomial d e m₁, chartBulk_eq_superMonomial d e m₂,
      chartBulk_eq_superMonomial d e (m₁ + m₂)]
    exact hsuper
  have hleft : B m₁ * B m₂ =
      (chartEpsilon d e θ m₁ * chartEpsilon d e θ m₂ *
        ((oddMonomialSign d (chartOddFinset d e m₁) (chartOddFinset d e m₂) : ℤ) : ℂ)) •
        BBase[d] (chartEvenExp d e (m₁ + m₂), chartOddFinset d e (m₁ + m₂)) := by
    dsimp only [B]
    rw [chartBulk_eq_eps_smul_basis d e θ hθ m₁ h₁,
      chartBulk_eq_eps_smul_basis d e θ hθ m₂ h₂,
      chartEps_of_good d e θ m₁ h₁, chartEps_of_good d e θ m₂ h₂,
      smul_mul_smul_comm, hBprod, smul_smul]
  have hright : B m₁ * B m₂ =
      (((-1 : ℂ) ^ bulkCrossExp θ m₁ m₂) * chartEpsilon d e θ (m₁ + m₂)) •
        BBase[d] (chartEvenExp d e (m₁ + m₂), chartOddFinset d e (m₁ + m₂)) := by
    rw [hprod_super]
    dsimp only [B]
    rw [chartBulk_eq_eps_smul_basis d e θ hθ (m₁ + m₂) h₁₂,
      chartEps_of_good d e θ (m₁ + m₂) h₁₂, smul_smul]
  have heq := hleft.symm.trans hright
  have hrepr := congrArg (fun z => (BBase[d]).repr z
      (chartEvenExp d e (m₁ + m₂), chartOddFinset d e (m₁ + m₂))) heq
  rw [chartBBase_repr_self_smul, chartBBase_repr_self_smul] at hrepr
  exact hrepr

theorem chartNuC_zero {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos) :
    chartNuC d e (0 : Lex (Fin N × ℕ) →₀ ℕ) = 0 := by
  unfold chartNuC
  refine Prod.ext ?_ ?_
  · ext a
    rw [chartEvenExp_apply]
    simp
  · ext a
    rw [chartOddExp_apply]
    simp

theorem chartNuC_eq_zero_iff {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) :
    chartNuC d e m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have h' := congrArg (chartBulkToM e) h
    simpa [chartBulkToM_chartNuC, chartBulkToM_zero] using h'
  · rintro rfl
    exact chartNuC_zero d e

theorem chartCoeffHom_smul
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ}
    {tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d}
    (i : CIdx[↥QW,d]) (a : ℂ) (y : ↥tgt.algebra) :
    chartCoeffHom tgt i (a • y) = a * chartCoeffHom tgt i y := by
  classical
  by_cases hsq : ∀ a, i.2.2 a ≤ 1
  · rw [chartCoeffHom_apply_of_le_one tgt i (a • y) hsq,
      chartCoeffHom_apply_of_le_one tgt i y hsq]
    rw [chartLaurCoeff_apply, chartLaurCoeff_apply]
    rw [map_smul (chartAlgEquiv tgt), map_smul (coneBulkCoefficient tgt i.1.2 _),
      map_smul (chartLaur.presentation.coefficient i.1.1.1 i.1.1.2)]
    rfl
  · rw [chartCoeffHom_apply_of_not_le_one tgt i (a • y) hsq,
      chartCoeffHom_apply_of_not_le_one tgt i y hsq]
    simp

open scoped Classical in
theorem chartCoeffHom_one_eq_ite
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ}
    {tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d}
    (i : CIdx[↥QW,d]) :
    chartCoeffHom tgt i (1 : ↥tgt.algebra) = if i = 0 then 1 else 0 := by
  classical
  by_cases h : i = 0
  · subst h
    rw [if_pos rfl]
    have hle : ∀ a, ((0 : CIdx[↥QW,d]).2.2) a ≤ 1 := by
      intro a
      simp
    rw [chartCoeffHom_apply_of_le_one tgt (0 : CIdx[↥QW,d]) (1 : ↥tgt.algebra) hle]
    have hAlgOne : chartAlgEquiv tgt (1 : ↥tgt.algebra) = 1 :=
      (chartAlgEquiv tgt).map_one
    rw [hAlgOne]
    change chartLaurCoeff 0 0 (coneBulkCoefficient tgt (0 : ↥QW)
      ((0 : EvenIdx[d] →₀ ℕ), (∅ : Finset OddIdx[d]))
      (1 : degreewiseBulkCoordinateCompletion tgt.quotData)) = 1
    rw [coneBulkCoefficient_one_eq_ite]
    simp [chartLaurCoeff_one]
  · rw [if_neg h]
    by_contra hne
    exact h (chartCoeffHom_one_eq_zero tgt i hne)

open scoped Classical in
/-- The coefficient function of the chart twist map at a fixed curve class, Laurent power and
bulk monomial. -/
noncomputable def chartPsiCoeff
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    {tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d}
    {N : ℕ} {e : Lex (Fin N × ℕ) ≃ Pos}
    {bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ}
    {hb0 : bound 0 0 = 0}
    {hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')}
    (θ : Lex (Fin N × ℕ) → ℤ)
    (x : ↥(chartSubalgebra tgt e bound hb0 hsup))
    (s : (Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ)) : ℂ :=
  if hq : s.1.1 ∈ QW then
    if hm : ∀ j, Odd (θ j) → s.2 j ≤ 1 then
      (chartEps d e θ s.2)⁻¹ *
        chartCoeffHom tgt ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2))
          (x : ↥tgt.algebra)
    else 0
  else 0

theorem chartPsiCoeff_apply
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    {tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d}
    {N : ℕ} {e : Lex (Fin N × ℕ) ≃ Pos}
    {bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ}
    {hb0 : bound 0 0 = 0}
    {hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')}
    (θ : Lex (Fin N × ℕ) → ℤ)
    (x : ↥(chartSubalgebra tgt e bound hb0 hsup))
    (s : (Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ))
    (hq : s.1.1 ∈ QW) (hm : ∀ j, Odd (θ j) → s.2 j ≤ 1) :
    chartPsiCoeff θ x s =
      (chartEps d e θ s.2)⁻¹ *
        chartCoeffHom tgt ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2))
          (x : ↥tgt.algebra) := by
  unfold chartPsiCoeff
  rw [dif_pos hq, dif_pos hm]

theorem chartPsiCoeff_zero_of_not_QW
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    {tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d}
    {N : ℕ} {e : Lex (Fin N × ℕ) ≃ Pos}
    {bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ}
    {hb0 : bound 0 0 = 0}
    {hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')}
    (θ : Lex (Fin N × ℕ) → ℤ)
    (x : ↥(chartSubalgebra tgt e bound hb0 hsup))
    (s : (Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ)) (hq : s.1.1 ∉ QW) :
    chartPsiCoeff θ x s = 0 := by
  unfold chartPsiCoeff
  rw [dif_neg hq]

theorem chartPsiCoeff_zero_of_not_good
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    {tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d}
    {N : ℕ} {e : Lex (Fin N × ℕ) ≃ Pos}
    {bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ}
    {hb0 : bound 0 0 = 0}
    {hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')}
    (θ : Lex (Fin N × ℕ) → ℤ)
    (x : ↥(chartSubalgebra tgt e bound hb0 hsup))
    (s : (Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ))
    (hm : ¬ ∀ j, Odd (θ j) → s.2 j ≤ 1) :
    chartPsiCoeff θ x s = 0 := by
  unfold chartPsiCoeff
  by_cases hq : s.1.1 ∈ QW
  · rw [dif_pos hq, dif_neg hm]
  · rw [dif_neg hq]

open scoped Classical in
/-- The stationary chart is a ring of signed series on the pole cone: its coefficients, up to the
sign of sorting the odd bulk variables, multiply by the signed convolution. Sorted monomials
go to single series. -/
theorem exists_chart_twistHom (θ : J → ℤ) (hθ : ∀ j, Odd (θ j) ↔ Odd (d (e j)))
    (A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)))
    (hAmem : ∀ x, x ∈ A ↔ x.1.1 ∈ QW ∧ -(bound x.1.1 x.2 : ℤ) ≤ x.1.2)
    (hA : ∀ x ∈ A, {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite) :
    ∃ (Ψ : Chart →ₐ[ℂ] TwistSeries (familyTwist θ A hA)) (ε : (J →₀ ℕ) → ℂ),
      (∀ m, ε m ≠ 0) ∧
      (∀ (x : Chart) (i : CIdx[↥QW,d]), i.1.1.1 = 0 → (∀ a, i.2.2 a ≤ 1) →
        chartCoeffHom tgt i (x : ↥tgt.algebra) =
          ε (chartBulkToM e i.2) *
            (Ψ x).coeff ((i.1.2.val, i.1.1.2), chartBulkToM e i.2)) ∧
      ∀ (x : Chart) (k : ℤ) (q : ↥QW) (m : J →₀ ℕ),
        chartAlgEquiv tgt (x : ↥tgt.algebra) =
          degreewiseCompletionCanonicalMap tgt.quotData raw[k,q,m] →
        ∀ s, (Ψ x).coeff s =
          if s = ((q.val, k), m) ∧ ∀ j, Odd (θ j) → m j ≤ 1 then 1 else 0 := by
  classical
  let ε : (J →₀ ℕ) → ℂ := fun m => chartEps d e θ m
  have hε : ∀ m, ε m ≠ 0 := fun m => chartEps_ne_zero d e θ m
  have psi_zero_not_A : ∀ (x : Chart) (s : (Λ × ℤ) × (J →₀ ℕ)),
      s ∉ A → chartPsiCoeff θ x s = 0 := by
    intro x s hsA
    by_cases hq : s.1.1 ∈ QW
    · by_cases hm : ∀ j, Odd (θ j) → s.2 j ≤ 1
      · rw [chartPsiCoeff_apply θ x s hq hm]
        have hzero : chartCoeffHom tgt
            ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2)) (x : ↥tgt.algebra) = 0 := by
          by_contra hne
          have hall := (mem_chartSubalgebra_iff tgt e bound hb0 hsup (x : ↥tgt.algebra)).mp
            x.2 _ hne
          rw [chartAllowed_mem_iff] at hall
          apply hsA
          rw [hAmem]
          refine ⟨hq, ?_⟩
          have hbound := hall.2
          simpa [chartBulkToM_chartNuC d e s.2] using hbound
        rw [hzero, mul_zero]
      · exact chartPsiCoeff_zero_of_not_good θ x s hm
    · exact chartPsiCoeff_zero_of_not_QW θ x s hq
  let Ψfun : Chart → TwistSeries (familyTwist θ A hA) := fun x =>
    { coeff := fun s => chartPsiCoeff θ x s
      coeff_eq_zero := by
        intro s hs
        by_cases hq : s.1.1 ∈ QW
        · by_cases hm : ∀ j, Odd (θ j) → s.2 j ≤ 1
          · apply psi_zero_not_A x s
            intro hsA
            apply hs
            rw [familyTwist_mem_K, familyTwist_good]
            exact ⟨hsA, hm⟩
          · exact chartPsiCoeff_zero_of_not_good θ x s hm
        · exact chartPsiCoeff_zero_of_not_QW θ x s hq }
  have psi_zero_coeff : ∀ s,
      chartPsiCoeff θ (0 : Chart) s = 0 := by
    intro s
    by_cases hq : s.1.1 ∈ QW
    · by_cases hm : ∀ j, Odd (θ j) → s.2 j ≤ 1
      · rw [chartPsiCoeff_apply θ (0 : Chart) s hq hm]
        change (chartEps d e θ s.2)⁻¹ *
          chartCoeffHom tgt ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2))
            (0 : ↥tgt.algebra) = 0
        rw [map_zero, mul_zero]
      · exact chartPsiCoeff_zero_of_not_good θ (0 : Chart) s hm
    · exact chartPsiCoeff_zero_of_not_QW θ (0 : Chart) s hq
  have psi_add_coeff : ∀ (x y : Chart) (s : (Λ × ℤ) × (J →₀ ℕ)),
      chartPsiCoeff θ (x + y) s = chartPsiCoeff θ x s + chartPsiCoeff θ y s := by
    intro x y s
    by_cases hq : s.1.1 ∈ QW
    · by_cases hm : ∀ j, Odd (θ j) → s.2 j ≤ 1
      · rw [chartPsiCoeff_apply θ (x + y) s hq hm,
          chartPsiCoeff_apply θ x s hq hm,
          chartPsiCoeff_apply θ y s hq hm]
        change (chartEps d e θ s.2)⁻¹ *
            chartCoeffHom tgt ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2))
              ((x : ↥tgt.algebra) + (y : ↥tgt.algebra)) =
          (chartEps d e θ s.2)⁻¹ *
              chartCoeffHom tgt ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2))
                (x : ↥tgt.algebra) +
            (chartEps d e θ s.2)⁻¹ *
              chartCoeffHom tgt ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2))
                (y : ↥tgt.algebra)
        rw [map_add, mul_add]
      · rw [chartPsiCoeff_zero_of_not_good θ (x + y) s hm,
          chartPsiCoeff_zero_of_not_good θ x s hm,
          chartPsiCoeff_zero_of_not_good θ y s hm]
        simp
    · rw [chartPsiCoeff_zero_of_not_QW θ (x + y) s hq,
        chartPsiCoeff_zero_of_not_QW θ x s hq,
        chartPsiCoeff_zero_of_not_QW θ y s hq]
      simp
  have psi_smul_coeff : ∀ (c : ℂ) (x : Chart) (s : (Λ × ℤ) × (J →₀ ℕ)),
      chartPsiCoeff θ (c • x) s = c * chartPsiCoeff θ x s := by
    intro c x s
    by_cases hq : s.1.1 ∈ QW
    · by_cases hm : ∀ j, Odd (θ j) → s.2 j ≤ 1
      · rw [chartPsiCoeff_apply θ (c • x) s hq hm,
          chartPsiCoeff_apply θ x s hq hm]
        change (chartEps d e θ s.2)⁻¹ *
            chartCoeffHom tgt ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2))
              (c • (x : ↥tgt.algebra)) =
          c * ((chartEps d e θ s.2)⁻¹ *
            chartCoeffHom tgt ((((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2))
              (x : ↥tgt.algebra))
        rw [chartCoeffHom_smul]
        ring
      · rw [chartPsiCoeff_zero_of_not_good θ (c • x) s hm,
          chartPsiCoeff_zero_of_not_good θ x s hm]
        ring
    · rw [chartPsiCoeff_zero_of_not_QW θ (c • x) s hq,
        chartPsiCoeff_zero_of_not_QW θ x s hq]
      ring
  have psi_one_coeff : ∀ s,
      chartPsiCoeff θ (1 : Chart) s =
        (1 : TwistSeries (familyTwist θ A hA)).coeff s := by
    intro s
    by_cases hq : s.1.1 ∈ QW
    · by_cases hm : ∀ j, Odd (θ j) → s.2 j ≤ 1
      · rw [chartPsiCoeff_apply θ (1 : Chart) s hq hm, TwistSeries.coeff_one]
        let i0 : CIdx[↥QW,d] := (((0, s.1.2), ⟨s.1.1, hq⟩), chartNuC d e s.2)
        rw [show ((1 : Chart) : ↥tgt.algebra) = (1 : ↥tgt.algebra) from rfl]
        rw [chartCoeffHom_one_eq_ite]
        by_cases hs0 : s = 0
        · subst hs0
          have hi0 : i0 = 0 := by
            simp [i0, chartNuC_zero]
          rw [if_pos hi0]
          rw [if_pos rfl]
          have h0s : (0 : (Λ × ℤ) × (J →₀ ℕ)).2 = (0 : J →₀ ℕ) := rfl
          rw [h0s, chartEps_zero]
          simp
        · have hi0_ne : i0 ≠ 0 := by
            intro h0
            apply hs0
            have hq0 : s.1.1 = 0 := by
              have hsub := congrArg (fun z : CIdx[↥QW,d] => z.1.2) h0
              have hval := congrArg Subtype.val hsub
              simpa [i0] using hval
            have hk0 : s.1.2 = 0 := by
              have hk := congrArg (fun z : CIdx[↥QW,d] => z.1.1.2) h0
              simpa [i0] using hk
            have hm0 : s.2 = 0 := by
              have hc := congrArg (fun z : CIdx[↥QW,d] => z.2) h0
              have hc' : chartNuC d e s.2 = 0 := by simpa [i0] using hc
              exact (chartNuC_eq_zero_iff d e s.2).mp hc'
            refine Prod.ext ?_ ?_
            · exact Prod.ext hq0 hk0
            · exact hm0
          rw [if_neg hi0_ne, mul_zero, if_neg hs0]
      · have hsne : s ≠ 0 := by
          rintro rfl
          exact hm (by intro j hj; simp)
        rw [chartPsiCoeff_zero_of_not_good θ (1 : Chart) s hm,
          TwistSeries.coeff_one, if_neg hsne]
    · have hsne : s ≠ 0 := by
        rintro rfl
        exact hq (by simp)
      rw [chartPsiCoeff_zero_of_not_QW θ (1 : Chart) s hq,
        TwistSeries.coeff_one, if_neg hsne]
  have Ψfun_zero : Ψfun 0 = 0 := by
    refine TwistSeries.ext (funext fun s => ?_)
    rw [TwistSeries.coeff_zero]
    exact psi_zero_coeff s
  have Ψfun_add : ∀ x y : Chart, Ψfun (x + y) = Ψfun x + Ψfun y := by
    intro x y
    refine TwistSeries.ext (funext fun s => ?_)
    rw [TwistSeries.coeff_add]
    exact psi_add_coeff x y s
  have Ψfun_smul : ∀ (c : ℂ) (x : Chart), Ψfun (c • x) = c • Ψfun x := by
    intro c x
    refine TwistSeries.ext (funext fun s => ?_)
    rw [TwistSeries.coeff_smul]
    exact psi_smul_coeff c x s
  have Ψfun_one : Ψfun 1 = 1 := by
    refine TwistSeries.ext (funext fun s => ?_)
    exact psi_one_coeff s
  have chartBulkToM_good_of_le_one : ∀ (i : CIdx[↥QW,d]),
      (∀ a, i.2.2 a ≤ 1) → ∀ j, Odd (θ j) → chartBulkToM e i.2 j ≤ 1 := by
    intro i hile j hj
    have hdj : Odd (d (e j)) := (hθ j).mp hj
    rw [chartBulkToM_apply, chartBulkExponent_apply_of_not_even i.2
      (Nat.not_even_iff_odd.mpr hdj)]
    exact hile ⟨e j, hdj⟩
  have chartNuC_injective : Function.Injective (chartNuC d e) := by
    intro a b h
    have h' := congrArg (chartBulkToM e) h
    rw [chartBulkToM_chartNuC d e a, chartBulkToM_chartNuC d e b] at h'
    exact h'
  have hnuC_iff : ∀ (k : ℤ) (q : ↥QW) (m : J →₀ ℕ),
      (∀ j, Odd (θ j) → m j ≤ 1) → ∀ (i : CIdx[↥QW,d]),
      i.1.1.1 = 0 → (∀ a, i.2.2 a ≤ 1) →
      (i = (((0, k), q), chartNuC d e m) ↔
        i.1.1.1 = 0 ∧ i.1.1.2 = k ∧ i.1.2 = q ∧
          (chartEvenExp d e m, chartOddFinset d e m) =
            (i.2.1, i.2.2.support)) := by
    intro k q m hm i hi0 hile
    constructor
    · intro h
      subst h
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp [chartNuC, chartOddFinset, chartOddExp]
    · rintro ⟨h0, hk, hq, hν⟩
      have hpair : (i.2.1, i.2.2.support) =
          (chartEvenExp d e m, chartOddFinset d e m) := hν.symm
      have h1 : i.2.1 = chartEvenExp d e m := congrArg Prod.fst hpair
      have h2 : i.2.2.support = chartOddFinset d e m := congrArg Prod.snd hpair
      have hodd : i.2.2 = chartOddExp d e m := by
        have hile_ind : chartBulkIndicator (i.2.2.support) = i.2.2 :=
          chartBulkIndicator_of_le_one i.2.2 hile
        have hm_ind : chartBulkIndicator (chartOddFinset d e m) = chartOddExp d e m :=
          chartBulkIndicator_of_le_one (chartOddExp d e m)
            (chartOddExp_le_one d e θ hθ m hm)
        calc i.2.2 = chartBulkIndicator (i.2.2.support) := hile_ind.symm
          _ = chartBulkIndicator (chartOddFinset d e m) := by rw [h2]
          _ = chartOddExp d e m := hm_ind
      refine Prod.ext ?_ ?_
      · exact Prod.ext (Prod.ext h0 hk) hq
      · exact Prod.ext h1 hodd
  let superF : J → NatBulkSuperPolynomialAlgebra ℂ d := fun j => BBase[d] gen[d,e,j]
  have hsuperF : ∀ a b, superF a * superF b = superSwapSign θ a b • (superF b * superF a) := by
    intro a b
    dsimp only [superF]
    rw [superSwapSign_def]
    exact chartGenBasis_mul_swap d e θ hθ a b
  have raw_coeff : ∀ (k : ℤ) (q : ↥QW) (m : J →₀ ℕ),
      (∀ j, Odd (θ j) → m j ≤ 1) → ∀ (y : ↥tgt.algebra),
      chartAlgEquiv tgt y = degreewiseCompletionCanonicalMap tgt.quotData raw[k,q,m] →
      ∀ (i : CIdx[↥QW,d]), i.1.1.1 = 0 → (∀ a, i.2.2 a ≤ 1) →
      chartCoeffHom tgt i y =
        chartEps d e θ m *
          (if i = (((0, k), q), chartNuC d e m) then 1 else 0) := by
    intro k q m hm y hy i hi0 hile
    rw [chartCoeffHom_apply_of_le_one tgt i y hile, hy]
    have hraw : raw[k,q,m] = chartEps d e θ m •
        ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ]
          BBase[d] (chartEvenExp d e m, chartOddFinset d e m)) := by
      rw [chartBulk_eq_eps_smul_basis d e θ hθ m hm, TensorProduct.tmul_smul]
    rw [hraw]
    rw [map_smul (degreewiseCompletionCanonicalMap tgt.quotData),
      map_smul (coneBulkCoefficient tgt i.1.2 _), chartLaurCoeff_smul]
    rw [finiteConeBulkCoefficientCanonical tgt i.1.2 (i.2.1, i.2.2.support)]
    rw [coneTensorCoefficient_tmul (R := ℂ) (S := chartLaur.1) (M := ↥QW)]
    rw [chartLaurCoeff_smul, chartLaurCoeff_smul]
    have hrepr : (BBase[d]).repr
        (BBase[d] (chartEvenExp d e m, chartOddFinset d e m))
        (i.2.1, i.2.2.support) =
        if (chartEvenExp d e m, chartOddFinset d e m) =
          (i.2.1, i.2.2.support) then 1 else 0 := by
      rw [Module.Basis.repr_self, Finsupp.single_apply]
    have hcoeff : (AddMonoidAlgebra.single q (1 : ℂ)).coeff i.1.2 =
        if i.1.2 = q then 1 else 0 := by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h : i.1.2 = q
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]
    rw [hrepr, hcoeff, chartLaurT_coeff]
    have hprodif :
        (if (chartEvenExp d e m, chartOddFinset d e m) =
            (i.2.1, i.2.2.support) then (1 : ℂ) else 0) *
          ((if i.1.2 = q then (1 : ℂ) else 0) *
            (if i.1.1.1 = 0 ∧ i.1.1.2 = k then (1 : ℂ) else 0)) =
        if i = (((0, k), q), chartNuC d e m) then 1 else 0 := by
      have hiff := hnuC_iff k q m hm i hi0 hile
      by_cases hcond : (chartEvenExp d e m, chartOddFinset d e m) =
            (i.2.1, i.2.2.support) ∧ i.1.2 = q ∧ i.1.1.2 = k
      · have hEq : i = (((0, k), q), chartNuC d e m) :=
          hiff.mpr ⟨hi0, hcond.2.2, hcond.2.1, hcond.1⟩
        rw [if_pos hcond.1, if_pos hcond.2.1, if_pos ⟨hi0, hcond.2.2⟩, if_pos hEq]
        norm_num
      · have hEqnot : i ≠ (((0, k), q), chartNuC d e m) := by
          intro hEq
          exact hcond ⟨(hiff.mp hEq).2.2.2, (hiff.mp hEq).2.2.1, (hiff.mp hEq).2.1⟩
        rw [if_neg hEqnot]
        by_cases h1 : (chartEvenExp d e m, chartOddFinset d e m) =
            (i.2.1, i.2.2.support)
        · by_cases h2 : i.1.2 = q
          · have hk0 : i.1.1.2 ≠ k := fun hk => hcond ⟨h1, h2, hk⟩
            rw [if_pos h1, if_pos h2,
              if_neg (fun hh : i.1.1.1 = 0 ∧ i.1.1.2 = k => hk0 hh.2)]
            norm_num
          · rw [if_pos h1, if_neg h2]
            simp
        · rw [if_neg h1]
          simp
    rw [hprodif]
  have psi_propertyA : ∀ (x : Chart) (i : CIdx[↥QW,d]),
      i.1.1.1 = 0 → (∀ a, i.2.2 a ≤ 1) →
      chartCoeffHom tgt i (x : ↥tgt.algebra) =
        ε (chartBulkToM e i.2) *
          (Ψfun x).coeff ((i.1.2.val, i.1.1.2), chartBulkToM e i.2) := by
    intro x i hi0 hile
    let m := chartBulkToM e i.2
    let q : ↥QW := i.1.2
    have hgood : ∀ j, Odd (θ j) → m j ≤ 1 := chartBulkToM_good_of_le_one i hile
    have hnu : chartNuC d e m = i.2 := chartNuC_chartBulkToM d e i.2
    have hidx : ((((0, i.1.1.2), ⟨q.val, q.2⟩), chartNuC d e m) : CIdx[↥QW,d]) = i := by
      refine Prod.ext ?_ ?_
      · refine Prod.ext ?_ ?_
        · refine Prod.ext ?_ rfl
          exact hi0.symm
        · rfl
      · exact hnu
    change chartCoeffHom tgt i (x : ↥tgt.algebra) =
      ε m * (chartPsiCoeff θ x ((q.val, i.1.1.2), m))
    rw [chartPsiCoeff_apply θ x ((q.val, i.1.1.2), m) q.2 hgood, hidx]
    change chartCoeffHom tgt i (x : ↥tgt.algebra) =
      chartEps d e θ m * ((chartEps d e θ m)⁻¹ * chartCoeffHom tgt i (x : ↥tgt.algebra))
    rw [← mul_assoc, mul_inv_cancel₀ (chartEps_ne_zero d e θ m), one_mul]
  have psi_propertyB : ∀ (x : Chart) (k : ℤ) (q : ↥QW) (m : J →₀ ℕ),
      chartAlgEquiv tgt (x : ↥tgt.algebra) =
        degreewiseCompletionCanonicalMap tgt.quotData raw[k,q,m] →
      ∀ s, (Ψfun x).coeff s =
        if s = ((q.val, k), m) ∧ ∀ j, Odd (θ j) → m j ≤ 1 then 1 else 0 := by
    intro x k q m hx s
    by_cases hgood : ∀ j, Odd (θ j) → m j ≤ 1
    · by_cases hs0 : s = ((q.val, k), m)
      · subst hs0
        change chartPsiCoeff θ x ((q.val, k), m) =
          if ((q.val, k), m) = ((q.val, k), m) ∧
            ∀ j, Odd (θ j) → m j ≤ 1 then 1 else 0
        rw [if_pos ⟨rfl, hgood⟩]
        rw [chartPsiCoeff_apply θ x ((q.val, k), m) q.2 hgood]
        have hile : ∀ a, (chartNuC d e m).2 a ≤ 1 :=
          chartOddExp_le_one d e θ hθ m hgood
        have hrawapply := raw_coeff k q m hgood (x : ↥tgt.algebra) hx
          (((0, k), q), chartNuC d e m) rfl hile
        rw [hrawapply, if_pos rfl, mul_one]
        change (chartEps d e θ m)⁻¹ * chartEps d e θ m = 1
        exact inv_mul_cancel₀ (chartEps_ne_zero d e θ m)
      · rw [if_neg (fun h => hs0 h.1)]
        change chartPsiCoeff θ x s = 0
        by_cases hq : s.1.1 ∈ QW
        · by_cases hmsg : ∀ j, Odd (θ j) → s.2 j ≤ 1
          · rw [chartPsiCoeff_apply θ x s hq hmsg]
            let qs : ↥QW := ⟨s.1.1, hq⟩
            have hrawapply := raw_coeff k q m hgood (x : ↥tgt.algebra) hx
              (((0, s.1.2), qs), chartNuC d e s.2) rfl
              (chartOddExp_le_one d e θ hθ s.2 hmsg)
            have hidx_ne : ((((0, s.1.2), qs), chartNuC d e s.2) : CIdx[↥QW,d]) ≠
                (((0, k), q), chartNuC d e m) := by
              intro hEq
              apply hs0
              have hk' : s.1.2 = k := by
                have := congrArg (fun z : CIdx[↥QW,d] => z.1.1.2) hEq
                simpa using this
              have hq' : s.1.1 = q.val := by
                have := congrArg (fun z : CIdx[↥QW,d] => z.1.2) hEq
                exact congrArg Subtype.val (show qs = q from this)
              have hm' : s.2 = m := by
                have := congrArg (fun z : CIdx[↥QW,d] => z.2) hEq
                exact chartNuC_injective (by simpa [qs] using this)
              exact Prod.ext (Prod.ext hq' hk') hm'
            rw [hrawapply, if_neg hidx_ne, mul_zero, mul_zero]
          · rw [chartPsiCoeff_zero_of_not_good θ x s hmsg]
        · rw [chartPsiCoeff_zero_of_not_QW θ x s hq]
    · have hcond : ¬ (s = ((q.val, k), m) ∧ ∀ j, Odd (θ j) → m j ≤ 1) :=
        fun h => hgood h.2
      rw [if_neg hcond]
      -- show x = 0 from bad m
      have hbad : ∃ j, Odd (θ j) ∧ 1 < m j := by
        by_contra h
        apply hgood
        intro j hj
        by_contra hgt
        exact h ⟨j, hj, Nat.lt_of_not_ge hgt⟩
      obtain ⟨jb, hjb, h1m⟩ := hbad
      have hbulk0 : ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
          fun j => BBase[d] gen[d,e,j] ^ (m j)).prod = 0 := by
        rw [chartBulk_eq_superMonomial d e m]
        exact superMonomial_eq_zero θ superF hsuperF m jb hjb h1m
      have hraw0 : raw[k,q,m] = 0 := by
        change ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ]
          ((Finset.sort (Finsupp.support m) (· ≤ ·)).map
            fun j => BBase[d] gen[d,e,j] ^ (m j)).prod) = 0
        rw [hbulk0, TensorProduct.tmul_zero]
      have halg0 : chartAlgEquiv tgt (x : ↥tgt.algebra) = 0 := by
        rw [hx, hraw0]
        exact (degreewiseCompletionCanonicalMap tgt.quotData).map_zero
      have hxval0 : (x : ↥tgt.algebra) = 0 := by
        apply (chartAlgEquiv tgt).injective
        rw [halg0]
        exact ((chartAlgEquiv tgt).map_zero).symm
      have hx0 : x = 0 := Subtype.ext hxval0
      change chartPsiCoeff θ x s = 0
      rw [hx0]
      exact psi_zero_coeff s
  have Ψfun_mul : ∀ x y : Chart, Ψfun (x * y) = Ψfun x * Ψfun y := by
    intro x y
    refine TwistSeries.ext_of_mem fun s hK hg => ?_
    have hsA : s ∈ A := (familyTwist_mem_K θ A hA s).mp hK
    have hgood : ∀ j, Odd (θ j) → s.2 j ≤ 1 := (familyTwist_good θ A hA s).mp hg
    rw [TwistSeries.coeff_mul _ _ ⟨hK, hg⟩]
    have hqval : s.1.1 ∈ QW := ((hAmem s).mp hsA).1
    let q : ↥QW := ⟨s.1.1, hqval⟩
    let k : ℤ := s.1.2
    let m : J →₀ ℕ := s.2
    have hm_good : ∀ j, Odd (θ j) → m j ≤ 1 := hgood
    have hile_m : ∀ a, (chartNuC d e m).2 a ≤ 1 :=
      chartOddExp_le_one d e θ hθ m hm_good
    let X := chartAlgEquiv tgt (x : ↥tgt.algebra)
    let Y := chartAlgEquiv tgt (y : ↥tgt.algebra)
    have chartLaur_mul : ∀ (a b : ↥QW)
        (ν₁ ν₂ : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) (kk : ℤ),
        chartLaurCoeff 0 kk (coneBulkCoefficient tgt a ν₁ X *
          coneBulkCoefficient tgt b ν₂ Y) =
        ∑ᶠ k1 : ℤ,
          chartLaurCoeff 0 k1 (coneBulkCoefficient tgt a ν₁ X) *
          chartLaurCoeff 0 (kk - k1) (coneBulkCoefficient tgt b ν₂ Y) := by
      intro a b ν₁ ν₂ kk
      have hmul := (laurentCoefficient_mul (-2) chartLaur
        (coneBulkCoefficient tgt a ν₁ X)
        (coneBulkCoefficient tgt b ν₂ Y) 0 kk).2
      rw [chartLaurCoeff_apply, hmul]
      have hant : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
        omega
      simp only [hant, Finset.sum_singleton]
      apply finsum_congr
      intro k1
      rw [chartLaurCoeff_apply, chartLaurCoeff_apply]
    have hcoeff_lhs : ∀ (kk : ℤ) (a : ↥QW) (p : EvenIdx[d] →₀ ℕ)
        (O : Finset OddIdx[d]),
        chartLaurCoeff 0 kk (coneBulkCoefficient tgt a (p, O) X) =
          chartCoeffHom tgt ((((0, kk), a), (p, chartBulkIndicator O)))
            (x : ↥tgt.algebra) := by
      intro kk a p O
      rw [chartCoeffHom_apply_of_le_one tgt
        ((((0, kk), a), (p, chartBulkIndicator O))) (x : ↥tgt.algebra)
        (chartBulkIndicator_le_one O), chartBulkIndicator_support]
    have hcoeff_rhs : ∀ (kk : ℤ) (a : ↥QW) (p : EvenIdx[d] →₀ ℕ)
        (O : Finset OddIdx[d]),
        chartLaurCoeff 0 kk (coneBulkCoefficient tgt a (p, O) Y) =
          chartCoeffHom tgt ((((0, kk), a), (p, chartBulkIndicator O)))
            (y : ↥tgt.algebra) := by
      intro kk a p O
      rw [chartCoeffHom_apply_of_le_one tgt
        ((((0, kk), a), (p, chartBulkIndicator O))) (y : ↥tgt.algebra)
        (chartBulkIndicator_le_one O), chartBulkIndicator_support]
    have hLHS : chartPsiCoeff θ (x * y) s =
        (chartEps d e θ m)⁻¹ *
          (∑ ee ∈ Finset.antidiagonal q,
            ∑ p ∈ Finset.antidiagonal (chartEvenExp d e m),
              ∑ O ∈ (chartOddFinset d e m).powerset,
                ((oddMonomialSign d O (chartOddFinset d e m \ O) : ℤ) : ℂ) *
                  ∑ᶠ k1 : ℤ,
                    chartCoeffHom tgt
                      ((((0, k1), ee.1), (p.1, chartBulkIndicator O)))
                      (x : ↥tgt.algebra) *
                    chartCoeffHom tgt
                      ((((0, k - k1), ee.2),
                        (p.2, chartBulkIndicator (chartOddFinset d e m \ O))))
                      (y : ↥tgt.algebra)) := by
      rw [chartPsiCoeff_apply θ (x * y) s hqval hgood]
      rw [chartCoeffHom_apply_of_le_one tgt
        ((((0, k), q), chartNuC d e m)) ((x * y : Chart) : ↥tgt.algebra) hile_m]
      have hxyval : ((x * y : Chart) : ↥tgt.algebra) =
          (x : ↥tgt.algebra) * (y : ↥tgt.algebra) := rfl
      have hmapmul : chartAlgEquiv tgt ((x : ↥tgt.algebra) * (y : ↥tgt.algebra)) =
          chartAlgEquiv tgt (x : ↥tgt.algebra) * chartAlgEquiv tgt (y : ↥tgt.algebra) :=
        (chartAlgEquiv tgt).map_mul _ _
      rw [hxyval, hmapmul]
      change (chartEps d e θ m)⁻¹ *
        chartLaurCoeff 0 k (coneBulkCoefficient tgt q
          (chartEvenExp d e m, chartOddFinset d e m) (X * Y)) = _
      rw [coneBulkCoefficient_mul tgt X Y q
        (chartEvenExp d e m, chartOddFinset d e m)]
      rw [chartLaurCoeff_apply]
      simp only [map_sum]
      have hzsmul : ∀ (n : ℤ) (z : chartLaur.1),
          chartLaur.presentation.coefficient 0 k (n • z) =
            ((n : ℂ)) * chartLaur.presentation.coefficient 0 k z := by
        intro n z
        rw [← Int.cast_smul_eq_zsmul (R := ℂ) n z, map_smul, smul_eq_mul]
      simp only [hzsmul, ← chartLaurCoeff_apply]
      simp only [chartLaur_mul, hcoeff_lhs, hcoeff_rhs]
    have chartEps_inv_mul_odd : ∀ {m₁ m₂ : J →₀ ℕ}
        (h₁ : ∀ j, Odd (θ j) → m₁ j ≤ 1) (h₂ : ∀ j, Odd (θ j) → m₂ j ≤ 1)
        (h₁₂ : ∀ j, Odd (θ j) → (m₁ + m₂) j ≤ 1),
        (chartEps d e θ (m₁ + m₂))⁻¹ *
            ((oddMonomialSign d (chartOddFinset d e m₁) (chartOddFinset d e m₂) : ℤ) : ℂ) =
          ((-1 : ℂ) ^ bulkCrossExp θ m₁ m₂) *
            (chartEps d e θ m₁)⁻¹ * (chartEps d e θ m₂)⁻¹ := by
      intro m₁ m₂ h₁ h₂ h₁₂
      have hsign := chartEpsilon_mul d e θ hθ h₁ h₂ h₁₂
      rw [← chartEps_of_good d e θ m₁ h₁, ← chartEps_of_good d e θ m₂ h₂,
        ← chartEps_of_good d e θ (m₁ + m₂) h₁₂] at hsign
      have h1nz := chartEps_ne_zero d e θ m₁
      have h2nz := chartEps_ne_zero d e θ m₂
      have h12nz := chartEps_ne_zero d e θ (m₁ + m₂)
      field_simp [h1nz, h2nz, h12nz]
      linear_combination hsign
    let anti : Finset (((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ))) :=
      (familyTwist θ A hA).anti s
    let KVec : Finset ℤ := anti.image (fun pp => pp.1.1.2)
    let Aq : Finset (↥QW × ↥QW) := Finset.antidiagonal q
    let Ae : Finset ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) :=
      Finset.antidiagonal (chartEvenExp d e m)
    let Aw : Finset (Finset OddIdx[d]) := (chartOddFinset d e m).powerset
    let RawSet : Finset ((↥QW × ↥QW) ×
        (((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) × (Finset OddIdx[d] × ℤ))) :=
      Aq.product (Ae.product (Aw.product KVec))
    let rawterm : (↥QW × ↥QW) → ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) →
        Finset OddIdx[d] → ℤ → ℂ := fun ee pp O k1 =>
      chartCoeffHom tgt ((((0, k1), ee.1), (pp.1, chartBulkIndicator O)))
        (x : ↥tgt.algebra) *
      chartCoeffHom tgt
        ((((0, k - k1), ee.2),
          (pp.2, chartBulkIndicator (chartOddFinset d e m \ O))))
        (y : ↥tgt.algebra)
    let signO : Finset OddIdx[d] → ℂ := fun O =>
      ((oddMonomialSign d O (chartOddFinset d e m \ O) : ℤ) : ℂ)
    let flat : ((↥QW × ↥QW) ×
        (((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) × (Finset OddIdx[d] × ℤ))) → ℂ :=
      fun r => signO r.2.2.1 * rawterm r.1 r.2.1 r.2.2.1 r.2.2.2
    let qOf : (Λ × ℤ) × (J →₀ ℕ) → ↥QW := fun z =>
      if h : z.1.1 ∈ QW then ⟨z.1.1, h⟩ else 0
    let fromPair : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) →
        (↥QW × ↥QW) × (((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) ×
          (Finset OddIdx[d] × ℤ)) := fun pp =>
      ((qOf pp.1, qOf pp.2),
        ((chartEvenExp d e pp.1.2, chartEvenExp d e pp.2.2),
          (chartOddFinset d e pp.1.2, pp.1.1.2)))
    have rawterm_to_pair : ∀ (r : (↥QW × ↥QW) ×
        (((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) × (Finset OddIdx[d] × ℤ))),
        r.1 ∈ Aq → r.2.1 ∈ Ae → r.2.2.1 ∈ Aw →
        rawterm r.1 r.2.1 r.2.2.1 r.2.2.2 ≠ 0 →
        ∃ pp ∈ anti, fromPair pp = r := by
      intro r hAq hAe hAw hne
      let ee := r.1
      let p2 := r.2.1
      let O := r.2.2.1
      let k1 := r.2.2.2
      have hne' : rawterm ee p2 O k1 ≠ 0 := hne
      have hmulne1 : chartCoeffHom tgt ((((0, k1), ee.1),
          (p2.1, chartBulkIndicator O))) (x : ↥tgt.algebra) ≠ 0 := by
        intro h0
        apply hne'
        simp only [rawterm, h0, zero_mul]
      have hmulne2 : chartCoeffHom tgt ((((0, k - k1), ee.2),
          (p2.2, chartBulkIndicator (chartOddFinset d e m \ O))))
            (y : ↥tgt.algebra) ≠ 0 := by
        intro h0
        apply hne'
        simp only [rawterm, h0, mul_zero]
      have hesum : ee.1 + ee.2 = q := Finset.mem_antidiagonal.mp hAq
      have hpsum : p2.1 + p2.2 = chartEvenExp d e m := Finset.mem_antidiagonal.mp hAe
      have hOsub : O ⊆ chartOddFinset d e m := Finset.mem_powerset.mp hAw
      have hind : chartBulkIndicator O +
          chartBulkIndicator (chartOddFinset d e m \ O) =
          chartBulkIndicator (chartOddFinset d e m) := by
        ext a
        rw [Finsupp.add_apply, chartBulkIndicator_apply, chartBulkIndicator_apply,
          chartBulkIndicator_apply]
        by_cases haO : a ∈ O
        · have haF := hOsub haO
          have hnot : a ∉ chartOddFinset d e m \ O := by simp [haO]
          simp [haO, haF, hnot]
        · by_cases haF : a ∈ chartOddFinset d e m
          · have hmem : a ∈ chartOddFinset d e m \ O := by simp [haO, haF]
            simp [haO, haF, hmem]
          · simp [haO, haF]
      have hb12 : (p2.1, chartBulkIndicator O) +
          (p2.2, chartBulkIndicator (chartOddFinset d e m \ O)) =
          chartNuC d e m := by
        refine Prod.ext ?_ ?_
        · simpa [chartNuC] using hpsum
        · rw [Prod.snd_add, hind]
          change chartBulkIndicator (chartOddFinset d e m) = chartOddExp d e m
          exact chartBulkIndicator_of_le_one (chartOddExp d e m)
            (chartOddExp_le_one d e θ hθ m hm_good)
      let m1 := chartBulkToM e (p2.1, chartBulkIndicator O)
      let m2 := chartBulkToM e (p2.2, chartBulkIndicator (chartOddFinset d e m \ O))
      have hm12 : m1 + m2 = m := by
        have h := congrArg (chartBulkToM e) hb12
        rw [chartBulkToM_add, chartBulkToM_chartNuC d e m] at h
        simpa [m1, m2] using h
      let s1 : (Λ × ℤ) × (J →₀ ℕ) := ((ee.1.val, k1), m1)
      let s2 : (Λ × ℤ) × (J →₀ ℕ) := ((ee.2.val, k - k1), m2)
      have hs12 : s1 + s2 = s := by
        refine Prod.ext ?_ ?_
        · refine Prod.ext ?_ ?_
          · show ee.1.val + ee.2.val = s.1.1
            have hv := congrArg Subtype.val hesum
            simpa [q] using hv
          · show k1 + (k - k1) = s.1.2
            simp only [k]
            omega
        · show m1 + m2 = s.2
          simpa [m] using hm12
      have hs1A : s1 ∈ A := by
        rw [hAmem]
        refine ⟨ee.1.2, ?_⟩
        have hall := (mem_chartSubalgebra_iff tgt e bound hb0 hsup (x : ↥tgt.algebra)).mp
          x.2 ((((0, k1), ee.1), (p2.1, chartBulkIndicator O))) hmulne1
        rw [chartAllowed_mem_iff] at hall
        have hb := hall.2
        simpa [s1, m1] using hb
      have hs2A : s2 ∈ A := by
        rw [hAmem]
        refine ⟨ee.2.2, ?_⟩
        have hall := (mem_chartSubalgebra_iff tgt e bound hb0 hsup (y : ↥tgt.algebra)).mp
          y.2 ((((0, k - k1), ee.2),
            (p2.2, chartBulkIndicator (chartOddFinset d e m \ O)))) hmulne2
        rw [chartAllowed_mem_iff] at hall
        have hb := hall.2
        simpa [s2, m2] using hb
      have hmemAnti : (s1, s2) ∈ anti := by
        change (s1, s2) ∈ (familyTwist θ A hA).anti s
        rw [(familyTwist θ A hA).mem_anti, familyTwist_mem_K θ A hA s1,
          familyTwist_mem_K θ A hA s2]
        exact ⟨hs1A, hs2A, hs12⟩
      have hqOf1 : qOf s1 = ee.1 := by
        dsimp only [qOf, s1]
        rw [dif_pos ee.1.2]
      have hqOf2 : qOf s2 = ee.2 := by
        dsimp only [qOf, s2]
        rw [dif_pos ee.2.2]
      have hb1nu : chartNuC d e m1 = (p2.1, chartBulkIndicator O) :=
        chartNuC_chartBulkToM d e (p2.1, chartBulkIndicator O)
      have hb2nu : chartNuC d e m2 =
          (p2.2, chartBulkIndicator (chartOddFinset d e m \ O)) :=
        chartNuC_chartBulkToM d e (p2.2, chartBulkIndicator (chartOddFinset d e m \ O))
      have hfrom : fromPair (s1, s2) = r := by
        dsimp only [fromPair]
        rw [hqOf1, hqOf2]
        have he1 : chartEvenExp d e s1.2 = p2.1 := by
          change chartEvenExp d e m1 = p2.1
          exact congrArg Prod.fst hb1nu
        have he2 : chartEvenExp d e s2.2 = p2.2 := by
          change chartEvenExp d e m2 = p2.2
          exact congrArg Prod.fst hb2nu
        have ho1 : chartOddFinset d e s1.2 = O := by
          change (chartOddExp d e m1).support = O
          rw [show chartOddExp d e m1 = (chartNuC d e m1).2 from rfl, hb1nu,
            chartBulkIndicator_support]
        rw [he1, he2, ho1]
      exact ⟨(s1, s2), hmemAnti, hfrom⟩
    have hodd_sdiff : ∀ (m₁ m₂ : J →₀ ℕ),
        (∀ j, Odd (θ j) → m₁ j ≤ 1) →
        (∀ j, Odd (θ j) → m₂ j ≤ 1) →
        (∀ j, Odd (θ j) → (m₁ + m₂) j ≤ 1) →
        chartOddFinset d e (m₁ + m₂) \ chartOddFinset d e m₁ =
          chartOddFinset d e m₂ := by
      intro m₁ m₂ h₁ h₂ h₁₂
      have hunion := chartOddFinset_union d e m₁ m₂
      have hdisj := chartOddFinset_disjoint d e θ hθ h₁ h₂ h₁₂
      ext a
      rw [Finset.mem_sdiff, hunion, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hn1⟩
        · exact absurd h hn1
        · exact h
      · intro h2'
        refine ⟨Or.inr h2', ?_⟩
        intro h1'
        exact Finset.disjoint_left.mp hdisj h1' h2'
    have mem_product_prod : ∀ {α β : Type} (s : Finset α) (t : Finset β) (p : α × β),
        p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t := fun s t p => Finset.mem_product
    have sum_product_prod : ∀ {α β γ : Type} [AddCommMonoid γ]
        (s : Finset α) (t : Finset β) (f : α × β → γ),
        (∑ x ∈ s.product t, f x) = ∑ a ∈ s, ∑ b ∈ t, f (a, b) :=
      fun s t f => Finset.sum_product s t f
    have fromPair_mem : ∀ pp ∈ anti, fromPair pp ∈ RawSet := by
      intro pp hpp
      have hmem := ((familyTwist θ A hA).mem_anti s pp).mp hpp
      have hs1A := (familyTwist_mem_K θ A hA pp.1).mp hmem.1
      have hs2A := (familyTwist_mem_K θ A hA pp.2).mp hmem.2.1
      have hsum := hmem.2.2
      have hq1 : pp.1.1.1 ∈ QW := ((hAmem pp.1).mp hs1A).1
      have hq2 : pp.2.1.1 ∈ QW := ((hAmem pp.2).mp hs2A).1
      have hqOf1 : qOf pp.1 = ⟨pp.1.1.1, hq1⟩ := by
        dsimp only [qOf]
        rw [dif_pos hq1]
      have hqOf2 : qOf pp.2 = ⟨pp.2.1.1, hq2⟩ := by
        dsimp only [qOf]
        rw [dif_pos hq2]
      have hm12 : pp.1.2 + pp.2.2 = m := by
        have h := congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.2) hsum
        simpa [m] using h
      change fromPair pp ∈ Aq.product (Ae.product (Aw.product KVec))
      dsimp only [fromPair]
      rw [mem_product_prod]
      constructor
      · change (qOf pp.1, qOf pp.2) ∈ Finset.antidiagonal q
        rw [Finset.mem_antidiagonal, hqOf1, hqOf2]
        apply Subtype.ext
        have hv := congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.1.1) hsum
        have hv' : pp.1.1.1 + pp.2.1.1 = q.val := by simpa [q] using hv
        simpa using hv'
      · rw [mem_product_prod]
        constructor
        · change (chartEvenExp d e pp.1.2, chartEvenExp d e pp.2.2) ∈
            Finset.antidiagonal (chartEvenExp d e m)
          rw [Finset.mem_antidiagonal, ← chartEvenExp_add, hm12]
        · rw [mem_product_prod]
          constructor
          · change chartOddFinset d e pp.1.2 ∈ (chartOddFinset d e m).powerset
            rw [Finset.mem_powerset]
            intro a ha
            have ha' : pp.1.2 (e.symm a.val) ≠ 0 :=
              (chartOddFinset_mem d e pp.1.2 a).mp ha
            rw [chartOddFinset_mem, ← hm12, Finsupp.add_apply]
            intro h0
            exact ha' (by omega)
          · change pp.1.1.2 ∈ KVec
            exact Finset.mem_image.mpr ⟨pp, hpp, rfl⟩
    have fromPair_inj : ∀ pp₁ ∈ anti, ∀ pp₂ ∈ anti,
        fromPair pp₁ = fromPair pp₂ → pp₁ = pp₂ := by
      intro pp₁ h1 pp₂ h2 heq
      have hmem1 := ((familyTwist θ A hA).mem_anti s pp₁).mp h1
      have hmem2 := ((familyTwist θ A hA).mem_anti s pp₂).mp h2
      have hs11A := (familyTwist_mem_K θ A hA pp₁.1).mp hmem1.1
      have hs12A := (familyTwist_mem_K θ A hA pp₁.2).mp hmem1.2.1
      have hs21A := (familyTwist_mem_K θ A hA pp₂.1).mp hmem2.1
      have hs22A := (familyTwist_mem_K θ A hA pp₂.2).mp hmem2.2.1
      have hq11 : pp₁.1.1.1 ∈ QW := ((hAmem pp₁.1).mp hs11A).1
      have hq12 : pp₁.2.1.1 ∈ QW := ((hAmem pp₁.2).mp hs12A).1
      have hq21 : pp₂.1.1.1 ∈ QW := ((hAmem pp₂.1).mp hs21A).1
      have hq22 : pp₂.2.1.1 ∈ QW := ((hAmem pp₂.2).mp hs22A).1
      have hsum1 : pp₁.1 + pp₁.2 = s := hmem1.2.2
      have hsum2 : pp₂.1 + pp₂.2 = s := hmem2.2.2
      have hm12_1 : pp₁.1.2 + pp₁.2.2 = m := by
        have h := congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.2) hsum1
        simpa [m] using h
      have hm12_2 : pp₂.1.2 + pp₂.2.2 = m := by
        have h := congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.2) hsum2
        simpa [m] using h
      have good11 : ∀ j, Odd (θ j) → pp₁.1.2 j ≤ 1 := by
        intro j hj
        have h := hm_good j hj
        rw [← hm12_1, Finsupp.add_apply] at h
        omega
      have good12 : ∀ j, Odd (θ j) → pp₁.2.2 j ≤ 1 := by
        intro j hj
        have h := hm_good j hj
        rw [← hm12_1, Finsupp.add_apply] at h
        omega
      have good21 : ∀ j, Odd (θ j) → pp₂.1.2 j ≤ 1 := by
        intro j hj
        have h := hm_good j hj
        rw [← hm12_2, Finsupp.add_apply] at h
        omega
      have good22 : ∀ j, Odd (θ j) → pp₂.2.2 j ≤ 1 := by
        intro j hj
        have h := hm_good j hj
        rw [← hm12_2, Finsupp.add_apply] at h
        omega
      have hgood_sum1 : ∀ j, Odd (θ j) → (pp₁.1.2 + pp₁.2.2) j ≤ 1 := by
        intro j hj
        rw [hm12_1]
        exact hm_good j hj
      have hgood_sum2 : ∀ j, Odd (θ j) → (pp₂.1.2 + pp₂.2.2) j ≤ 1 := by
        intro j hj
        rw [hm12_2]
        exact hm_good j hj
      have hq11eq : pp₁.1.1.1 = pp₂.1.1.1 := by
        have h := congrArg (fun r => r.1.1) heq
        dsimp only [fromPair] at h
        have ha : qOf pp₁.1 = ⟨pp₁.1.1.1, hq11⟩ := by
          dsimp only [qOf]
          rw [dif_pos hq11]
        have hb : qOf pp₂.1 = ⟨pp₂.1.1.1, hq21⟩ := by
          dsimp only [qOf]
          rw [dif_pos hq21]
        rw [ha, hb] at h
        exact congrArg Subtype.val h
      have hq12eq : pp₁.2.1.1 = pp₂.2.1.1 := by
        have h := congrArg (fun r => r.1.2) heq
        dsimp only [fromPair] at h
        have ha : qOf pp₁.2 = ⟨pp₁.2.1.1, hq12⟩ := by
          dsimp only [qOf]
          rw [dif_pos hq12]
        have hb : qOf pp₂.2 = ⟨pp₂.2.1.1, hq22⟩ := by
          dsimp only [qOf]
          rw [dif_pos hq22]
        rw [ha, hb] at h
        exact congrArg Subtype.val h
      have hE1 : chartEvenExp d e pp₁.1.2 = chartEvenExp d e pp₂.1.2 :=
        congrArg (fun r => r.2.1.1) heq
      have hE2 : chartEvenExp d e pp₁.2.2 = chartEvenExp d e pp₂.2.2 :=
        congrArg (fun r => r.2.1.2) heq
      have hO1 : chartOddFinset d e pp₁.1.2 = chartOddFinset d e pp₂.1.2 :=
        congrArg (fun r => r.2.2.1) heq
      have hk1 : pp₁.1.1.2 = pp₂.1.1.2 :=
        congrArg (fun r => r.2.2.2) heq
      have hO2 : chartOddFinset d e pp₁.2.2 = chartOddFinset d e pp₂.2.2 := by
        have hd1 := hodd_sdiff pp₁.1.2 pp₁.2.2 good11 good12 hgood_sum1
        have hd2 := hodd_sdiff pp₂.1.2 pp₂.2.2 good21 good22 hgood_sum2
        rw [hm12_1] at hd1
        rw [hm12_2] at hd2
        rw [← hd1, ← hd2, hO1]
      have hrec11 : pp₁.1.2 = chartBulkToM e
          (chartEvenExp d e pp₁.1.2, chartBulkIndicator (chartOddFinset d e pp₁.1.2)) := by
        change pp₁.1.2 = chartBulkToM e
          (chartEvenExp d e pp₁.1.2, chartBulkIndicator (chartOddExp d e pp₁.1.2).support)
        rw [chartBulkIndicator_of_le_one (chartOddExp d e pp₁.1.2)
          (chartOddExp_le_one d e θ hθ pp₁.1.2 good11)]
        exact (chartBulkToM_chartNuC d e pp₁.1.2).symm
      have hrec21 : pp₂.1.2 = chartBulkToM e
          (chartEvenExp d e pp₂.1.2, chartBulkIndicator (chartOddFinset d e pp₂.1.2)) := by
        change pp₂.1.2 = chartBulkToM e
          (chartEvenExp d e pp₂.1.2, chartBulkIndicator (chartOddExp d e pp₂.1.2).support)
        rw [chartBulkIndicator_of_le_one (chartOddExp d e pp₂.1.2)
          (chartOddExp_le_one d e θ hθ pp₂.1.2 good21)]
        exact (chartBulkToM_chartNuC d e pp₂.1.2).symm
      have hrec12 : pp₁.2.2 = chartBulkToM e
          (chartEvenExp d e pp₁.2.2, chartBulkIndicator (chartOddFinset d e pp₁.2.2)) := by
        change pp₁.2.2 = chartBulkToM e
          (chartEvenExp d e pp₁.2.2, chartBulkIndicator (chartOddExp d e pp₁.2.2).support)
        rw [chartBulkIndicator_of_le_one (chartOddExp d e pp₁.2.2)
          (chartOddExp_le_one d e θ hθ pp₁.2.2 good12)]
        exact (chartBulkToM_chartNuC d e pp₁.2.2).symm
      have hrec22 : pp₂.2.2 = chartBulkToM e
          (chartEvenExp d e pp₂.2.2, chartBulkIndicator (chartOddFinset d e pp₂.2.2)) := by
        change pp₂.2.2 = chartBulkToM e
          (chartEvenExp d e pp₂.2.2, chartBulkIndicator (chartOddExp d e pp₂.2.2).support)
        rw [chartBulkIndicator_of_le_one (chartOddExp d e pp₂.2.2)
          (chartOddExp_le_one d e θ hθ pp₂.2.2 good22)]
        exact (chartBulkToM_chartNuC d e pp₂.2.2).symm
      have hm1eq : pp₁.1.2 = pp₂.1.2 := by
        rw [hrec11, hrec21, hE1, hO1]
      have hm2eq : pp₁.2.2 = pp₂.2.2 := by
        rw [hrec12, hrec22, hE2, hO2]
      have hq12_eq : pp₁.2.1.1 = pp₂.2.1.1 := by
        have h1' : pp₁.1.1.1 + pp₁.2.1.1 = s.1.1 := by
          simpa using congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.1.1) hsum1
        have h2' : pp₂.1.1.1 + pp₂.2.1.1 = s.1.1 := by
          simpa using congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.1.1) hsum2
        omega
      have hk2eq : pp₁.2.1.2 = pp₂.2.1.2 := by
        have h1' : pp₁.1.1.2 + pp₁.2.1.2 = s.1.2 := by
          simpa using congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.1.2) hsum1
        have h2' : pp₂.1.1.2 + pp₂.2.1.2 = s.1.2 := by
          simpa using congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.1.2) hsum2
        omega
      refine Prod.ext ?_ ?_
      · refine Prod.ext ?_ ?_
        · exact Prod.ext hq11eq hk1
        · exact hm1eq
      · refine Prod.ext ?_ ?_
        · exact Prod.ext hq12_eq hk2eq
        · exact hm2eq
    have term_eq : ∀ pp ∈ anti,
        (chartEps d e θ m)⁻¹ * flat (fromPair pp) =
          (familyTwist θ A hA).sgn pp.1 pp.2 *
            chartPsiCoeff θ x pp.1 * chartPsiCoeff θ y pp.2 := by
      intro pp hpp
      have hmem := ((familyTwist θ A hA).mem_anti s pp).mp hpp
      have hs1A := (familyTwist_mem_K θ A hA pp.1).mp hmem.1
      have hs2A := (familyTwist_mem_K θ A hA pp.2).mp hmem.2.1
      have hsum := hmem.2.2
      have hm12 : pp.1.2 + pp.2.2 = m := by
        have h := congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.2) hsum
        simpa [m] using h
      have good1 : ∀ j, Odd (θ j) → pp.1.2 j ≤ 1 := by
        intro j hj
        have h := hm_good j hj
        rw [← hm12, Finsupp.add_apply] at h
        omega
      have good2 : ∀ j, Odd (θ j) → pp.2.2 j ≤ 1 := by
        intro j hj
        have h := hm_good j hj
        rw [← hm12, Finsupp.add_apply] at h
        omega
      have good12 : ∀ j, Odd (θ j) → (pp.1.2 + pp.2.2) j ≤ 1 := by
        intro j hj
        rw [hm12]
        exact hm_good j hj
      have hq1 : pp.1.1.1 ∈ QW := ((hAmem pp.1).mp hs1A).1
      have hq2 : pp.2.1.1 ∈ QW := ((hAmem pp.2).mp hs2A).1
      have hOdiff := hodd_sdiff pp.1.2 pp.2.2 good1 good2 good12
      rw [hm12] at hOdiff
      have hqOf1 : qOf pp.1 = ⟨pp.1.1.1, hq1⟩ := by
        dsimp only [qOf]
        rw [dif_pos hq1]
      have hqOf2 : qOf pp.2 = ⟨pp.2.1.1, hq2⟩ := by
        dsimp only [qOf]
        rw [dif_pos hq2]
      have hb1 : (chartEvenExp d e pp.1.2,
          chartBulkIndicator (chartOddFinset d e pp.1.2)) = chartNuC d e pp.1.2 := by
        refine Prod.ext rfl ?_
        change chartBulkIndicator (chartOddFinset d e pp.1.2) = chartOddExp d e pp.1.2
        exact chartBulkIndicator_of_le_one (chartOddExp d e pp.1.2)
          (chartOddExp_le_one d e θ hθ pp.1.2 good1)
      have hb2 : (chartEvenExp d e pp.2.2,
          chartBulkIndicator (chartOddFinset d e pp.2.2)) = chartNuC d e pp.2.2 := by
        refine Prod.ext rfl ?_
        change chartBulkIndicator (chartOddFinset d e pp.2.2) = chartOddExp d e pp.2.2
        exact chartBulkIndicator_of_le_one (chartOddExp d e pp.2.2)
          (chartOddExp_le_one d e θ hθ pp.2.2 good2)
      rw [chartPsiCoeff_apply θ x pp.1 hq1 good1,
        chartPsiCoeff_apply θ y pp.2 hq2 good2,
        familyTwist_sgn θ A hA pp.1 pp.2]
      have hscalar := chartEps_inv_mul_odd good1 good2 good12
      rw [hm12] at hscalar
      have hk2 : k - pp.1.1.2 = pp.2.1.2 := by
        have hk : pp.1.1.2 + pp.2.1.2 = s.1.2 := by
          simpa using congrArg (fun z : (Λ × ℤ) × (J →₀ ℕ) => z.1.2) hsum
        simp only [k]
        omega
      dsimp only [flat, signO, rawterm, fromPair]
      rw [hqOf1, hqOf2, hOdiff, hb1, hb2, hk2]
      rw [← mul_assoc, hscalar]
      ring
    have hflat_zero : ∀ r ∈ RawSet, r ∉ anti.image fromPair → flat r = 0 := by
      intro r hr hnot
      by_cases hrw : rawterm r.1 r.2.1 r.2.2.1 r.2.2.2 = 0
      · dsimp only [flat]
        rw [hrw, mul_zero]
      · have hmem := hr
        change r ∈ Aq.product (Ae.product (Aw.product KVec)) at hmem
        rw [mem_product_prod] at hmem
        have h1 := hmem.1
        have hmem2 := hmem.2
        rw [mem_product_prod] at hmem2
        have h2 := hmem2.1
        have hmem3 := hmem2.2
        rw [mem_product_prod] at hmem3
        obtain ⟨pp, hpp, hpeq⟩ := rawterm_to_pair r h1 h2 hmem3.1 hrw
        exact absurd (Finset.mem_image.mpr ⟨pp, hpp, hpeq⟩) hnot
    have hLHS_sum : (∑ ee ∈ Aq, ∑ p ∈ Ae, ∑ O ∈ Aw,
          signO O * ∑ᶠ k1 : ℤ, rawterm ee p O k1) =
        ∑ r ∈ RawSet, flat r := by
      have hfin : ∀ ee ∈ Aq, ∀ p ∈ Ae, ∀ O ∈ Aw,
          (∑ᶠ k1 : ℤ, rawterm ee p O k1) = ∑ k1 ∈ KVec, rawterm ee p O k1 := by
        intro ee hee p hp O hO
        apply finsum_eq_sum_of_support_subset (fun k1 => rawterm ee p O k1)
        intro k1 hk
        rw [Function.mem_support] at hk
        obtain ⟨pp, hpp, hpeq⟩ := rawterm_to_pair (ee, (p, (O, k1))) hee hp hO hk
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨pp, hpp, congrArg (fun z => z.2.2.2) hpeq⟩)
      calc (∑ ee ∈ Aq, ∑ p ∈ Ae, ∑ O ∈ Aw,
              signO O * ∑ᶠ k1 : ℤ, rawterm ee p O k1)
          = ∑ ee ∈ Aq, ∑ p ∈ Ae, ∑ O ∈ Aw,
              signO O * ∑ k1 ∈ KVec, rawterm ee p O k1 := by
            apply Finset.sum_congr rfl
            intro ee hee
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro O hO
            rw [hfin ee hee p hp O hO]
        _ = ∑ ee ∈ Aq, ∑ p ∈ Ae, ∑ O ∈ Aw,
              ∑ k1 ∈ KVec, signO O * rawterm ee p O k1 := by
            apply Finset.sum_congr rfl
            intro ee hee
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro O hO
            rw [Finset.mul_sum]
        _ = ∑ r ∈ RawSet, flat r := by
            change _ = ∑ r ∈ Aq.product (Ae.product (Aw.product KVec)), flat r
            rw [sum_product_prod (s := Aq) (t := Ae.product (Aw.product KVec))
              (f := fun r => flat r)]
            apply Finset.sum_congr rfl
            intro ee hee
            rw [sum_product_prod (s := Ae) (t := Aw.product KVec)
              (f := fun r2 => flat (ee, r2))]
            apply Finset.sum_congr rfl
            intro p hp
            rw [sum_product_prod (s := Aw) (t := KVec)
              (f := fun r3 => flat (ee, (p, r3)))]
    have hRHS_rewrite : (∑ pp ∈ anti,
        (familyTwist θ A hA).sgn pp.1 pp.2 *
          chartPsiCoeff θ x pp.1 * chartPsiCoeff θ y pp.2) =
        (chartEps d e θ m)⁻¹ * ∑ r ∈ RawSet, flat r := by
      have h1 : (∑ pp ∈ anti,
          (familyTwist θ A hA).sgn pp.1 pp.2 *
            chartPsiCoeff θ x pp.1 * chartPsiCoeff θ y pp.2) =
          ∑ pp ∈ anti, (chartEps d e θ m)⁻¹ * flat (fromPair pp) := by
        apply Finset.sum_congr rfl
        intro pp hpp
        exact (term_eq pp hpp).symm
      rw [h1, ← Finset.mul_sum]
      congr 1
      have hinj : Set.InjOn fromPair (↑anti : Set (((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)))) :=
        fun x hx y hy hxy => fromPair_inj x hx y hy hxy
      have hsum_img : ∑ pp ∈ anti, flat (fromPair pp) =
          ∑ r ∈ anti.image fromPair, flat r :=
        (Finset.sum_image (f := flat) hinj).symm
      rw [hsum_img]
      apply Finset.sum_subset
      · intro r hr
        obtain ⟨pp, hpp, rfl⟩ := Finset.mem_image.mp hr
        exact fromPair_mem pp hpp
      · intro r hr hnot
        exact hflat_zero r hr hnot
    change chartPsiCoeff θ (x * y) s =
      ∑ pp ∈ anti, (familyTwist θ A hA).sgn pp.1 pp.2 *
        chartPsiCoeff θ x pp.1 * chartPsiCoeff θ y pp.2
    rw [hLHS]
    change (chartEps d e θ m)⁻¹ *
        (∑ ee ∈ Aq, ∑ p ∈ Ae, ∑ O ∈ Aw,
          signO O * ∑ᶠ k1 : ℤ, rawterm ee p O k1) =
      ∑ pp ∈ anti, (familyTwist θ A hA).sgn pp.1 pp.2 *
        chartPsiCoeff θ x pp.1 * chartPsiCoeff θ y pp.2
    rw [hLHS_sum, hRHS_rewrite]
  let Ψ : Chart →ₐ[ℂ] TwistSeries (familyTwist θ A hA) :=
    AlgHom.mk'
      { toFun := Ψfun
        map_one' := Ψfun_one
        map_mul' := Ψfun_mul
        map_zero' := Ψfun_zero
        map_add' := Ψfun_add }
      (fun c x => Ψfun_smul c x)
  refine ⟨Ψ, ε, hε, ?_, ?_⟩
  · intro x i hi0 hile
    exact psi_propertyA x i hi0 hile
  · intro x k q m hx s
    exact psi_propertyB x k q m hx s

end HodgeAtoms
