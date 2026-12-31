module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import TauCeti.Algebra.MonoidAlgebra.Supported

public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped Classical TensorProduct DirectSum

set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}

universe u v

/-- The transition map of `d.quotientTower w` sends the class of `x` at level `n + 1`
to the class of `x` at level `n`. -/
theorem quotientTower_transition_quotientsπ {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (d : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) (n : ℕ) (x : G w) :
    (d.quotientTower w).transition n
        (TauCeti.ModuleTower.quotientsπ (K w) (d.kernel_antitone w) (n + 1) x) =
      TauCeti.ModuleTower.quotientsπ (K w) (d.kernel_antitone w) n x :=
  TauCeti.ModuleTower.transition_quotientsπ (K w) (d.kernel_antitone w) n x

/-- Push a multi-index on `K` forward along `τIndex`, split by parity of `dτ`. -/
def embedBulkIndex {K : Type} (dτ : Pos → ℕ) (τIndex : K ↪ Pos) (n : K →₀ ℕ) :
    ({a : Pos // Even (dτ a)} →₀ ℕ) × Finset {a : Pos // Odd (dτ a)} :=
  let n' := Finsupp.mapDomain τIndex n
  (n'.subtypeDomain (fun j => Even (dτ j)), n'.support.subtype (fun j => Odd (dτ j)))

/-- `embedBulkIndex` pushes `n` forward along `τIndex` and splits it by the parity of `dτ`. -/
theorem embedBulkIndex_eq {K : Type} (dτ : Pos → ℕ) (τIndex : K ↪ Pos) (n : K →₀ ℕ) :
    embedBulkIndex dτ τIndex n =
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))) := by
  rfl

theorem embedBulkIndex_spec {K : Type} [Fintype K] (dτ : Pos → ℕ) (δ : K → ℕ)
    (τIndex : K ↪ Pos) (hτ : ∀ i, dτ (τIndex i) = δ i) :
    let Good : Set (K →₀ ℕ) := {n | ∀ j, Odd (δ j) → n j ≤ 1}
    embedBulkIndex dτ τIndex 0 = (0, ∅) ∧
    Set.InjOn (embedBulkIndex dτ τIndex) Good ∧
    (∀ n : K →₀ ℕ,
      (∀ a ∈ (embedBulkIndex dτ τIndex n).1.support, a.val ∈ Finset.univ.map τIndex) ∧
      (∀ a ∈ (embedBulkIndex dτ τIndex n).2, a.val ∈ Finset.univ.map τIndex)) ∧
    (∀ n ∈ Good,
      CountableSuperPolynomialAlgebra.monomialBidegree dτ (embedBulkIndex dτ τIndex n) =
        (n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))),
         n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)))) := by
  intro Good
  have hmd : ∀ (n : K →₀ ℕ) (i : K), Finsupp.mapDomain τIndex n (τIndex i) = n i := by
    intro n i
    change (Finsupp.applyAddHom (τIndex i)) (∑ x ∈ n.support, Finsupp.single (τIndex x) (n x)) = n i
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, τIndex.injective.eq_iff,
      Finset.sum_ite_eq', Finsupp.mem_support_iff, ite_not]
    split_ifs with h <;> simp [h]
  have hmd_supp : ∀ (n : K →₀ ℕ),
      (Finsupp.mapDomain τIndex n).support = n.support.image τIndex := by
    intro n
    ext a
    constructor
    · exact fun ha => Finsupp.mapDomain_support ha
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      rw [Finsupp.mem_support_iff, hmd]
      exact Finsupp.mem_support_iff.mp hi
  have hzero : embedBulkIndex dτ τIndex 0 = (0, ∅) := by
    apply Prod.ext
    · ext a; simp [embedBulkIndex]
    · ext a
      dsimp only [embedBulkIndex]
      rw [Finset.mem_subtype, Finsupp.mapDomain_zero, Finsupp.support_zero]
      simp only [Finset.notMem_empty]
  have hinj : Set.InjOn (embedBulkIndex dτ τIndex) Good := by
    intro n₁ hn₁ n₂ hn₂ heq
    ext i
    have h1 : ∀ a : {a : Pos // Even (dτ a)},
        Finsupp.mapDomain τIndex n₁ a.1 = Finsupp.mapDomain τIndex n₂ a.1 :=
      fun a => congrArg (fun p => p.1 a) heq
    have h2 : ∀ a : {a : Pos // Odd (dτ a)},
        a.1 ∈ (Finsupp.mapDomain τIndex n₁).support ↔
        a.1 ∈ (Finsupp.mapDomain τIndex n₂).support := by
      intro a
      have h := congrArg (fun p => a ∈ p.2) heq
      dsimp only [embedBulkIndex] at h
      rw [Finset.mem_subtype, Finset.mem_subtype] at h
      exact h.to_iff
    rw [← hmd n₁ i, ← hmd n₂ i]
    by_cases he : Even (dτ (τIndex i))
    · exact h1 ⟨τIndex i, he⟩
    · have ho : Odd (dτ (τIndex i)) := Nat.not_even_iff_odd.mp he
      have hoi : Odd (δ i) := by rwa [← hτ i]
      have hl1 : Finsupp.mapDomain τIndex n₁ (τIndex i) ≤ 1 := by
        rw [hmd]; exact hn₁ i hoi
      have hl2 : Finsupp.mapDomain τIndex n₂ (τIndex i) ≤ 1 := by
        rw [hmd]; exact hn₂ i hoi
      have hiff : Finsupp.mapDomain τIndex n₁ (τIndex i) ≠ 0 ↔
          Finsupp.mapDomain τIndex n₂ (τIndex i) ≠ 0 := by
        simpa only [Finsupp.mem_support_iff] using h2 ⟨τIndex i, ho⟩
      omega
  have hsupp : ∀ n : K →₀ ℕ,
      (∀ a ∈ (embedBulkIndex dτ τIndex n).1.support, a.val ∈ Finset.univ.map τIndex) ∧
      (∀ a ∈ (embedBulkIndex dτ τIndex n).2, a.val ∈ Finset.univ.map τIndex) := by
    intro n
    constructor
    · intro a ha
      dsimp only [embedBulkIndex] at ha
      have ha' : a.1 ∈ (Finsupp.mapDomain τIndex n).support :=
        Finsupp.mem_support_iff.mpr (by
          simpa only [Finsupp.subtypeDomain_apply] using Finsupp.mem_support_iff.mp ha)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha')
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩
    · intro a ha
      dsimp only [embedBulkIndex] at ha
      have ha' : a.1 ∈ (Finsupp.mapDomain τIndex n).support := Finset.mem_subtype.mp ha
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha')
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩
  refine ⟨hzero, hinj, hsupp, fun n hn => ?_⟩
  let n' := Finsupp.mapDomain τIndex n
  have hn'_odd : ∀ a ∈ n'.support, Odd (dτ a) → n' a = 1 := by
    intro a ha ho
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    have hle : n i ≤ 1 := hn i (by rwa [← hτ i])
    have hne : n i ≠ 0 := by
      rw [← hmd n i]
      exact Finsupp.mem_support_iff.mp ha
    rw [hmd n i]
    omega
  apply Prod.ext
  · change ∑ a ∈ (n'.subtypeDomain (fun j => Even (dτ j))).support,
        (n' a.1 : ℤ) * (2 - (dτ a.1 : ℤ)) +
      ∑ a ∈ n'.support.subtype (fun j => Odd (dτ j)), (2 - (dτ a.1 : ℤ)) =
      ∑ i ∈ n.support, (n i : ℤ) * (2 - (δ i : ℤ))
    have hev_eq : ∑ a ∈ (n'.subtypeDomain (fun j => Even (dτ j))).support,
          (n' a.1 : ℤ) * (2 - (dτ a.1 : ℤ)) =
        ∑ a ∈ n'.support.filter (fun j => Even (dτ j)), (n' a : ℤ) * (2 - (dτ a : ℤ)) :=
      Finset.sum_nbij Subtype.val
        (fun a ha => Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr (by
            simpa only [Finsupp.subtypeDomain_apply] using Finsupp.mem_support_iff.mp ha), a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
          Finsupp.mem_support_iff.mpr (by
            rw [Finsupp.subtypeDomain_apply]
            exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp ha).1),
          rfl⟩)
        (fun _ _ => rfl)
    have hodd_eq : ∑ a ∈ n'.support.subtype (fun j => Odd (dτ j)), (2 - (dτ a.1 : ℤ)) =
        ∑ a ∈ n'.support.filter (fun j => ¬Even (dτ j)), (n' a : ℤ) * (2 - (dτ a : ℤ)) :=
      Finset.sum_nbij Subtype.val
        (fun a ha => Finset.mem_filter.mpr
          ⟨Finset.mem_subtype.mp ha, Nat.not_even_iff_odd.mpr a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ha).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp ha).1, rfl⟩)
        (fun a ha => by
          rw [hn'_odd a.1 (Finset.mem_subtype.mp ha) a.2, Nat.cast_one, one_mul])
    rw [hev_eq, hodd_eq, Finset.sum_filter_add_sum_filter_not, hmd_supp n,
      Finset.sum_image (fun _ _ _ _ h => τIndex.injective h)]
    exact Finset.sum_congr rfl fun i _ => by rw [hmd n i, hτ i]
  · change ((n'.support.subtype (fun j => Odd (dτ j))).card : ZMod 2) =
      ∑ i ∈ n.support, (n i : ZMod 2) * (δ i : ZMod 2)
    have hcard : ((n'.support.subtype (fun j => Odd (dτ j))).card : ZMod 2) =
        ∑ a ∈ n'.support.filter (fun j => Odd (dτ j)), (1 : ZMod 2) := by
      rw [show ((n'.support.subtype (fun j => Odd (dτ j))).card : ZMod 2) =
          ∑ _a ∈ n'.support.subtype (fun j => Odd (dτ j)), (1 : ZMod 2) by simp]
      exact Finset.sum_nbij Subtype.val
        (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp ha, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp ha).1, rfl⟩)
        (fun _ _ => rfl)
    rw [hcard, Finset.sum_filter]
    have hsum_eq : ∑ a ∈ n'.support, (if Odd (dτ a) then (1 : ZMod 2) else 0) =
        ∑ a ∈ n'.support, (n' a : ZMod 2) * (dτ a : ZMod 2) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      by_cases ho : Odd (dτ a)
      · rw [ite_eq_left ho, hn'_odd a ha ho, Nat.cast_one, one_mul, ho.natCast_zmod_two]
      · have he : Even (dτ a) := Nat.not_odd_iff_even.mp ho
        rw [ite_eq_right ho, he.natCast_zmod_two, mul_zero]
    rw [hsum_eq, hmd_supp n, Finset.sum_image (fun _ _ _ _ h => τIndex.injective h)]
    exact Finset.sum_congr rfl fun i _ => by rw [hmd n i, hτ i]

theorem laurentMono_spec {du : ℤ} {S : Type} [CommRing S] [Algebra ℂ S]
    {GS : ℤ → Submodule ℂ S} (pres : LaurentCompletionPresentation ℂ 2 du S GS)
    (k : ℤ) (c : ℂ) :
    let s : S := pres.polynomialMap (AddMonoidAlgebra.single k (Polynomial.C c))
    s ∈ GS (k * du) ∧
    ∀ (z : ℕ) (k' : ℤ), pres.coefficient z k' s = if z = 0 ∧ k' = k then c else 0 := by
  let poly : LaurentPolynomial (Polynomial ℂ) := AddMonoidAlgebra.single k (Polynomial.C c)
  have hpoly_coeff : ∀ (k' : ℤ) (j : ℕ),
      (poly.coeff k').coeff j = if k = k' ∧ j = 0 then c else 0 := by
    intro k' j
    dsimp only [poly]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hk : k = k'
    · subst hk
      simp only [↓reduceIte, true_and]
      by_cases hj : j = 0
      · subst hj; simp
      · rw [ite_eq_right hj, Polynomial.coeff_C_of_ne_zero hj]
    · simp only [hk, false_and, ↓reduceIte, Polynomial.coeff_zero]
  have hpoly_mem : ∀ (k' : ℤ) (j : ℕ),
      (poly.coeff k').coeff j ≠ 0 → (j : ℤ) * 2 + k' * du = k * du := by
    intro k' j hne
    rw [hpoly_coeff] at hne
    split_ifs at hne with h
    · rw [h.1, h.2]; ring
    · exact absurd rfl hne
  constructor
  · change pres.polynomialMap poly ∈ GS (k * du)
    rw [pres.polynomialMap_eq (k * du) ⟨poly, hpoly_mem⟩]
    exact (pres.degreeEquiv (k * du) _).2
  · intro z k'
    by_cases hw : k * du = (z : ℤ) * 2 + k' * du
    · have hmem' : ∀ (k'' : ℤ) (j : ℕ), (poly.coeff k'').coeff j ≠ 0 →
          (j : ℤ) * 2 + k'' * du = (z : ℤ) * 2 + k' * du :=
        fun k'' j hne => (hpoly_mem k'' j hne).trans hw
      rw [pres.polynomialMap_eq ((z : ℤ) * 2 + k' * du) ⟨poly, hmem'⟩,
        pres.coefficient_eq z k' _ ⟨poly, hmem'⟩
          (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _)]
      change (poly.coeff k').coeff z = _
      rw [hpoly_coeff]
      by_cases hz : z = 0 <;> by_cases hk : k' = k
      · simp [hz, hk]
      · simp [hz, hk, Ne.symm hk]
      · simp [hz, hk]
      · simp [hz, hk]
    · rw [pres.polynomialMap_eq (k * du) ⟨poly, hpoly_mem⟩,
        pres.coefficient_eq_zero z k' (k * du) _ hw]
      exact (ite_eq_right fun h => hw (by rw [h.1, h.2]; ring)).symm

theorem coneBulk_term_mem_ideal
    {R : Type} [CommRing R]
    {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {dτ : Pos → ℕ} (dataτ : ConeBulkCompletionData R S GS M degM wt dτ)
    (N : ℕ) (s : S) (β : M)
    (mb : ({a : Pos // Even (dτ a)} →₀ ℕ) × Finset {a : Pos // Odd (dτ a)})
    (h : ((N + 1 : ℕ) : ℝ) ≤ wt β ∨
      ¬ ((∀ a : {a : Pos // Even (dτ a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N))) :
    (s ⊗ₜ[R] AddMonoidAlgebra.single β (1 : R)) ⊗ₜ[R]
      (((MvPolynomial.basisMonomials {a : Pos // Even (dτ a)} R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := {a : Pos // Odd (dτ a)})).ExteriorAlgebra) mb) ∈
      (dataτ.J N).restrictScalars R := by
  let B := (MvPolynomial.basisMonomials {a : Pos // Even (dτ a)} R).tensorProduct
    (Finsupp.basisSingleOne (R := R) (ι := {a : Pos // Odd (dτ a)})).ExteriorAlgebra
  rw [dataτ.J_eq N]
  refine Submodule.subset_span ⟨s, AddMonoidAlgebra.single β (1 : R), B mb, rfl, ?_⟩
  rcases h with hβ | hns
  · exact Or.inl (AddMonoidAlgebra.single_mem_supported (1 : R) hβ)
  · refine Or.inr (((superPolyBulkFiltration R dτ).2.2.2.2.2.2.2.2 N (B mb)).mpr ?_)
    intro mb' hmb'
    have hne : mb' ≠ mb := fun heq => hns (heq ▸ hmb')
    change B.repr (B mb) mb' = 0
    rw [B.repr_self, Finsupp.single_eq_of_ne hne]

theorem coneBulk_mem_surv_coeffLevel
    {M : Type} [AddCommMonoid M] (wt : M →+ ℝ) {dτ : Pos → ℕ}
    (β : M) (mb : ({a : Pos // Even (dτ a)} →₀ ℕ) × Finset {a : Pos // Odd (dτ a)}) :
    let L := coneBulkCoefficientLevel wt β mb
    wt β < ((L + 1 : ℕ) : ℝ) ∧
    (∀ a : {a : Pos // Even (dτ a)},
      (a.1.1 ≤ L + 1 → mb.1 a < L + 1) ∧ (L + 1 < a.1.1 → mb.1 a = 0)) ∧
    (∀ a ∈ mb.2, a.1.1 ≤ L + 1 ∧ 0 < L) := by
  intro L
  have hwtL : wt β < ((L + 1 : ℕ) : ℝ) := by
    have hfl : wt β < (Nat.floor (max 0 (wt β)) : ℝ) + 1 :=
      lt_of_le_of_lt (le_max_right 0 (wt β)) (Nat.lt_floor_add_one _)
    have hle : Nat.floor (max 0 (wt β)) ≤ L := le_max_left _ _
    have hle' : (Nat.floor (max 0 (wt β)) : ℝ) + 1 ≤ ((L + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hle
    exact lt_of_lt_of_le hfl hle'
  have hmaxL : max (mb.1.support.sup fun a => max a.1.1 (mb.1 a))
      (mb.2.sup fun a => a.1.1) + 1 ≤ L := le_max_right _ _
  refine ⟨hwtL, fun a => ?_, fun a ha => ?_⟩
  · by_cases ha0 : mb.1 a = 0
    · exact ⟨fun _ => by omega, fun _ => ha0⟩
    · have hmem : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr ha0
      have hsup : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun b => max b.1.1 (mb.1 b) :=
        Finset.le_sup (f := fun b : {a : Pos // Even (dτ a)} => max b.1.1 (mb.1 b)) hmem
      omega
  · have hsup : a.1.1 ≤ mb.2.sup fun b => b.1.1 :=
      Finset.le_sup (f := fun b : {a : Pos // Odd (dτ a)} => b.1.1) ha
    omega

theorem coneTensorCoefficient_basis
    {R : Type} [CommRing R]
    {S : Type} [AddCommGroup S] [Module R S] {M : Type} [AddCommMonoid M]
    (dτ : Pos → ℕ) (β β' : M)
    (mb mb' : ({a : Pos // Even (dτ a)} →₀ ℕ) × Finset {a : Pos // Odd (dτ a)}) (s : S) :
    coneTensorCoefficient (R := R) (S := S) (M := M) dτ β mb
      ((s ⊗ₜ[R] AddMonoidAlgebra.single β' (1 : R)) ⊗ₜ[R]
        (((MvPolynomial.basisMonomials {a : Pos // Even (dτ a)} R).tensorProduct
          (Finsupp.basisSingleOne (R := R) (ι := {a : Pos // Odd (dτ a)})).ExteriorAlgebra) mb')) =
      if mb' = mb ∧ β' = β then s else 0 := by
  let B := (MvPolynomial.basisMonomials {a : Pos // Even (dτ a)} R).tensorProduct
    (Finsupp.basisSingleOne (R := R) (ι := {a : Pos // Odd (dτ a)})).ExteriorAlgebra
  rw [coneTensorCoefficient_tmul]
  change B.repr (B mb') mb • ((AddMonoidAlgebra.single β' (1 : R)).coeff β • s) = _
  rw [B.repr_self, Finsupp.single_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h1 : mb' = mb <;> by_cases h2 : β' = β <;> simp [h1, h2]

end HodgeAtoms
