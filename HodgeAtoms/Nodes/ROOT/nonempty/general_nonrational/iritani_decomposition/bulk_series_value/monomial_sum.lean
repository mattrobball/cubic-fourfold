module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Order.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneTensorCoefficient_eq_zero_of_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
An element of the completed cone-bulk ring is the sum of its monomials.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti
open Filter
open scoped Topology

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "Scal[" data "," s "]" =>
  degreewiseCompletionCanonicalMap (data).quotData ((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)
local notation "Curve[" data "," β "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] 1)
local notation "Bulk[" data "," d "," a "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)
local notation "Word[" b "," ν "]" =>
  (List.map (fun a => b (Subtype.val a) ^ (Prod.fst ν) a) (Finset.sort (Prod.fst ν).support)).prod *
    (List.map (fun a => b (Subtype.val a)) (Finset.sort (Prod.snd ν))).prod

/-- If every cone-bulk coefficient of `y` at a `(β, ν)` whose readout level is at most `N + 2`
vanishes, then the level-`N` projection of every degree component of `y` is zero. -/
theorem degreewiseCompletionComponent_limπ_eq_zero_of_coneBulkCoefficient_eq_zero
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d) (N : ℕ)
    (y : coneBulkCompletedAlgebra data)
    (h : ∀ (β : M) (ν : Idx[d]), coneBulkCoefficientLevel wt β ν ≤ N + 2 →
      coneBulkCoefficient data β ν y = 0)
    (w : ℤ) :
    (data.quotData.quotientTower w).limπ N
      (degreewiseCompletionComponent data.quotData y w) = 0 := by
  refine degreewiseCompletion_limπ_eq_zero_of_levelLift_eq_zero data.quotData
    (I := M × Idx[d]) (L := fun i => coneBulkCoefficientLevel wt i.1 i.2) (N := S)
    (fun i => coneTensorCoefficient (R := ℂ) (S := S) (M := M) d i.1 i.2)
    (fun i => coneTensorCoefficient_eq_zero_of_mem data i.1 i.2) N ?_ y ?_ w
  · intro a ha
    exact mem_level_of_coneTensorCoefficient_eq_zero data N a
      (fun q mb hwt hb =>
        ha (q, mb) (coneBulkCoefficientLevel_le_of_surviving (wt := wt) (d := d) q mb N hwt hb))
  · intro i hi
    exact h i.1 i.2 hi

/-- At a fixed readout level `N`, only finitely many curve classes and bulk monomials occur. -/
theorem finite_coneBulkCoefficientLevel_le {M : Type} [AddCommMonoid M]
    {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (hfin : ∀ c : ℝ, {β | wt β < c}.Finite) (N : ℕ) :
    {t : M × Idx[d] | coneBulkCoefficientLevel wt t.1 t.2 ≤ N}.Finite := by
  classical
  have hEset : {a : EvenIdx[d] | a.1.1 ≤ N + 1}.Finite := by
    have hinj : Function.Injective (fun a : EvenIdx[d] => a.1.1) :=
      fun a b h => Subtype.ext (Subtype.ext h)
    have hpre : {a : EvenIdx[d] | a.1.1 ≤ N + 1} =
        (fun a : EvenIdx[d] => a.1.1) ⁻¹' (Set.Icc 1 (N + 1) : Set ℕ) := by
      ext a
      constructor
      · intro h
        exact ⟨Nat.succ_le_of_lt a.1.2, h⟩
      · intro h
        exact h.2
    rw [hpre]
    exact Set.Finite.preimage hinj.injOn (Set.finite_Icc 1 (N + 1))
  have hOset : {a : OddIdx[d] | a.1.1 ≤ N + 1}.Finite := by
    have hinj : Function.Injective (fun a : OddIdx[d] => a.1.1) :=
      fun a b h => Subtype.ext (Subtype.ext h)
    have hpre : {a : OddIdx[d] | a.1.1 ≤ N + 1} =
        (fun a : OddIdx[d] => a.1.1) ⁻¹' (Set.Icc 1 (N + 1) : Set ℕ) := by
      ext a
      constructor
      · intro h
        exact ⟨Nat.succ_le_of_lt a.1.2, h⟩
      · intro h
        exact h.2
    rw [hpre]
    exact Set.Finite.preimage hinj.injOn (Set.finite_Icc 1 (N + 1))
  have hmemEfin : ∀ a : EvenIdx[d], a ∈ hEset.toFinset ↔ a.1.1 ≤ N + 1 :=
    fun a => hEset.mem_toFinset
  have hSeven : {f : EvenIdx[d] →₀ ℕ |
      (∀ a ∈ f.support, a.1.1 ≤ N + 1) ∧ ∀ a, f a ≤ N}.Finite := by
    let img : Set (↥hEset.toFinset → ℕ) :=
      (fun f : EvenIdx[d] →₀ ℕ => fun a : ↥hEset.toFinset => f a) ''
        {f : EvenIdx[d] →₀ ℕ | (∀ a ∈ f.support, a.1.1 ≤ N + 1) ∧ ∀ a, f a ≤ N}
    have hsub : img ⊆ Set.range (fun h : ↥hEset.toFinset → Fin (N + 1) => fun a : ↥hEset.toFinset => (h a : ℕ)) := by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨fun a => ⟨f a, by
        have ha := hf.2 a.1
        omega⟩, rfl⟩
    have hinj : Set.InjOn
        (fun f : EvenIdx[d] →₀ ℕ => fun a : ↥hEset.toFinset => f a)
        {f : EvenIdx[d] →₀ ℕ | (∀ a ∈ f.support, a.1.1 ≤ N + 1) ∧ ∀ a, f a ≤ N} := by
      intro f hf g hg h
      ext a
      by_cases ha : a.1.1 ≤ N + 1
      · exact congrFun h ⟨a, (hmemEfin a).2 ha⟩
      · have hf0 : f a = 0 := by
          by_contra hne
          exact ha (hf.1 a (Finsupp.mem_support_iff.mpr hne))
        have hg0 : g a = 0 := by
          by_contra hne
          exact ha (hg.1 a (Finsupp.mem_support_iff.mpr hne))
        rw [hf0, hg0]
    have : Fintype ↥hEset.toFinset := FinsetCoe.fintype _
    exact Set.Finite.of_finite_image (Set.Finite.subset (Set.finite_range _) hsub) hinj
  have hSodd : {s : Finset OddIdx[d] | ∀ a ∈ s, a.1.1 ≤ N + 1}.Finite := by
    let img : Set (Set OddIdx[d]) :=
      (fun s : Finset OddIdx[d] => (↑s : Set OddIdx[d])) ''
        {s : Finset OddIdx[d] | ∀ a ∈ s, a.1.1 ≤ N + 1}
    have hsub : img ⊆ Set.powerset {a : OddIdx[d] | a.1.1 ≤ N + 1} := by
      rintro _ ⟨s, hs, rfl⟩
      intro a ha
      exact hs a ha
    have hinj : Set.InjOn (fun s : Finset OddIdx[d] => (↑s : Set OddIdx[d]))
        {s : Finset OddIdx[d] | ∀ a ∈ s, a.1.1 ≤ N + 1} := by
      intro s _ t _ h
      exact Finset.ext fun a => Set.ext_iff.mp h a
    exact Set.Finite.of_finite_image (Set.Finite.subset hOset.powerset hsub) hinj
  have hB : {β : M | wt β < ((N + 1 : ℕ) : ℝ)}.Finite := hfin _
  have hsub2 : {t : M × Idx[d] | coneBulkCoefficientLevel wt t.1 t.2 ≤ N} ⊆
      ({β : M | wt β < ((N + 1 : ℕ) : ℝ)} ×ˢ
        ({f : EvenIdx[d] →₀ ℕ | (∀ a ∈ f.support, a.1.1 ≤ N + 1) ∧ ∀ a, f a ≤ N} ×ˢ
          {s : Finset OddIdx[d] | ∀ a ∈ s, a.1.1 ≤ N + 1})) := by
    rintro ⟨β, e, o⟩ ht
    have hlevel : coneBulkCoefficientLevel wt β (e, o) ≤ N := ht
    obtain ⟨hβ, heven, hodd⟩ := coneBulkCoefficientLevel_surviving wt β (e, o)
    constructor
    · have h1 : ((coneBulkCoefficientLevel wt β (e, o) + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hlevel 1
      exact lt_of_lt_of_le hβ h1
    · constructor
      · constructor
        · intro a ha
          by_cases hcase : a.1.1 ≤ coneBulkCoefficientLevel wt β (e, o) + 1
          · have h2 : coneBulkCoefficientLevel wt β (e, o) + 1 ≤ N + 1 := by omega
            omega
          · push Not at hcase
            have h0 := (heven a).2 hcase
            exact absurd h0 (Finsupp.mem_support_iff.mp ha)
        · intro a
          show e a ≤ N
          by_cases hmem : a ∈ e.support
          · have h3 : ¬ coneBulkCoefficientLevel wt β (e, o) + 1 < a.1.1 := by
              intro hc
              have h0 := (heven a).2 hc
              exact Finsupp.mem_support_iff.mp hmem h0
            push Not at h3
            have h2 : e a < coneBulkCoefficientLevel wt β (e, o) + 1 := (heven a).1 h3
            omega
          · have h0 : e a = 0 := by
              by_contra hne
              exact hmem (Finsupp.mem_support_iff.mpr hne)
            rw [h0]
            exact Nat.zero_le _
      · intro a ha
        have h3 := hodd a ha
        omega
  exact hB.prod (hSeven.prod hSodd) |>.subset hsub2

open Classical in
/-- The cone-bulk coefficient of a scalar-times-curve-class-times-word monomial is the scalar at
its own pair. -/
theorem coneBulkCoefficient_monomial
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (s : S) (β₀ : M) (ν₀ : Idx[d]) (β : M) (ν : Idx[d]) :
    coneBulkCoefficient data β ν
        (Scal[data, s] * Curve[data, β₀] * Word[(fun a => Bulk[data, d, a]), ν₀]) =
      if (β, ν) = (β₀, ν₀) then s else 0 := by
  classical
  have hEtaE : ∀ a : EvenIdx[d], (⟨a.1, a.2⟩ : EvenIdx[d]) = a := fun a => Subtype.eta a a.2
  have hEtaO : ∀ a : OddIdx[d], (⟨a.1, a.2⟩ : OddIdx[d]) = a := fun a => Subtype.eta a a.2
  have hpow : ∀ (a : EvenIdx[d]) (n : ℕ),
      Bulk[data, d, a.1] ^ n =
        degreewiseCompletionCanonicalMap data.quotData
          ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] (((MvPolynomial.X a) ^ n) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)))) := by
    intro a n
    induction n with
    | zero => exact (degreewiseCompletionCanonicalMap data.quotData).map_one.symm
    | succ k ih =>
      rw [pow_succ (Bulk[data, d, a.1]) k, ih, ← map_mul, natBulkGenerator_of_even ℂ d a.1 a.2,
        hEtaE a]
      congr 1
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_succ]
  have hlistEven : ∀ L : List EvenIdx[d],
      (List.map (fun a => Bulk[data, d, a.1] ^ (Prod.fst ν₀) a) L).prod =
        degreewiseCompletionCanonicalMap data.quotData
          ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ]
            ((List.map (fun a => MvPolynomial.X a ^ (Prod.fst ν₀) a) L).prod ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)))) := by
    intro L
    induction L with
    | nil =>
      rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil]
      exact (degreewiseCompletionCanonicalMap data.quotData).map_one.symm
    | cons a L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, hpow]
      rw [← map_mul]
      congr 1
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hBulkO : ∀ a : OddIdx[d],
      Bulk[data, d, a.1] =
        degreewiseCompletionCanonicalMap data.quotData
          ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ]
            ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))) := fun a => by
    rw [natBulkGenerator_of_odd ℂ d a.1 a.2, hEtaO a]
  have hlistOdd : ∀ L : List OddIdx[d],
      (List.map (fun a => Bulk[data, d, a.1]) L).prod =
        degreewiseCompletionCanonicalMap data.quotData
          ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ]
            ((L.map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))).prod))) := by
    intro L
    induction L with
    | nil =>
      rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil]
      exact (degreewiseCompletionCanonicalMap data.quotData).map_one.symm
    | cons a L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, hBulkO]
      rw [← map_mul]
      congr 1
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hsorteven :
      (List.map (fun a => MvPolynomial.X a ^ (Prod.fst ν₀) a)
        (Finset.sort (Prod.fst ν₀).support)).prod =
        MvPolynomial.monomial (Prod.fst ν₀) (1 : ℂ) := by
    have hp : (Finset.sort (Prod.fst ν₀).support).Perm (Prod.fst ν₀).support.toList :=
      Finset.sort_perm_toList _ _
    rw [(hp.map _).prod_eq, Finset.prod_map_toList, MvPolynomial.prod_X_pow_eq_monomial]
  have hsortodd :
      (List.map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))
        (Finset.sort (Prod.snd ν₀))).prod =
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra (Prod.snd ν₀) := by
    have hfun : (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ))) =
        ExteriorAlgebra.ι ℂ ∘ (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) := by
      funext a
      rw [Finsupp.coe_basisSingleOne]
      rfl
    rw [hfun, ← List.map_map, Module.Basis.exteriorAlgebra_eq_prod_map_sort]
  have hw : Word[(fun a => Bulk[data, d, a]), ν₀] =
      degreewiseCompletionCanonicalMap data.quotData
        ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ]
          (MvPolynomial.monomial (Prod.fst ν₀) (1 : ℂ) ⊗ₜ[ℂ]
            (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra (Prod.snd ν₀))) := by
    have he := hlistEven (Finset.sort (Prod.fst ν₀).support)
    rw [hsorteven] at he
    have ho := hlistOdd (Finset.sort (Prod.snd ν₀))
    rw [hsortodd] at ho
    show (List.map (fun a => Bulk[data, d, a.1] ^ (Prod.fst ν₀) a)
          (Finset.sort (Prod.fst ν₀).support)).prod *
        (List.map (fun a => Bulk[data, d, a.1]) (Finset.sort (Prod.snd ν₀))).prod =
      degreewiseCompletionCanonicalMap data.quotData _
    rw [he, ho, ← map_mul]
    congr 1
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hprod : Scal[data, s] * Curve[data, β₀] *
      Word[(fun a => Bulk[data, d, a]), ν₀] =
      degreewiseCompletionCanonicalMap data.quotData
        ((s ⊗ₜ[ℂ] AddMonoidAlgebra.single β₀ (1 : ℂ)) ⊗ₜ[ℂ]
          (MvPolynomial.monomial (Prod.fst ν₀) (1 : ℂ) ⊗ₜ[ℂ]
            (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra
              (Prod.snd ν₀))) := by
    rw [hw]
    rw [← map_mul, ← map_mul]
    congr 1
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [hprod, finiteConeBulkCoefficientCanonical, coneTensorCoefficient_tmul]
  have htb :
      ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
          (Prod.fst ν₀, Prod.snd ν₀) =
        MvPolynomial.monomial (Prod.fst ν₀) (1 : ℂ) ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra (Prod.snd ν₀) := by
    rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
  have hrepr :
      ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr
          (MvPolynomial.monomial (Prod.fst ν₀) (1 : ℂ) ⊗ₜ[ℂ]
            (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra (Prod.snd ν₀)) ν =
        if ν₀ = ν then (1 : ℂ) else 0 := by
    rw [← htb, Module.Basis.repr_self_apply]
  have hcoeff : (AddMonoidAlgebra.single β₀ (1 : ℂ)).coeff β = if β = β₀ then (1 : ℂ) else 0 := by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : β = β₀
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]
  rw [hrepr, hcoeff]
  by_cases hν : ν₀ = ν
  · by_cases hβ : β = β₀
    · rw [ite_eq_left hν, ite_eq_left hβ, one_smul, one_smul, ite_eq_left (Prod.ext hβ hν.symm)]
    · rw [ite_eq_left hν, ite_eq_right hβ, zero_smul, one_smul,
        ite_eq_right (fun h => hβ (Prod.ext_iff.mp h).1)]
  · rw [ite_eq_right hν, zero_smul, ite_eq_right (fun h => hν (Prod.ext_iff.mp h).2.symm)]

/-- In the topology of the completion every element is the sum, over the curve classes and the bulk
monomials, of coefficient times curve monomial times bulk word. -/
theorem hasSum_coneBulk_monomials
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (hfin : ∀ c : ℝ, {β | wt β < c}.Finite) (x : coneBulkCompletedAlgebra data) :
    letI : TopologicalSpace (coneBulkCompletedAlgebra data) :=
      degreewiseCompletionTopology data.quotData
    HasSum (fun t : M × Idx[d] => Scal[data,coneBulkCoefficient data t.1 t.2 x] * Curve[data,t.1] *
      Word[(fun a => Bulk[data,d,a]),t.2]) x := by
  classical
  set f := fun t : M × Idx[d] => Scal[data, coneBulkCoefficient data t.1 t.2 x] *
    Curve[data, t.1] * Word[(fun a => Bulk[data, d, a]), t.2] with hf_def
  show Tendsto (fun s : Finset (M × Idx[d]) => ∑ t ∈ s, f t) Filter.atTop
    (@nhds _ (degreewiseCompletionTopology data.quotData) x)
  rw [degreewiseCompletionTopology_eq_iInf data.quotData, nhds_iInf, Filter.tendsto_iInf]
  intro n
  let _ : TopologicalSpace (∀ w : ℤ, (data.quotData.quotientTower w).obj (Opposite.op n)) := ⊥
  rw [nhds_induced, Filter.tendsto_comap_iff]
  have hfinset := finite_coneBulkCoefficientLevel_le (wt := wt) (d := d) hfin (n + 2)
  set T := hfinset.toFinset with hTdef
  have hTmem : ∀ t : M × Idx[d], t ∈ T ↔ coneBulkCoefficientLevel wt t.1 t.2 ≤ n + 2 := fun t => by
    rw [hTdef, Set.Finite.mem_toFinset]
    exact Iff.rfl
  refine (tendsto_const_nhds (x := fun w =>
    (data.quotData.quotientTower w).limπ n (degreewiseCompletionComponent data.quotData x w))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop T] with m hm
  funext w
  have hcoef : ∀ (β : M) (ν : Idx[d]), coneBulkCoefficientLevel wt β ν ≤ n + 2 →
      coneBulkCoefficient data β ν (x - ∑ t ∈ m,
        Scal[data, coneBulkCoefficient data t.1 t.2 x] * Curve[data, t.1] *
          Word[(fun a => Bulk[data, d, a]), t.2]) = 0 := by
    intro β ν hL
    have hmem : (β, ν) ∈ m := hm ((hTmem (β, ν)).2 hL)
    rw [map_sub, map_sum]
    rw [Finset.sum_congr rfl (fun t' _ =>
      coneBulkCoefficient_monomial data (coneBulkCoefficient data t'.1 t'.2 x) t'.1 t'.2 β ν)]
    rw [Finset.sum_ite_eq, ite_eq_left hmem]
    exact sub_self _
  have hy := degreewiseCompletionComponent_limπ_eq_zero_of_coneBulkCoefficient_eq_zero
    data n _ hcoef w
  have hyx : x = (x - ∑ t ∈ m, Scal[data, coneBulkCoefficient data t.1 t.2 x] *
      Curve[data, t.1] * Word[(fun a => Bulk[data, d, a]), t.2]) +
      ∑ t ∈ m, Scal[data, coneBulkCoefficient data t.1 t.2 x] * Curve[data, t.1] *
        Word[(fun a => Bulk[data, d, a]), t.2] := by
    abel
  rw [hyx, degreewiseCompletionComponent_add, map_add, hy, zero_add]
  rfl

end HodgeAtoms
