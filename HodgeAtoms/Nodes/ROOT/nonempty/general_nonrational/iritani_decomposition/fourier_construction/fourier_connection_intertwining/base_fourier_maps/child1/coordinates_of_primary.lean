module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_laurent_bulk_coefficient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.exists_of_scalar_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.bulk_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.quantum_poincare_degree
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_laurent_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.Parity

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {a : ℕ // 0 < a}
local notation "BulkIdx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- Given a `FourierChartFactors` `Q` on a cone `cone` and an abstract cone-bulk completion `data`
over `blowupLaurent ℂ r`, construct a family of homogeneous `z`-free coordinates
`u : Fin (L + 1) → A` whose Laurent coefficients are supported on images of `(l₀, m₀)` with
`l₀ ∈ cone` and good `m₀`, and whose Fourier-Laurent bulk coefficients recover `Q.primary` under
`FourierCoefficientReindex` along the blowup substitution map. -/
theorem coordinates_of_primary
    (Y : SmoothProjectiveComplexVariety)
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (r : ℕ) (hr : 2 ≤ r)
    {A0 : Type} [AddCommGroup A0]
    (QW : AddSubmonoid (A0 × (Fin 3 → ℤ)))
    (cone : Set (A0 × (Fin 3 → ℤ)))
    (wt : (A0 × (Fin 3 → ℤ)) →+ ℤ)
    (degM : QW →+ ℤ) (eQ : QW →+ ℝ)
    (hfin : ∀ B : ℝ, {b : QW | eQ b < B}.Finite)
    {J : Type} [LinearOrder J] (enum : J ≃ Pos) (db : Pos → ℕ)
    (bulkWeight : J → ℤ) :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).commRing
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).algebra
    ∀ (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).carrier
        (blowupLaurent ℂ (r : ℤ)).grading QW degM eQ db)
      {A : Type} [Ring A] [Algebra ℂ A]
      (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
      (parity : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (_hG : IsActualConeBulkStructure data e grading parity F),
      let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
      let sub := blowupSubstitutionCoordinates A0 s
      let la : (A0 × (Fin 3 → ℤ)) → (A0 × (Fin 3 → ℤ)) × ℤ := fun l => (sub.1 l, sub.2 l)
      (∀ l ∈ cone, sub.1 l ∈ QW) →
      (∀ l, wt (sub.1 l) + sub.2 l * (if Even (r : ℤ) then -2 else -1) = wt l) →
      (∀ l, Even (wt l)) →
      (∀ b : QW, degM b = wt b.1) →
      (∀ a : J, bulkWeight a = 2 - (db (enum a) : ℤ)) →
      ∀ (Q : FourierChartFactors (ComplexPoint Y.over) (A0 × (Fin 3 → ℤ)) J cone wt bulkWeight),
        ∃ u : Fin (L + 1) → A,
          (∀ i, u i ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2))) ∧
          (∀ i b nu j k, 0 < j →
            (blowupLaurent ℂ (r : ℤ)).presentation.coefficient j k
              (coneBulkCoefficient data b nu (e (u i))) = 0) ∧
          (∀ i b nu k,
            (blowupLaurent ℂ (r : ℤ)).presentation.coefficient 0 k
              (coneBulkCoefficient data b nu (e (u i))) ≠ 0 →
            ∃ (l₀ : A0 × (Fin 3 → ℤ)) (m₀ : J →₀ ℕ),
              l₀ ∈ cone ∧ (∀ a, Odd (db (enum a)) → m₀ a ≤ 1) ∧
              sub.1 l₀ = b.1 ∧ sub.2 l₀ = k ∧
              embedBulkIndex db enum.toEmbedding m₀ = nu ∧
              (deg i : ℤ) + wt l₀ + m₀.sum (fun a n => (n : ℤ) * bulkWeight a) = 2) ∧
          FourierCoefficientReindex la Q.primary (fun l m =>
            ∑ i, (if hl : l.1 ∈ QW then
              fourierLaurentBulkCoefficient (r : ℤ) enum data (e (u i)) ⟨l.1, hl⟩ l.2 m
            else 0) •
              (DirectSum.congrLinearEquiv fun n =>
                (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv)
                ((quantumPoincareBasis Y φ).1 i)) := by
  classical
  let : CommRing (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).commRing
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).algebra
  intro data A _ _ e grading _ parity F hG s sub la hcone_sub hwt_sub hwt_even hdegM hbulk Q
  let compare := DirectSum.congrLinearEquiv fun n =>
    (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
  let eB : Module.Basis (Fin (L + 1)) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    (quantumPoincareBasis Y φ).1.map compare
  have heB_deg : ∀ (j : Fin (L + 1)) (q : ℕ), q ≠ deg j → (eB j) q = 0 := by
    intro j q hq
    change (compare ((quantumPoincareBasis Y φ).1 j)) q = 0
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply,
      quantumPoincareBasis_fst_degree_zero Y φ deg hφ j q hq, map_zero]
  have hF1 : ∀ (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (i : Fin (L + 1)),
      eB.repr y i ≠ 0 → y (deg i) ≠ 0 := by
    intro y i hne hy0
    apply hne
    let Si : Finset (Fin (L + 1)) := Finset.univ.filter (fun j => deg j = deg i)
    have hsum_apply : ∀ (t : Finset (Fin (L + 1)))
        (f : Fin (L + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        (∑ j ∈ t, f j) (deg i) = ∑ j ∈ t, (f j) (deg i) := by
      intro t f
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha _ => simp
    have hcomp_sum : ∑ j ∈ Si, eB.repr y j • (eB j) (deg i) = 0 := by
      have h1 : (∑ j : Fin (L + 1), eB.repr y j • eB j) (deg i) = y (deg i) :=
        congrArg (fun z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ => z (deg i))
          (eB.sum_repr y)
      rw [hy0, hsum_apply] at h1
      rw [← h1]
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin (L + 1) => deg j = deg i) Finset.univ)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [DirectSum.smul_apply]
      · intro j _ hjSi
        have hne_deg : deg i ≠ deg j := by
          intro heq
          exact hjSi (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩)
        rw [DirectSum.smul_apply, heB_deg j (deg i) hne_deg, smul_zero]
    have hvec_zero : ∑ j ∈ Si, eB.repr y j • eB j = 0 := by
      have heB_of : ∀ j ∈ Si, eB j = DirectSum.of _ (deg i) ((eB j) (deg i)) := by
        intro j hj
        have hdj : deg j = deg i := (Finset.mem_filter.mp hj).2
        ext q
        by_cases hq : q = deg i
        · subst hq; simp
        · rw [heB_deg j q (by rwa [hdj]), DirectSum.of_eq_of_ne (deg i) q _ hq]
      calc
        ∑ j ∈ Si, eB.repr y j • eB j
            = ∑ j ∈ Si, eB.repr y j • DirectSum.of _ (deg i) ((eB j) (deg i)) :=
              Finset.sum_congr rfl fun j hj => by
                conv_lhs => rw [heB_of j hj]
        _ = ∑ j ∈ Si, DirectSum.of _ (deg i) (eB.repr y j • (eB j) (deg i)) :=
              Finset.sum_congr rfl fun j _ => (DirectSum.of_smul _ _ _ _).symm
        _ = DirectSum.of _ (deg i) (∑ j ∈ Si, eB.repr y j • (eB j) (deg i)) :=
              (map_sum (DirectSum.of _ (deg i)) _ _).symm
        _ = 0 := by rw [hcomp_sum, map_zero]
    have hrepr0 := congrArg (fun z => eB.repr z i) hvec_zero
    rw [map_zero, map_sum, Finsupp.finsetSum_apply, Finsupp.zero_apply] at hrepr0
    have hiSi : i ∈ Si := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    rw [Finset.sum_eq_single i] at hrepr0
    · simpa [eB.repr_self] using hrepr0
    · intro j _ hji
      rw [map_smul, Finsupp.smul_apply, eB.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji),
        smul_zero]
    · intro hi
      exact absurd hiSi hi
  have hodd_iff : ∀ a : J, Odd (bulkWeight a) ↔ Odd (db (enum a)) := by
    intro a
    rw [hbulk a]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(-k).toNat, ?_⟩
      omega
    · rintro ⟨k, hk⟩
      refine ⟨-(k : ℤ), ?_⟩
      omega
  have hF2 : ∀ (l : A0 × (Fin 3 → ℤ)) (m : J →₀ ℕ) (i : Fin (L + 1)),
      eB.repr (Q.primary l m) i ≠ 0 →
      l ∈ cone ∧ (∀ a, Odd (db (enum a)) → m a ≤ 1) ∧
        (deg i : ℤ) + wt l + m.sum (fun a n => (n : ℤ) * bulkWeight a) = 2 := by
    intro l m i hne
    have hp_ne : Q.primary l m ≠ 0 := by
      intro h0
      exact hne (by rw [h0, map_zero, Finsupp.zero_apply])
    have hsupp : ¬ (l ∉ cone ∨ ∃ a, Odd (bulkWeight a) ∧ 1 < m a) :=
      fun h => hp_ne (Q.support l m h).1
    push Not at hsupp
    refine ⟨hsupp.1, fun a ha => ?_, ?_⟩
    · have hle := hsupp.2 a ((hodd_iff a).mpr ha)
      omega
    · exact Q.primary_degree l m (deg i) (hF1 (Q.primary l m) i hne)
  have hs_ne : (s : ℤ) ≠ 0 := by
    have hcast := ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
    change ((s : ℕ) : ℤ) = _ at hcast
    split_ifs at hcast <;> omega
  have hla_inj : Function.Injective la := blowupSubstitution_pair_injective s hs_ne
  let sign : (J →₀ ℕ) → ℂ := fun m =>
    ((bulkKoszulSign (fun b : Pos => (db b : ℤ))
      (enum ∘ (m.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ)
  have hsign_sq : ∀ m : J →₀ ℕ, sign m * sign m = 1 := by
    intro m
    dsimp only [sign]
    rw [← Int.cast_mul, bulkKoszulSignEnumSortMulSelf enum db m, Int.cast_one]
  let Good : (J →₀ ℕ) → Prop := fun m => ∀ a, Odd (db (enum a)) → m a ≤ 1
  let v : Fin (L + 1) → QW → BulkIdx[db] → ℤ → ℂ := fun i b nu k =>
    if h : ∃ l : A0 × (Fin 3 → ℤ), ∃ m : J →₀ ℕ,
        Good m ∧ la l = (b.1, k) ∧ embedBulkIndex db enum.toEmbedding m = nu then
      let l := Classical.choose h
      let m := Classical.choose (Classical.choose_spec h)
      sign m * eB.repr (Q.primary l m) i
    else 0
  have hv_apply : ∀ (i : Fin (L + 1)) (b : QW) (nu : BulkIdx[db]) (k : ℤ)
      (l₀ : A0 × (Fin 3 → ℤ)) (m₀ : J →₀ ℕ),
      Good m₀ → la l₀ = (b.1, k) → embedBulkIndex db enum.toEmbedding m₀ = nu →
      v i b nu k = sign m₀ * eB.repr (Q.primary l₀ m₀) i := by
    intro i b nu k l₀ m₀ hm₀ hla₀ hnu₀
    have hex : ∃ l : A0 × (Fin 3 → ℤ), ∃ m : J →₀ ℕ,
        Good m ∧ la l = (b.1, k) ∧ embedBulkIndex db enum.toEmbedding m = nu :=
      ⟨l₀, m₀, hm₀, hla₀, hnu₀⟩
    dsimp only [v]
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hl_eq : Classical.choose hex = l₀ := hla_inj (hspec.2.1.trans hla₀.symm)
    have hm_eq : Classical.choose (Classical.choose_spec hex) = m₀ :=
      bulkIndexEmbedInjectiveOnGood enum db hspec.1 hm₀ (hspec.2.2.trans hnu₀.symm)
    rw [hm_eq, hl_eq]
  have hdu : (if Even (r : ℤ) then (-2 : ℤ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  have hF4 : ∀ (i : Fin (L + 1)) (b : QW) (nu : BulkIdx[db]) (k : ℤ),
      v i b nu k ≠ 0 →
      k * (if Even (r : ℤ) then -2 else -1) + degM b +
          (CountableSuperPolynomialAlgebra.monomialBidegree db nu).1 = 2 - (deg i : ℤ) ∧
        (CountableSuperPolynomialAlgebra.monomialBidegree db nu).2 = ((deg i : ℤ) : ZMod 2) := by
    intro i b nu k hne
    dsimp only [v] at hne
    split_ifs at hne with hex
    · set l := Classical.choose hex
      set m := Classical.choose (Classical.choose_spec hex)
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      have hrepr_ne : eB.repr (Q.primary l m) i ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have ⟨_, _, hdeg_eq⟩ := hF2 l m i hrepr_ne
      have hbideg := bulkIndexEmbedMonomialBidegree enum db hspec.1
      rw [hspec.2.2] at hbideg
      have hsum_eq : m.sum (fun a n => (n : ℤ) * bulkWeight a) =
          (CountableSuperPolynomialAlgebra.monomialBidegree db nu).1 := by
        rw [hbideg]
        dsimp only
        exact Finsupp.sum_congr fun a _ => by rw [hbulk a]
      have hsub1 : sub.1 l = b.1 := congrArg Prod.fst hspec.2.1
      have hsub2 : sub.2 l = k := congrArg Prod.snd hspec.2.1
      have hwt_l : k * (if Even (r : ℤ) then -2 else -1) + degM b = wt l := by
        rw [hdegM b, ← hsub1, ← hsub2, add_comm]
        exact hwt_sub l
      refine ⟨?_, ?_⟩
      · linarith
      · have hcast_eq := congrArg (Int.cast : ℤ → ZMod 2) hdeg_eq
        simp only [Int.cast_add, Int.cast_ofNat] at hcast_eq
        have h2zero : (2 : ZMod 2) = 0 := by decide
        have hwt0 : (wt l : ZMod 2) = 0 := by
          rcases hwt_even l with ⟨t, ht⟩
          rw [ht]
          push_cast
          ring_nf
          simp [h2zero]
        have hbulk_cast : ((m.sum (fun a n => (n : ℤ) * bulkWeight a) : ℤ) : ZMod 2) =
            (CountableSuperPolynomialAlgebra.monomialBidegree db nu).2 := by
          rw [hbideg]
          dsimp only
          rw [Finsupp.sum, Finsupp.sum, Int.cast_sum, Nat.cast_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hbulk a]
          push_cast
          have hneg : ∀ z : ZMod 2, -z = z := by decide
          rw [h2zero, zero_sub, hneg]
        rw [hwt0, add_zero, hbulk_cast, h2zero] at hcast_eq
        have hadd0 : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
        exact hadd0 _ _ hcast_eq
    · exact absurd rfl hne
  have hex_u : ∀ i : Fin (L + 1), ∃ x : A,
      x ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2)) ∧
      ∀ b nu j k, (blowupLaurent ℂ (r : ℤ)).presentation.coefficient j k
        (coneBulkCoefficient data b nu (e x)) = if j = 0 then v i b nu k else 0 :=
    fun i => exists_coneBulk_of_scalarFamily hdu (blowupLaurent ℂ (r : ℤ)) data hfin e grading
      parity F hG (2 - (deg i : ℤ)) ((deg i : ℤ) : ZMod 2) (v i) (hF4 i)
  let u : Fin (L + 1) → A := fun i => (hex_u i).choose
  have hu_mem : ∀ i, u i ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2)) :=
    fun i => (hex_u i).choose_spec.1
  have hu_coeff : ∀ i b nu j k,
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient j k
        (coneBulkCoefficient data b nu (e (u i))) = if j = 0 then v i b nu k else 0 :=
    fun i => (hex_u i).choose_spec.2
  refine ⟨u, hu_mem, ?_, ?_, ?_⟩
  · intro i b nu j k hj
    rw [hu_coeff i b nu j k, ite_eq_right (Nat.ne_of_gt hj)]
  · intro i b nu k hne
    rw [hu_coeff i b nu 0 k, ite_eq_left rfl] at hne
    dsimp only [v] at hne
    split_ifs at hne with hex
    · set l₀ := Classical.choose hex
      set m₀ := Classical.choose (Classical.choose_spec hex)
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      have hrepr_ne : eB.repr (Q.primary l₀ m₀) i ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have ⟨hl₀, hm₀, hdeg_eq⟩ := hF2 l₀ m₀ i hrepr_ne
      exact ⟨l₀, m₀, hl₀, hm₀, congrArg Prod.fst hspec.2.1, congrArg Prod.snd hspec.2.1,
        hspec.2.2, hdeg_eq⟩
    · exact absurd rfl hne
  · have hfibre_fin : ∀ l m, {l₀ : A0 × (Fin 3 → ℤ) | la l₀ = l ∧ Q.primary l₀ m ≠ 0}.Finite := by
      intro l m
      refine (Set.Subsingleton.finite (s := {l₀ | la l₀ = l}) ?_).subset (fun _ h => h.1)
      intro x hx y hy
      exact hla_inj (hx.trans hy.symm)
    obtain ⟨out, hout⟩ := fourierCoefficientReindex_exists_of_fibre_finite hfibre_fin
    have hdom_eq : ∀ m : J →₀ ℕ,
        ((Finsupp.domCongr enum m).subtypeDomain (fun b => Even (db b)),
          (Finsupp.domCongr enum m).support.subtype (fun b => Odd (db b))) =
        embedBulkIndex db enum.toEmbedding m := by
      intro m
      rw [embedBulkIndex_eq]
      have hm_eq : Finsupp.domCongr enum m = Finsupp.mapDomain enum.toEmbedding m := by
        ext a
        obtain ⟨j, rfl⟩ := enum.surjective a
        rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
        change m j = Finsupp.mapDomain enum.toEmbedding m (enum.toEmbedding j)
        rw [Finsupp.mapDomain_apply_of_injective enum.toEmbedding.injective]
      rw [hm_eq]
    have hout_eq : out = fun l m =>
        ∑ i, (if hl : l.1 ∈ QW then
          fourierLaurentBulkCoefficient (r : ℤ) enum data (e (u i)) ⟨l.1, hl⟩ l.2 m
        else 0) • compare ((quantumPoincareBasis Y φ).1 i) := by
      funext l m
      by_cases hex : ∃ l₀, la l₀ = l
      · obtain ⟨l₀, rfl⟩ := hex
        rw [fourierCoefficientReindex_apply_of_injective hout hla_inj l₀ m]
        by_cases hbad : ∃ j, Odd (db (enum j)) ∧ 1 < m j
        · have hQ0 : Q.primary l₀ m = 0 := by
            obtain ⟨j, hjodd, hjm⟩ := hbad
            exact (Q.support l₀ m (Or.inr ⟨j, (hodd_iff j).mpr hjodd, hjm⟩)).1
          rw [hQ0]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hl : (la l₀).1 ∈ QW
          · rw [dite_eq_left hl, fourierLaurentBulkCoefficient_def]
            dsimp only
            rw [ite_eq_left hbad, zero_smul]
          · rw [dite_eq_right hl, zero_smul]
        · have hgood : Good m := by
            intro a ha
            have hnot : ¬ (1 < m a) := fun hlt => hbad ⟨a, ha, hlt⟩
            omega
          by_cases hcone : l₀ ∈ cone
          · have hl : sub.1 l₀ ∈ QW := hcone_sub l₀ hcone
            have hterm : ∀ i,
                (if hl' : (la l₀).1 ∈ QW then
                  fourierLaurentBulkCoefficient (r : ℤ) enum data (e (u i))
                    ⟨(la l₀).1, hl'⟩ (la l₀).2 m
                else 0) = eB.repr (Q.primary l₀ m) i := by
              intro i
              rw [dite_eq_left hl, fourierLaurentBulkCoefficient_def]
              dsimp only
              rw [ite_eq_right hbad, hdom_eq m,
                hu_coeff i ⟨sub.1 l₀, hl⟩ (embedBulkIndex db enum.toEmbedding m) 0 (sub.2 l₀),
                ite_eq_left rfl, hv_apply i ⟨sub.1 l₀, hl⟩ (embedBulkIndex db enum.toEmbedding m)
                  (sub.2 l₀) l₀ m hgood rfl rfl]
              change sign m * (sign m * eB.repr (Q.primary l₀ m) i) = eB.repr (Q.primary l₀ m) i
              rw [← mul_assoc, hsign_sq m, one_mul]
            symm
            calc
              ∑ i, (if hl' : (la l₀).1 ∈ QW then
                  fourierLaurentBulkCoefficient (r : ℤ) enum data (e (u i))
                    ⟨(la l₀).1, hl'⟩ (la l₀).2 m
                else 0) • compare ((quantumPoincareBasis Y φ).1 i)
                  = ∑ i, eB.repr (Q.primary l₀ m) i • eB i :=
                    Finset.sum_congr rfl fun i _ => by rw [hterm i]; rfl
              _ = Q.primary l₀ m := eB.sum_repr (Q.primary l₀ m)
          · have hQ0 : Q.primary l₀ m = 0 := (Q.support l₀ m (Or.inl hcone)).1
            rw [hQ0]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hl : (la l₀).1 ∈ QW
            · rw [dite_eq_left hl, fourierLaurentBulkCoefficient_def]
              dsimp only
              rw [ite_eq_right hbad, hdom_eq m,
                hu_coeff i ⟨sub.1 l₀, hl⟩ (embedBulkIndex db enum.toEmbedding m) 0 (sub.2 l₀),
                ite_eq_left rfl, hv_apply i ⟨sub.1 l₀, hl⟩ (embedBulkIndex db enum.toEmbedding m)
                  (sub.2 l₀) l₀ m hgood rfl rfl, hQ0, map_zero, Finsupp.zero_apply,
                mul_zero, mul_zero, zero_smul]
            · rw [dite_eq_right hl, zero_smul]
      · rw [fourierCoefficientReindex_eq_zero hout l m (fun l₀ h => absurd ⟨l₀, h⟩ hex)]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hl : l.1 ∈ QW
        · rw [dite_eq_left hl, fourierLaurentBulkCoefficient_def]
          dsimp only
          by_cases hbad : ∃ j, Odd (db (enum j)) ∧ 1 < m j
          · rw [ite_eq_left hbad, zero_smul]
          · rw [ite_eq_right hbad, hdom_eq m,
              hu_coeff i ⟨l.1, hl⟩ (embedBulkIndex db enum.toEmbedding m) 0 l.2,
              ite_eq_left rfl]
            have hv0 : v i ⟨l.1, hl⟩ (embedBulkIndex db enum.toEmbedding m) l.2 = 0 := by
              dsimp only [v]
              refine dite_eq_right ?_
              rintro ⟨l₀, -, -, hla₀, -⟩
              exact hex ⟨l₀, hla₀.trans (Prod.eta l)⟩
            rw [hv0, mul_zero, zero_smul]
        · rw [dite_eq_right hl, zero_smul]
    exact hout_eq ▸ hout

end HodgeAtoms
