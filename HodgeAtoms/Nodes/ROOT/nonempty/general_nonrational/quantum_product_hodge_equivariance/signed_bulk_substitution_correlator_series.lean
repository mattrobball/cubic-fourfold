module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_bulk_linear_substitution_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_bulk_linear_substitution_coefficient.api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
import Mathlib.Data.Multiset.Interval
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.GroupAction.Embedding
public import Mathlib.Topology.Order.WithTop
import TauCeti.Data.Nat.Factorial.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- In the `z`-adjoined signed bulk series ring over a `ℤ`-graded commutative `𝕜`-algebra with
vanishing odd pieces, the increasing ordered product of powers of the bulk coordinates for an
admissible profile `P` is the unit monomial in degree `d(P)` at the embedded profile `P`. -/
theorem zBulkSeries_coord_normal
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ v : ℤ, Odd v → pieces v = ⊥)
    (hParity : ∀ j : J, (d j : ZMod 2) = ε j)
    (P : J →₀ ℕ) (hP : ∀ j, ε j = 1 → P j ≤ 1) :
    let dz : WithBot J → ℤ := fun j => Option.elim j 2 d
    let εz : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
    let zFamily : ℤ → Type _ := fun w =>
      ∀ I : {I : WithBot J →₀ ℕ // ∀ j, εz j = 1 → I j ≤ 1}, pieces (w - Finsupp.weight dz I.1)
    let coordinate := (zBulkSeriesOperations (𝕜 := 𝕜) (R := R) pieces d ε hEven hParity).2.1
    let embed : J ↪ WithBot J := ⟨fun j => (j : WithBot J), WithBot.coe_injective⟩
    ∃ v : zFamily (Finsupp.weight d P),
      (((Finset.univ.sort).map fun i : J => coordinate (i : WithBot J) ^ P i).prod :
        DirectSum ℤ zFamily) = DirectSum.of zFamily (Finsupp.weight d P) v ∧
      ∀ L, (v L : R) = if L.1 = P.embDomain embed then 1 else 0 := by
  classical
  intro dz εz zFamily coordinate embed
  have hParityZ : ∀ j, (dz j : ZMod 2) = εz j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let G := signedCoefficientFamily (𝕜 := 𝕜) (R := R) pieces dz εz hEven hParityZ
  let : ∀ w, AddCommGroup (zFamily w) := fun _ => Pi.addCommGroup
  let completion := gradedCompletionIdentification_coefficientRing (𝕜 := 𝕜) (R := R) pieces dz εz hEven hParityZ
  let : DirectSum.GRing zFamily := completion.choose
  have hmul := completion.choose_spec.1
  let scalars := completion.choose_spec.2.1
  let ι : R →+* DirectSum ℤ zFamily := scalars.choose
  have hι := scalars.choose_spec.1
  let zeroIndex : {I : WithBot J →₀ ℕ // ∀ j, εz j = 1 → I j ≤ 1} :=
    ⟨0, by intro j _; simp⟩
  let coord (j : J) : DirectSum ℤ zFamily := coordinate (j : WithBot J)
  have hof_cast : ∀ {u v : ℤ} (h : u = v) (f : zFamily u),
      DirectSum.of zFamily u f = DirectSum.of zFamily v (h ▸ f) := by
    rintro u _ rfl f; rfl
  have hval_cast : ∀ {u v : ℤ} (h : u = v) (f : zFamily u) (L),
      ((h ▸ f : zFamily v) L : R) = (f L : R) := by
    rintro u _ rfl f L; rfl
  have hof_mul_of : ∀ (u v : ℤ) (fu : zFamily u) (fv : zFamily v),
      DirectSum.of zFamily u fu * DirectSum.of zFamily v fv =
        DirectSum.of zFamily (u + v) (G.2.2.2.2.2 u v fu fv) := by
    intro u v fu fv
    rw [DirectSum.of_mul_of, hmul]
  have h1_of : (1 : DirectSum ℤ zFamily) =
      DirectSum.of zFamily 0
        (Pi.single zeroIndex ⟨1, by simpa [zeroIndex] using SetLike.one_mem_graded pieces⟩) := by
    have h := hι 0 ⟨1, SetLike.one_mem_graded pieces⟩
    simpa [zeroIndex] using h
  have hcoord_homog : ∀ j : J, ∃ v : zFamily (d j),
      coord j = DirectSum.of zFamily (d j) v ∧
      ∀ L, (v L : R) = if L.1 = Finsupp.single (j : WithBot J) 1 then 1 else 0 := by
    intro j
    refine ⟨fun L => if hL : L.1 = Finsupp.single (j : WithBot J) 1 then
      ⟨1, by
        rw [hL, Finsupp.weight_single, one_smul]
        change (1 : R) ∈ pieces (d j - d j)
        rw [sub_self]
        exact SetLike.one_mem_graded pieces⟩
      else 0, rfl, ?_⟩
    intro L
    dsimp only
    split_ifs <;> rfl
  have hpow : ∀ (x : J) (k : ℕ), (ε x = 1 → k ≤ 1) →
      ∃ v : zFamily ((k : ℤ) * d x),
        coord x ^ k = DirectSum.of zFamily ((k : ℤ) * d x) v ∧
        ∀ L, (v L : R) = if L.1 = Finsupp.single (x : WithBot J) k then 1 else 0 := by
    intro x k hk
    induction k with
    | zero =>
      have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) * d x := by simp
      refine ⟨h0 ▸ Pi.single zeroIndex ⟨1, by simpa [zeroIndex] using SetLike.one_mem_graded pieces⟩,
        by rw [pow_zero, h1_of]; exact hof_cast h0 _, fun L => ?_⟩
      rw [hval_cast h0, Finsupp.single_zero]
      by_cases hL : L.1 = 0
      · have hLeq : L = zeroIndex := Subtype.ext hL
        subst hLeq
        simp only [zeroIndex, ↓reduceIte, Pi.single_eq_same]
      · have hLne : L ≠ zeroIndex := fun h => hL (congrArg Subtype.val h)
        simp only [hL, ↓reduceIte, Pi.single_eq_of_ne hLne]
        rfl
    | succ k ih =>
      obtain ⟨vk, hvk, hvk_val⟩ := ih (fun hx => by have := hk hx; omega)
      obtain ⟨v1, hv1, hv1_val⟩ := hcoord_homog x
      have hdeg : d x + (k : ℤ) * d x = ((k + 1 : ℕ) : ℤ) * d x := by push_cast; ring
      have hmul_val : ∀ L : {I : WithBot J →₀ ℕ // ∀ j, εz j = 1 → I j ≤ 1},
          (G.2.2.2.2.2 (d x) ((k : ℤ) * d x) v1 vk L : R) =
            if L.1 = Finsupp.single (x : WithBot J) (k + 1) then 1 else 0 := by
        intro L
        dsimp only [G, signedCoefficientFamily]
        rw [Submodule.coe_sum]
        by_cases hL : L.1 = Finsupp.single (x : WithBot J) (k + 1)
        · simp only [hL, ↓reduceIte]
          have hle : Finsupp.single (x : WithBot J) 1 ≤ L.1 := by
            rw [hL]
            intro z
            by_cases hz : z = (x : WithBot J)
            · subst hz; simp
            · simp [hz]
          have hsub : Finsupp.single (x : WithBot J) (k + 1) - Finsupp.single (x : WithBot J) 1 =
              Finsupp.single (x : WithBot J) k := by
            ext z
            rw [Finsupp.tsub_apply]
            by_cases hz : z = (x : WithBot J)
            · subst hz; simp
            · simp [hz]
          rw [Finset.sum_eq_single ⟨Finsupp.single (x : WithBot J) 1, Finset.mem_Iic.mpr hle⟩]
          · simp only [hv1_val, ↓reduceIte, hL, hsub, hvk_val, mul_one]
            have hexp : (∑ i : WithBot J, ∑ j : WithBot J,
                if j < i then (εz i).val * (εz j).val *
                  (Finsupp.single (x : WithBot J) 1) i * (Finsupp.single (x : WithBot J) k) j
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
              split_ifs with hji
              · by_cases hi : i = (x : WithBot J)
                · subst hi
                  by_cases hj : j = (x : WithBot J)
                  · subst hj; exact (lt_irrefl _ hji).elim
                  · simp [hj]
                · simp [hi]
              · rfl
            rw [hexp, pow_zero, one_smul]
          · intro b _ hb
            have hbne : b.1 ≠ Finsupp.single (x : WithBot J) 1 := fun h => hb (Subtype.ext h)
            simp [hv1_val, hbne]
          · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
        · simp only [hL, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hb : b.1 = Finsupp.single (x : WithBot J) 1
          · have hsubne : L.1 - Finsupp.single (x : WithBot J) 1 ≠ Finsupp.single (x : WithBot J) k := by
              intro hsub
              apply hL
              have hadd := add_tsub_cancel_of_le (Finset.mem_Iic.mp b.2)
              rw [hb] at hadd
              rw [← hadd, hsub, ← Finsupp.single_add, add_comm]
            simp [hv1_val, hb, hvk_val, hsubne]
          · simp [hv1_val, hb]
      refine ⟨hdeg ▸ G.2.2.2.2.2 (d x) ((k : ℤ) * d x) v1 vk, ?_, ?_⟩
      · rw [pow_succ', hvk, hv1, hof_mul_of]
        exact hof_cast hdeg _
      · intro L
        rw [hval_cast hdeg]
        exact hmul_val L
  have hlist : ∀ (Ls : List J), Ls.Pairwise (· < ·) →
      ∃ v : zFamily ((Ls.map fun i : J => (P i : ℤ) * d i).sum),
        (Ls.map fun i : J => coord i ^ P i).prod =
          DirectSum.of zFamily ((Ls.map fun i : J => (P i : ℤ) * d i).sum) v ∧
        ∀ L, (v L : R) =
          if L.1 = (Ls.map fun i : J => Finsupp.single (i : WithBot J) (P i)).sum then 1 else 0 := by
    intro Ls
    induction Ls with
    | nil =>
      intro _
      refine ⟨Pi.single zeroIndex ⟨1, by simpa [zeroIndex] using SetLike.one_mem_graded pieces⟩,
        by simp only [List.map_nil, List.prod_nil]; exact h1_of, fun L => ?_⟩
      simp only [List.map_nil, List.sum_nil]
      by_cases hL : L.1 = 0
      · have hLeq : L = zeroIndex := Subtype.ext hL
        subst hLeq
        simp only [zeroIndex, ↓reduceIte, Pi.single_eq_same]
      · have hLne : L ≠ zeroIndex := fun h => hL (congrArg Subtype.val h)
        simp only [hL, ↓reduceIte, Pi.single_eq_of_ne hLne]
        rfl
    | cons x xs ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨vx, hvx, hvx_val⟩ := hpow x (P x) (hP x)
      obtain ⟨vxs, hvxs, hvxs_val⟩ := ih hpw.2
      let Q : WithBot J →₀ ℕ := (xs.map fun i : J => Finsupp.single (i : WithBot J) (P i)).sum
      have hQ_supp : ∀ y : WithBot J, Q y ≠ 0 → (x : WithBot J) < y := by
        intro y hy
        have hmem : ∃ z ∈ xs, (Finsupp.single (z : WithBot J) (P z)) y ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hy
          have : ∀ (ms : List J), (∀ z ∈ ms, (Finsupp.single (z : WithBot J) (P z)) y = 0) →
              ((ms.map fun i : J => Finsupp.single (i : WithBot J) (P i)).sum) y = 0 := by
            intro ms
            induction ms with
            | nil => intro _; simp
            | cons a as iha =>
              intro ha
              simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
              rw [ha a List.mem_cons_self, iha (fun z hz => ha z (List.mem_cons_of_mem a hz)), zero_add]
          exact this xs hall
        obtain ⟨z, hz, hzy⟩ := hmem
        have hyz : y = (z : WithBot J) := by
          by_contra hne
          exact hzy (Finsupp.single_eq_of_ne hne)
        subst hyz
        exact WithBot.coe_lt_coe.mpr (hpw.1 z hz)
      refine ⟨G.2.2.2.2.2 _ _ vx vxs, ?_, ?_⟩
      · change (coord x ^ P x) * (xs.map fun i : J => coord i ^ P i).prod =
          DirectSum.of zFamily ((P x : ℤ) * d x + (xs.map fun i : J => (P i : ℤ) * d i).sum)
            (G.2.2.2.2.2 _ _ vx vxs)
        rw [hvx, hvxs, hof_mul_of]
      · intro L
        dsimp only [G, signedCoefficientFamily]
        rw [Submodule.coe_sum]
        change (∑ b ∈ (Finset.Iic L.1).attach, _) =
          if L.1 = Finsupp.single (x : WithBot J) (P x) + Q then 1 else 0
        by_cases hL : L.1 = Finsupp.single (x : WithBot J) (P x) + Q
        · simp only [hL, ↓reduceIte]
          have hle : Finsupp.single (x : WithBot J) (P x) ≤ L.1 := by
            rw [hL]; exact le_self_add
          rw [Finset.sum_eq_single ⟨Finsupp.single (x : WithBot J) (P x), Finset.mem_Iic.mpr hle⟩]
          · simp only [hvx_val, ↓reduceIte, hL, add_tsub_cancel_left, hvxs_val, Q, mul_one]
            have hexp : (∑ i : WithBot J, ∑ j : WithBot J,
                if j < i then (εz i).val * (εz j).val *
                  (Finsupp.single (x : WithBot J) (P x)) i * Q j
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
              split_ifs with hji
              · by_cases hi : i = (x : WithBot J)
                · subst hi
                  by_cases hQj : Q j = 0
                  · simp [hQj]
                  · exact (not_lt_of_gt (hQ_supp j hQj) hji).elim
                · simp [hi]
              · rfl
            rw [hexp, pow_zero, one_smul]
          · intro b _ hb
            have hbne : b.1 ≠ Finsupp.single (x : WithBot J) (P x) := fun h => hb (Subtype.ext h)
            simp [hvx_val, hbne]
          · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
        · simp only [hL, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hb : b.1 = Finsupp.single (x : WithBot J) (P x)
          · have hsubne : L.1 - Finsupp.single (x : WithBot J) (P x) ≠ Q := by
              intro hsub
              apply hL
              have hadd := add_tsub_cancel_of_le (Finset.mem_Iic.mp b.2)
              rw [hb] at hadd
              rw [← hadd, hsub]
            simp [hvx_val, hb, hvxs_val, Q, hsubne]
          · simp [hvx_val, hb]
  obtain ⟨v, hv, hv_val⟩ := hlist Finset.univ.sort (Finset.sortedLT_sort Finset.univ).pairwise
  have hw : (Finset.univ.sort.map fun i : J => (P i : ℤ) * d i).sum = Finsupp.weight d P := by
    calc
      (Finset.univ.sort.map fun i : J => (P i : ℤ) * d i).sum
          = ∑ i : J, (P i : ℤ) * d i := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
            rfl
      _ = Finsupp.weight d P := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro i; simp)]
            simp
  have hPsum : (Finset.univ.sort.map fun i : J => Finsupp.single (i : WithBot J) (P i)).sum =
      P.embDomain embed := by
    ext y
    have hsum_eval : ∀ (ms : List J),
        ((ms.map fun i : J => Finsupp.single (i : WithBot J) (P i)).sum) y =
          (ms.map fun i : J => (Finsupp.single (i : WithBot J) (P i)) y).sum := by
      intro ms
      induction ms with
      | nil => simp
      | cons a as ih => simp [ih]
    rw [hsum_eval]
    have hfin : (Finset.univ.sort.map fun i : J => (Finsupp.single (i : WithBot J) (P i)) y).sum =
        ∑ i : J, (Finsupp.single (i : WithBot J) (P i)) y := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
      rfl
    rw [hfin]
    cases y with
    | bot =>
      have hbot : (⊥ : WithBot J) ∉ Set.range embed := by
        rintro ⟨j, hj⟩; exact WithBot.coe_ne_bot hj
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hbot]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact Finsupp.single_eq_of_ne WithBot.coe_ne_bot.symm
    | coe j =>
      change (∑ i : J, (Finsupp.single (i : WithBot J) (P i)) (j : WithBot J)) =
        P.embDomain embed (embed j)
      rw [Finsupp.embDomain_apply_self, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        exact Finsupp.single_eq_of_ne (fun h => hij (WithBot.coe_injective h.symm))
      · intro h; exact (h (Finset.mem_univ j)).elim
  refine ⟨hw ▸ v, ?_, fun L => ?_⟩
  · change ((Finset.univ.sort).map fun i : J => coord i ^ P i).prod = _
    rw [hv]
    exact hof_cast hw v
  · rw [hval_cast hw, hv_val L, hPsum]

/-- In the `z`-adjoined signed bulk series ring over a `ℤ`-graded commutative `ℂ`-algebra with
vanishing odd pieces, a degree-preserving linear substitution produces homogeneous monomials whose
`K`-coefficient vanishes off weight `d(K)`, and whose Koszul-weighted values along tuples of
length `|K|` expand into the signed matrix-product sum over tuples of profile `K`. -/
theorem zBulkSeries_linear_substitution_expansion
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (deg : J → ℕ)
    (hEven : ∀ v : ℤ, Odd v → pieces v = ⊥)
    (hParity : ∀ j : J, ((2 - (deg j : ℤ) : ℤ) : ZMod 2) = (deg j : ZMod 2))
    (M : J → J → ℂ) (hM : ∀ j k, M j k ≠ 0 → deg j = deg k)
    (K : {I : J →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}) :
    let d : J → ℤ := fun i => 2 - (deg i : ℤ)
    let ε : J → ZMod 2 := fun i => (deg i : ZMod 2)
    let T := (zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).1
    let coordinate := (zBulkSeriesOperations (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).2.1
    let linear : J → T.1 := fun i =>
      ∑ j : J, T.2.1.1 (algebraMap ℂ R (M i j)) * coordinate (j : WithBot J)
    let embed : J ↪ WithBot J := ⟨fun j => (j : WithBot J), WithBot.coe_injective⟩
    let Kz := K.1.embDomain embed
    have hKz : ∀ j : WithBot J, Option.elim j 0 ε = 1 → Kz j ≤ 1 := by
      intro j hj
      cases j with
      | bot =>
        change (0 : ZMod 2) = 1 at hj
        exact (zero_ne_one hj).elim
      | coe j =>
        change K.1.embDomain embed (embed j) ≤ 1
        rw [Finsupp.embDomain_apply_self]
        exact K.2 j hj
    (∀ I : J →₀ ℕ, Finsupp.weight d I ≠ Finsupp.weight d K.1 →
      zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
        (Finsupp.weight d K.1) Kz hKz
        (((Finset.univ.sort).map fun i : J => linear i ^ I i).prod) = 0) ∧
    (∀ ℓ : Fin (Finsupp.degree K.1) → J,
      (if ∀ x, Odd (deg x : ℤ) → bulkProfile ℓ x ≤ 1 then
        (bulkKoszulSign (fun t => (deg t : ℤ)) ℓ : ℤ) •
          zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
            (Finsupp.weight d K.1) Kz hKz
            (((Finset.univ.sort).map fun i : J => linear i ^ bulkProfile ℓ i).prod)
      else 0) =
      algebraMap ℂ R
        (∑ ℓ' ∈ Finset.univ.filter (fun ℓ' : Fin (Finsupp.degree K.1) → J =>
            bulkProfile ℓ' = (K.1 : J → ℕ)),
          (bulkKoszulSign (fun t => (deg t : ℤ)) ℓ' : ℂ) * ∏ r, M (ℓ r) (ℓ' r))) := by
  classical
  intro d ε T coordinate linear embed Kz hKz
  let wdeg : J → ℤ := fun t => (deg t : ℤ)
  let dz : WithBot J → ℤ := fun j => Option.elim j 2 d
  let εz : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hParityZ : ∀ j, (dz j : ZMod 2) = εz j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let G := signedCoefficientFamily (𝕜 := ℂ) (R := R) pieces dz εz hEven hParityZ
  let zFamily : ℤ → Type _ := fun w =>
    ∀ I : {I : WithBot J →₀ ℕ // ∀ j, εz j = 1 → I j ≤ 1}, pieces (w - Finsupp.weight dz I.1)
  let : ∀ w, AddCommGroup (zFamily w) := fun _ => Pi.addCommGroup
  let completion := gradedCompletionIdentification_coefficientRing (𝕜 := ℂ) (R := R) pieces dz εz hEven hParityZ
  let : DirectSum.GRing zFamily := completion.choose
  have hmul := completion.choose_spec.1
  let scalars := completion.choose_spec.2.1
  let ι : R →+* DirectSum ℤ zFamily := scalars.choose
  have hι := scalars.choose_spec.1
  have hcentral := scalars.choose_spec.2
  have hsuper := completion.choose_spec.2.2.1
  let zeroIndex : {I : WithBot J →₀ ℕ // ∀ j, εz j = 1 → I j ≤ 1} :=
    ⟨0, by intro j _; simp⟩
  let coord (j : J) : DirectSum ℤ zFamily := coordinate (j : WithBot J)
  let lin (i : J) : DirectSum ℤ zFamily := linear i
  let extract (x : DirectSum ℤ zFamily) : R :=
    zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
      (Finsupp.weight d K.1) Kz hKz x
  have hof_cast : ∀ {u v : ℤ} (h : u = v) (f : zFamily u),
      DirectSum.of zFamily u f = DirectSum.of zFamily v (h ▸ f) := by
    rintro u _ rfl f; rfl
  have hval_cast : ∀ {u v : ℤ} (h : u = v) (f : zFamily u) (L),
      ((h ▸ f : zFamily v) L : R) = (f L : R) := by
    rintro u _ rfl f L; rfl
  have hodd_d : ∀ i : J, Odd (d i) ↔ Odd (wdeg i) := by
    intro i
    simp only [d, wdeg, Int.odd_iff]
    omega
  have hodd_eps : ∀ i : J, Odd (wdeg i) ↔ ε i = 1 := by
    intro i
    change Odd ((deg i : ℤ)) ↔ (deg i : ZMod 2) = 1
    rw [← Int.cast_natCast (R := ZMod 2), ZMod.intCast_eq_one_iff_odd]
  have hextract_zero : extract 0 = 0 := by
    change ((0 : DirectSum ℤ zFamily) (Finsupp.weight d K.1) ⟨Kz, hKz⟩ : R) = 0
    simp
  have hextract_add : ∀ x y : DirectSum ℤ zFamily, extract (x + y) = extract x + extract y := by
    intro x y
    change (((x + y) (Finsupp.weight d K.1) ⟨Kz, hKz⟩ : R)) =
      ((x (Finsupp.weight d K.1) ⟨Kz, hKz⟩ : R)) + ((y (Finsupp.weight d K.1) ⟨Kz, hKz⟩ : R))
    simp
  have hextract_sum : ∀ (s : Finset (Fin (Finsupp.degree K.1) → J))
      (f : (Fin (Finsupp.degree K.1) → J) → DirectSum ℤ zFamily),
      extract (∑ i ∈ s, f i) = ∑ i ∈ s, extract (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hextract_zero
    | insert a s ha ih => rw [Finset.sum_insert ha, hextract_add, ih, Finset.sum_insert ha]
  have hextract_zsmul : ∀ (m : ℤ) (x : DirectSum ℤ zFamily),
      extract (m • x) = m • extract x := by
    intro m x
    change (((m • x) (Finsupp.weight d K.1) ⟨Kz, hKz⟩ : R)) =
      m • ((x (Finsupp.weight d K.1) ⟨Kz, hKz⟩ : R))
    rw [DirectSum.smul_apply, Pi.smul_apply]
    exact map_zsmul (pieces (Finsupp.weight d K.1 - Finsupp.weight dz Kz)).subtype m _
  have hextract_of_ne : ∀ (v : ℤ) (fv : zFamily v),
      v ≠ Finsupp.weight d K.1 → extract (DirectSum.of zFamily v fv) = 0 := by
    intro v fv hv
    change ((DirectSum.of zFamily v fv (Finsupp.weight d K.1) ⟨Kz, hKz⟩ : R)) = 0
    rw [DirectSum.of_eq_of_ne v (Finsupp.weight d K.1) fv hv.symm]
    rfl
  have hextract_of_eq : ∀ (fv : zFamily (Finsupp.weight d K.1)),
      extract (DirectSum.of zFamily (Finsupp.weight d K.1) fv) = (fv ⟨Kz, hKz⟩ : R) := by
    intro fv
    change ((DirectSum.of zFamily (Finsupp.weight d K.1) fv (Finsupp.weight d K.1) ⟨Kz, hKz⟩ : R)) = _
    rw [DirectSum.of_eq_same]
  have hmem0 : ∀ c : ℂ, algebraMap ℂ R c ∈ pieces 0 := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem (pieces 0) c (SetLike.one_mem_graded pieces)
  have hι_scalar : ∀ c : ℂ,
      ι (algebraMap ℂ R c) =
        DirectSum.of zFamily 0 (Pi.single zeroIndex ⟨algebraMap ℂ R c, hmem0 c⟩) := by
    intro c
    exact hι 0 ⟨algebraMap ℂ R c, hmem0 c⟩
  have hof_mul_of : ∀ (u v : ℤ) (fu : zFamily u) (fv : zFamily v),
      DirectSum.of zFamily u fu * DirectSum.of zFamily v fv =
        DirectSum.of zFamily (u + v) (G.2.2.2.2.2 u v fu fv) := by
    intro u v fu fv
    rw [DirectSum.of_mul_of, hmul]
  have hscalar_mul_of : ∀ (c : ℂ) (v : ℤ) (fv : zFamily v),
      ∃ gv : zFamily v,
        (∀ L, (gv L : R) = algebraMap ℂ R c * (fv L : R)) ∧
        ι (algebraMap ℂ R c) * DirectSum.of zFamily v fv = DirectSum.of zFamily v gv := by
    intro c v fv
    refine ⟨fun L => ⟨algebraMap ℂ R c * (fv L : R), by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ c (fv L).2⟩, fun _ => rfl, ?_⟩
    rw [hι_scalar c, hof_mul_of, hof_cast (zero_add v)]
    congr 1
    funext L
    apply Subtype.ext
    rw [hval_cast (zero_add v)]
    dsimp only [G, signedCoefficientFamily]
    rw [Submodule.coe_sum]
    have h0le : (0 : WithBot J →₀ ℕ) ≤ L.1 := zero_le
    rw [Finset.sum_eq_single ⟨0, Finset.mem_Iic.mpr h0le⟩]
    · simp only [zeroIndex, Pi.single_eq_same, Finsupp.zero_apply, mul_zero, zero_mul, ite_self,
        Finset.sum_const_zero, pow_zero, one_smul]
      congr 1
      exact congrArg (fun x => (fv x : R)) (Subtype.ext (tsub_zero L.1))
    · intro b _ hb
      have hb0 : (⟨b.1, fun j hj => (Finset.mem_Iic.mp b.2 j).trans (L.2 j hj)⟩ :
          {I : WithBot J →₀ ℕ // ∀ j, εz j = 1 → I j ≤ 1}) ≠ zeroIndex := by
        intro hEq
        apply hb
        exact Subtype.ext (show b.1 = 0 from congrArg Subtype.val hEq)
      simp [Pi.single_eq_of_ne hb0]
    · intro hnot
      exact (hnot (Finset.mem_attach _ _)).elim
  have htwo_cancel : ∀ x : DirectSum ℤ zFamily, x = -x → x = 0 := by
    intro x hx
    have h2 : x + x = 0 := by
      conv_rhs => rw [← add_neg_cancel x]
      rw [← hx]
    have h2' : ι (algebraMap ℂ R (2 : ℂ)) * x = 0 := by
      have h11 : (2 : ℂ) = 1 + 1 := by norm_num
      rw [h11, map_add, map_one, map_add, map_one, add_mul, one_mul, h2]
    calc
      x = ι (algebraMap ℂ R ((2 : ℂ)⁻¹ * 2)) * x := by
        rw [inv_mul_cancel₀ (by norm_num), map_one, map_one, one_mul]
      _ = ι (algebraMap ℂ R (2 : ℂ)⁻¹) * (ι (algebraMap ℂ R 2) * x) := by
        rw [map_mul, map_mul, mul_assoc]
      _ = 0 := by rw [h2', mul_zero]
  have hcoord_homog : ∀ j : J, ∃ v : zFamily (d j), coord j = DirectSum.of zFamily (d j) v := by
    intro j
    exact ⟨fun L => if hL : L.1 = Finsupp.single (j : WithBot J) 1 then
      ⟨1, by
        rw [hL, Finsupp.weight_single, one_smul]
        change (1 : R) ∈ pieces (d j - d j)
        rw [sub_self]
        exact SetLike.one_mem_graded pieces⟩
      else 0, rfl⟩
  have hlinear_homog : ∀ i : J, ∃ v : zFamily (d i), lin i = DirectSum.of zFamily (d i) v := by
    intro i
    have hterm : ∀ j : J, ∃ v : zFamily (d i),
        ι (algebraMap ℂ R (M i j)) * coord j = DirectSum.of zFamily (d i) v := by
      intro j
      by_cases hMij : M i j = 0
      · refine ⟨0, ?_⟩
        rw [hMij, map_zero, map_zero, zero_mul, map_zero]
      · have hdeg : deg i = deg j := hM i j hMij
        have hdj : d j = d i := by simp [d, hdeg]
        obtain ⟨vj, hvj⟩ := hcoord_homog j
        obtain ⟨gj, _, hgj⟩ := hscalar_mul_of (M i j) (d j) vj
        rw [hvj, hgj]
        exact ⟨hdj ▸ gj, hof_cast hdj gj⟩
    choose f hf using hterm
    refine ⟨∑ j : J, f j, ?_⟩
    change (∑ j : J, ι (algebraMap ℂ R (M i j)) * coord j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hf j
  have hhomog_pow : ∀ (y : J → DirectSum ℤ zFamily),
      (∀ i, ∃ v : zFamily (d i), y i = DirectSum.of zFamily (d i) v) →
      ∀ (i : J) (m : ℕ), ∃ v : zFamily ((m : ℤ) * d i),
        y i ^ m = DirectSum.of zFamily ((m : ℤ) * d i) v := by
    intro y hy i m
    induction m with
    | zero =>
      have h1 : (1 : DirectSum ℤ zFamily) =
          DirectSum.of zFamily 0 (Pi.single zeroIndex ⟨1, by simpa [zeroIndex] using SetLike.one_mem_graded pieces⟩) := by
        simpa using hι_scalar 1
      have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) * d i := by simp
      refine ⟨h0 ▸ Pi.single zeroIndex ⟨1, by simpa [zeroIndex] using SetLike.one_mem_graded pieces⟩, ?_⟩
      rw [pow_zero, h1]
      exact hof_cast h0 _
    | succ m ih =>
      obtain ⟨v1, hv1⟩ := hy i
      obtain ⟨vm, hvm⟩ := ih
      have hdeg : (m : ℤ) * d i + d i = ((m + 1 : ℕ) : ℤ) * d i := by push_cast; ring
      rw [pow_succ, hvm, hv1, hof_mul_of]
      exact ⟨hdeg ▸ G.2.2.2.2.2 _ _ vm v1, hof_cast hdeg _⟩
  have hhomog_monomial : ∀ (y : J → DirectSum ℤ zFamily),
      (∀ i, ∃ v : zFamily (d i), y i = DirectSum.of zFamily (d i) v) →
      ∀ (I : J →₀ ℕ), ∃ v : zFamily (Finsupp.weight d I),
        ((Finset.univ.sort).map fun i : J => y i ^ I i).prod =
          DirectSum.of zFamily (Finsupp.weight d I) v := by
    intro y hy I
    have hlist : ∀ (Ls : List J),
        ∃ v : zFamily ((Ls.map fun i : J => (I i : ℤ) * d i).sum),
          (Ls.map fun i : J => y i ^ I i).prod =
            DirectSum.of zFamily ((Ls.map fun i : J => (I i : ℤ) * d i).sum) v := by
      intro Ls
      induction Ls with
      | nil =>
        have h1 : (1 : DirectSum ℤ zFamily) =
            DirectSum.of zFamily 0 (Pi.single zeroIndex ⟨1, by simpa [zeroIndex] using SetLike.one_mem_graded pieces⟩) := by
          simpa using hι_scalar 1
        refine ⟨Pi.single zeroIndex ⟨1, by simpa [zeroIndex] using SetLike.one_mem_graded pieces⟩, ?_⟩
        simp only [List.map_nil, List.prod_nil]
        exact h1
      | cons x xs ih =>
        obtain ⟨vx, hvx⟩ := hhomog_pow y hy x (I x)
        obtain ⟨vxs, hvxs⟩ := ih
        simp only [List.map_cons, List.prod_cons]
        rw [hvx, hvxs, hof_mul_of]
        exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hlist Finset.univ.sort
    have hw : (Finset.univ.sort.map fun i : J => (I i : ℤ) * d i).sum = Finsupp.weight d I := by
      calc
        (Finset.univ.sort.map fun i : J => (I i : ℤ) * d i).sum
            = ∑ i : J, (I i : ℤ) * d i := by
              rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
              rfl
        _ = Finsupp.weight d I := by
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro i; simp)]
              simp
    rw [hv]
    exact ⟨hw ▸ v, hof_cast hw v⟩
  have hordered_y : ∀ (y : J → DirectSum ℤ zFamily),
      (∀ i, ∃ v : zFamily (d i), y i = DirectSum.of zFamily (d i) v) →
      ∀ (m : ℕ) (ℓ : Fin m → J),
        (List.ofFn fun r : Fin m => y (ℓ r)).prod =
          if ∀ x, Odd (wdeg x) → bulkProfile ℓ x ≤ 1 then
            (bulkKoszulSign wdeg ℓ : ℤ) •
              ((Finset.univ.sort).map fun i : J => y i ^ bulkProfile ℓ i).prod
          else 0 := by
    intro y hy m ℓ
    have hc : ∀ i j : J, y i * y j =
        (if Odd (wdeg i) ∧ Odd (wdeg j) then (-1 : ℤ) else 1) • (y j * y i) := by
      intro i j
      obtain ⟨vi, hvi⟩ := hy i
      obtain ⟨vj, hvj⟩ := hy j
      rw [hvi, hvj]
      have hsup : DirectSum.of zFamily (d i) vi * DirectSum.of zFamily (d j) vj =
          if Odd (d i) ∧ Odd (d j) then
            -(DirectSum.of zFamily (d j) vj * DirectSum.of zFamily (d i) vi)
          else DirectSum.of zFamily (d j) vj * DirectSum.of zFamily (d i) vi :=
        hsuper (d i) (d j) vi vj
      rw [hsup]
      by_cases h : Odd (wdeg i) ∧ Odd (wdeg j)
      · have hd : Odd (d i) ∧ Odd (d j) := ⟨(hodd_d i).mpr h.1, (hodd_d j).mpr h.2⟩
        simp [h, hd]
      · have hd : ¬(Odd (d i) ∧ Odd (d j)) := fun hd => h ⟨(hodd_d i).mp hd.1, (hodd_d j).mp hd.2⟩
        simp [h, hd]
    have hsq : ∀ i : J, Odd (wdeg i) → y i * y i = 0 := by
      intro i hi
      apply htwo_cancel
      have h := hc i i
      simp [hi] at h
      exact h
    rw [list_prod_ofFn_koszul wdeg y hc ℓ]
    have hsort_eq : (List.ofFn ℓ).insertionSort (· ≤ ·) =
        Finset.univ.sort.flatMap fun i : J => List.replicate (bulkProfile ℓ i) i := by
      refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_insertionSort _ _) ?_ ?_
      · rw [List.pairwise_flatMap]
        refine ⟨fun i _ => List.pairwise_replicate.mpr (Or.inr (le_refl i)), ?_⟩
        refine (Finset.sortedLT_sort Finset.univ).pairwise.imp fun {i j} hij => ?_
        intro a ha b hb
        rw [List.mem_replicate] at ha hb
        rw [ha.2, hb.2]
        exact hij.le
      · rw [List.perm_iff_count]
        intro j
        rw [(List.perm_insertionSort (· ≤ ·) (List.ofFn ℓ)).count_eq]
        have hlhs : (List.ofFn ℓ).count j = bulkProfile ℓ j := by
          rw [List.count_eq_countP, countP_ofFn_eq_sum]
          simp only [bulkProfile, Finset.card_filter, beq_iff_eq]
        have hrhs : (Finset.univ.sort.flatMap fun i : J => List.replicate (bulkProfile ℓ i) i).count j =
            bulkProfile ℓ j := by
          rw [List.count_flatMap]
          have hfin : (Finset.univ.sort.map (List.count j ∘ fun i : J => List.replicate (bulkProfile ℓ i) i)).sum =
              ∑ i : J, (List.replicate (bulkProfile ℓ i) i).count j := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
            rfl
          rw [hfin, Finset.sum_eq_single j]
          · simp
          · intro i _ hij
            rw [List.count_replicate, ite_eq_right_iff]
            intro h
            exact (hij (beq_iff_eq.mp h)).elim
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hlhs, hrhs]
    have hprod_flatMap : ∀ (ls : List J) (f : J → List (DirectSum ℤ zFamily)),
        (ls.flatMap f).prod = (ls.map fun i => (f i).prod).prod := by
      intro ls f
      induction ls with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.prod_append, ih]
    have hprod_flat : (((List.ofFn ℓ).insertionSort (· ≤ ·)).map y).prod =
        ((Finset.univ.sort).map fun i : J => y i ^ bulkProfile ℓ i).prod := by
      rw [hsort_eq, List.map_flatMap, hprod_flatMap]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [List.map_replicate, List.prod_replicate]
    rw [hprod_flat]
    by_cases hadm : ∀ x, Odd (wdeg x) → bulkProfile ℓ x ≤ 1
    · simp only [eq_true hadm, ↓reduceIte]
    · simp only [eq_false hadm, ↓reduceIte]
      push Not at hadm
      obtain ⟨x, hxodd, hxgt⟩ := hadm
      have hxpow : y x ^ bulkProfile ℓ x = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hxgt
        rw [hk, pow_add, pow_two, hsq x hxodd, zero_mul]
      have hmem : (0 : DirectSum ℤ zFamily) ∈ (Finset.univ.sort).map fun i : J => y i ^ bulkProfile ℓ i :=
        List.mem_map.mpr ⟨x, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x), hxpow⟩
      rw [List.prod_eq_zero hmem, smul_zero]
  have hextract_coord_prod : ∀ (c : ℂ) (m : ℕ) (ℓ' : Fin m → J),
      extract (ι (algebraMap ℂ R c) * (List.ofFn fun r : Fin m => coord (ℓ' r)).prod) =
      if bulkProfile ℓ' = (K.1 : J → ℕ) then
        algebraMap ℂ R ((bulkKoszulSign wdeg ℓ' : ℂ) * c)
      else 0 := by
    intro c m ℓ'
    rw [hordered_y coord hcoord_homog m ℓ']
    by_cases hadm : ∀ x, Odd (wdeg x) → bulkProfile ℓ' x ≤ 1
    · simp only [eq_true hadm, ↓reduceIte, mul_smul_comm, hextract_zsmul]
      let P : J →₀ ℕ := Finsupp.equivFunOnFinite.symm (bulkProfile ℓ')
      have hP : ∀ j, ε j = 1 → P j ≤ 1 := by
        intro j hj
        exact hadm j ((hodd_eps j).mpr hj)
      have hprod_eq : ((Finset.univ.sort).map fun i : J => coord i ^ bulkProfile ℓ' i).prod =
          ((Finset.univ.sort).map fun i : J => coord i ^ P i).prod := rfl
      rw [hprod_eq]
      obtain ⟨v, hv, hv_val⟩ := zBulkSeries_coord_normal (R := R) pieces d ε hEven hParity P hP
      obtain ⟨gv, hgv_val, hgv⟩ := hscalar_mul_of c (Finsupp.weight d P) v
      have hv' : ((Finset.univ.sort).map fun i : J => coord i ^ P i).prod =
          DirectSum.of zFamily (Finsupp.weight d P) v := hv
      rw [hv', hgv]
      by_cases hPK : bulkProfile ℓ' = (K.1 : J → ℕ)
      · have hPK' : P = K.1 := by ext j; exact congrFun hPK j
        simp only [hPK, ↓reduceIte]
        have hwt : Finsupp.weight d P = Finsupp.weight d K.1 := congrArg (Finsupp.weight d) hPK'
        rw [hof_cast hwt gv, hextract_of_eq, hval_cast hwt, hgv_val ⟨Kz, hKz⟩, hv_val ⟨Kz, hKz⟩]
        have hKz_eq : Kz = P.embDomain embed := by rw [hPK']
        dsimp only [embed] at hKz_eq
        simp only [hKz_eq, ↓reduceIte, mul_one, map_mul, map_intCast, zsmul_eq_mul]
      · simp only [hPK, ↓reduceIte]
        have hPne : P ≠ K.1 := fun h => hPK (by funext j; exact congrArg (fun f : J →₀ ℕ => f j) h)
        by_cases hw : Finsupp.weight d P = Finsupp.weight d K.1
        · rw [hof_cast hw gv, hextract_of_eq, hval_cast hw, hgv_val ⟨Kz, hKz⟩, hv_val ⟨Kz, hKz⟩]
          have hKz_ne : Kz ≠ P.embDomain embed := by
            intro hEq
            apply hPne
            ext j
            have := congrArg (fun f : WithBot J →₀ ℕ => f (embed j)) hEq.symm
            simpa [Kz] using this
          dsimp only [embed] at hKz_ne
          simp only [hKz_ne, ↓reduceIte, mul_zero, smul_zero]
        · rw [hextract_of_ne _ _ hw, smul_zero]
    · have hPK : bulkProfile ℓ' ≠ (K.1 : J → ℕ) := by
        intro hEq
        apply hadm
        intro x hx
        rw [hEq]
        exact K.2 x ((hodd_eps x).mp hx)
      simp [eq_false hadm, hPK, hextract_zero]
  have hP_expand : ∀ (m : ℕ) (ℓ : Fin m → J),
      (List.ofFn fun r : Fin m => lin (ℓ r)).prod =
        ∑ ℓ' : Fin m → J, ι (algebraMap ℂ R (∏ r : Fin m, M (ℓ r) (ℓ' r))) *
          (List.ofFn fun r : Fin m => coord (ℓ' r)).prod := by
    intro m
    induction m with
    | zero =>
      intro ℓ
      rw [Fintype.sum_unique, List.ofFn_zero, List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero,
        map_one, map_one, mul_one]
    | succ m ih =>
      intro ℓ
      rw [List.ofFn_succ, List.prod_cons, ih (fun r => ℓ r.succ)]
      change (∑ j : J, ι (algebraMap ℂ R (M (ℓ 0) j)) * coord j) * _ = _
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => J)) _ _ ?_
      intro ⟨j, ℓ''⟩
      rw [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [map_mul, map_mul, mul_assoc, ← mul_assoc (coord j),
        ← hcentral (algebraMap ℂ R (∏ r : Fin m, M (ℓ r.succ) (ℓ'' r))), mul_assoc, mul_assoc]
  refine ⟨?_, ?_⟩
  · intro I hne
    obtain ⟨v, hv⟩ := hhomog_monomial lin hlinear_homog I
    have hv' : (((Finset.univ.sort).map fun i : J => linear i ^ I i).prod : DirectSum ℤ zFamily) =
        DirectSum.of zFamily (Finsupp.weight d I) v := hv
    change extract (((Finset.univ.sort).map fun i : J => linear i ^ I i).prod : DirectSum ℤ zFamily) = 0
    rw [hv']
    exact hextract_of_ne _ v hne
  · intro ℓ
    have h1 := congrArg extract (hP_expand (Finsupp.degree K.1) ℓ)
    rw [hordered_y lin hlinear_homog (Finsupp.degree K.1) ℓ] at h1
    rw [hextract_sum Finset.univ] at h1
    simp_rw [hextract_coord_prod] at h1
    rw [← Finset.sum_filter, ← map_sum] at h1
    by_cases hadm : ∀ x, Odd (deg x : ℤ) → bulkProfile ℓ x ≤ 1
    · simp only [wdeg, eq_true hadm, ↓reduceIte, hextract_zsmul] at h1 ⊢
      exact h1
    · simp only [wdeg, eq_false hadm, ↓reduceIte, hextract_zero] at h1 ⊢
      exact h1

/-- Combinatorial reindexing identity turning a profile sum of `bulkCoefficient` times expansion
coefficients into the `bulkCoefficient` of the matrix-transformed family. -/
theorem bulkCoefficient_linear_substitution_sum
    {J : Type*} [Fintype J] [LinearOrder J]
    (deg : J → ℕ)
    (M : J → J → ℂ) (hM : ∀ j k, M j k ≠ 0 → deg j = deg k)
    (K : {I : J →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
    (corr : (m : ℕ) → (Fin m → J) → ℂ)
    (ε' : (m : ℕ) → (Fin m → J) → ℤˣ)
    (hε'_deg : ∀ (m : ℕ) (ℓ ℓ' : Fin m → J), (∀ r, deg (ℓ r) = deg (ℓ' r)) → ε' m ℓ = ε' m ℓ')
    (hε'_cast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (ℓ : Fin m₁ → J),
      ε' m₁ ℓ = ε' m₂ (fun r => ℓ (Fin.cast h.symm r)))
    (hcorr_cast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (ℓ : Fin m₁ → J),
      corr m₁ ℓ = corr m₂ (fun r => ℓ (Fin.cast h.symm r)))
    (E : (J →₀ ℕ) → ℂ)
    (hE : ∀ ℓ : Fin (Finsupp.degree K.1) → J,
      (if ∀ x, Odd (deg x : ℤ) → bulkProfile ℓ x ≤ 1 then
        (bulkKoszulSign (fun t => (deg t : ℤ)) ℓ : ℂ) *
          E (Finsupp.equivFunOnFinite.symm (bulkProfile ℓ))
      else 0) =
      ∑ ℓ' ∈ Finset.univ.filter (fun ℓ' : Fin (Finsupp.degree K.1) → J =>
          bulkProfile ℓ' = (K.1 : J → ℕ)),
        (bulkKoszulSign (fun t => (deg t : ℤ)) ℓ' : ℂ) * ∏ r, M (ℓ r) (ℓ' r)) :
    let n := Finsupp.degree K.1
    let bound : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n
    (∑ I ∈ Finset.Iic bound,
      if Finsupp.degree I = n ∧ (∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1) then
        bulkCoefficient (fun t => (deg t : ℤ)) corr ε' I * E I
      else 0) =
    bulkCoefficient (fun t => (deg t : ℤ))
      (fun m ℓ' => ∑ ℓ : Fin m → J, (∏ r, M (ℓ r) (ℓ' r)) * corr m ℓ) ε' K.1 := by
  classical
  intro n bound
  let wdeg : J → ℤ := fun t => (deg t : ℤ)
  have hodd_eps : ∀ i : J, Odd (wdeg i) ↔ (deg i : ZMod 2) = 1 := by
    intro i
    change Odd ((deg i : ℤ)) ↔ (deg i : ZMod 2) = 1
    rw [← Int.cast_natCast (R := ZMod 2), ZMod.intCast_eq_one_iff_odd]
  have hdeg_sum : ∀ I : J →₀ ℕ, Finsupp.degree I = ∑ j : J, I j := by
    intro I
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => Finsupp.notMem_support_iff.mp hj
  have hprof_sum : ∀ (ℓ : Fin n → J), ∑ j : J, bulkProfile ℓ j = n := by
    intro ℓ
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset J)) (f := ℓ) (fun _ _ => Finset.mem_univ _)
    simpa [bulkProfile] using this.symm
  have hKsum : (∑ j : J, (K.1 : J → ℕ) j) = n := (hdeg_sum K.1).symm
  have hprof_cast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (ℓ : Fin m₁ → J) (j : J),
      bulkProfile (fun r : Fin m₂ => ℓ (Fin.cast h.symm r)) j = bulkProfile ℓ j := by
    intro m₁ m₂ h ℓ j
    subst h; rfl
  have hκ_cast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (ℓ : Fin m₁ → J),
      bulkKoszulSign wdeg ℓ = bulkKoszulSign wdeg (fun r : Fin m₂ => ℓ (Fin.cast h.symm r)) := by
    intro m₁ m₂ h ℓ
    subst h; rfl
  have hlhs_fibers : (∑ I ∈ Finset.Iic bound,
      if Finsupp.degree I = n ∧ (∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1) then
        bulkCoefficient wdeg corr ε' I * E I
      else 0) =
    ∑ I ∈ Finset.Iic bound,
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n → J =>
          Finsupp.equivFunOnFinite.symm (bulkProfile ℓ) = I),
        (((ε' n ℓ : ℤ) : ℂ) * corr n ℓ / (n.factorial : ℂ)) *
          (if ∀ x, Odd (wdeg x) → bulkProfile ℓ x ≤ 1 then
            (bulkKoszulSign wdeg ℓ : ℂ) * E (Finsupp.equivFunOnFinite.symm (bulkProfile ℓ))
          else 0) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI : Finsupp.degree I = n ∧ (∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1)
    · simp only [eq_true hI, ↓reduceIte]
      have hIsum : (∑ j : J, (I : J → ℕ) j) = n := by rw [← hdeg_sum I, hI.1]
      unfold bulkCoefficient
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun ℓ _ => fun r : Fin n => ℓ (Fin.cast hIsum.symm r))
        (fun ℓ hℓ => ?_) (fun ℓ1 _ ℓ2 _ h12 => ?_) (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
        ext j
        change bulkProfile (fun r : Fin n => ℓ (Fin.cast hIsum.symm r)) j = I j
        rw [hprof_cast hIsum ℓ j, hℓ]
      · funext r
        have := congrFun h12 (Fin.cast hIsum r)
        simpa using this
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        refine ⟨fun r => ℓ (Fin.cast hIsum r), ?_, by funext r; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext j
        rw [hprof_cast hIsum.symm ℓ j]
        exact congrArg (fun f : J →₀ ℕ => f j) hℓ
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        let ℓc : Fin n → J := fun r => ℓ (Fin.cast hIsum.symm r)
        have hprof_c : bulkProfile ℓc = (I : J → ℕ) := by
          funext j; rw [hprof_cast hIsum ℓ j, hℓ]
        have hprof_c_fs : Finsupp.equivFunOnFinite.symm (bulkProfile ℓc) = I := by
          ext j; exact congrFun hprof_c j
        have hadm_c : ∀ x, Odd (wdeg x) → bulkProfile ℓc x ≤ 1 := by
          intro x hx; rw [hprof_c]; exact hI.2 x ((hodd_eps x).mp hx)
        dsimp only [ℓc] at hadm_c hprof_c_fs
        simp only [eq_true hadm_c, ↓reduceIte, hprof_c_fs]
        have hfac : ((∑ j : J, (I : J → ℕ) j).factorial : ℂ) = (n.factorial : ℂ) := by rw [hIsum]
        rw [hε'_cast hIsum ℓ, hκ_cast hIsum ℓ, hcorr_cast hIsum ℓ, hfac]
        ring
    · simp only [eq_false hI, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun ℓ hℓ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      have hdegI : Finsupp.degree I = n := by
        rw [← hℓ, hdeg_sum]
        exact hprof_sum ℓ
      have hnotadm : ¬(∀ x, Odd (wdeg x) → bulkProfile ℓ x ≤ 1) := by
        intro hadm
        apply hI
        refine ⟨hdegI, fun j hj => ?_⟩
        have := hadm j ((hodd_eps j).mpr hj)
        have hIj : I j = bulkProfile ℓ j := by rw [← hℓ]; rfl
        rw [hIj]
        exact this
      simp only [eq_false hnotadm, ↓reduceIte, mul_zero]
  rw [hlhs_fibers]
  rw [Finset.sum_fiberwise_of_maps_to]
  · dsimp only [wdeg]
    simp_rw [hE, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold bulkCoefficient
    refine Finset.sum_bij (fun ℓ' _ => fun r => ℓ' (Fin.cast hKsum r))
      (fun ℓ' hℓ' => ?_) (fun ℓ1 _ ℓ2 _ h12 => ?_) (fun ℓ' hℓ' => ?_) (fun ℓ' hℓ' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ' ⊢
      funext j
      rw [hprof_cast hKsum.symm ℓ' j, hℓ']
    · funext r
      have := congrFun h12 (Fin.cast hKsum.symm r)
      simpa using this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ'
      refine ⟨fun r => ℓ' (Fin.cast hKsum.symm r), ?_, by funext r; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext j
      rw [hprof_cast hKsum ℓ' j, hℓ']
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ'
      rw [Finset.mul_sum, Finset.sum_div]
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hKsum.symm) (Equiv.refl J)) _ _ fun ℓ => ?_
      change (((ε' n ℓ : ℤ) : ℂ) * corr n ℓ / (n.factorial : ℂ)) *
          ((bulkKoszulSign wdeg ℓ' : ℂ) * ∏ r : Fin n, M (ℓ r) (ℓ' r)) =
        (((ε' (∑ j, K.1 j) (fun r => ℓ' (Fin.cast hKsum r)) : ℤ) : ℂ) *
          (bulkKoszulSign wdeg (fun r => ℓ' (Fin.cast hKsum r)) : ℂ) *
          ((∏ r : Fin (∑ j, K.1 j), M (ℓ (Fin.cast hKsum r)) (ℓ' (Fin.cast hKsum r))) *
            corr (∑ j, K.1 j) (fun r => ℓ (Fin.cast hKsum r)))) /
          ((∑ j, K.1 j).factorial : ℂ)
      have hprod_eq : (∏ r : Fin n, M (ℓ r) (ℓ' r)) =
          ∏ r : Fin (∑ j, K.1 j), M (ℓ (Fin.cast hKsum r)) (ℓ' (Fin.cast hKsum r)) := by
        refine Fintype.prod_equiv (finCongr hKsum.symm) _ _ fun r => ?_
        simp
      have hfac : ((∑ j : J, (K.1 : J → ℕ) j).factorial : ℂ) = (n.factorial : ℂ) := by rw [hKsum]
      by_cases hMprod : (∏ r : Fin n, M (ℓ r) (ℓ' r)) = 0
      · have hMprod' : (∏ r : Fin (∑ j, K.1 j), M (ℓ (Fin.cast hKsum r)) (ℓ' (Fin.cast hKsum r))) = 0 :=
          hprod_eq.symm.trans hMprod
        rw [hMprod, hMprod']
        ring
      · have hdeg_eq : ∀ r : Fin n, deg (ℓ r) = deg (ℓ' r) := by
          intro r
          apply hM
          intro h0
          apply hMprod
          exact Finset.prod_eq_zero (Finset.mem_univ r) h0
        rw [hε'_deg n ℓ ℓ' hdeg_eq, hε'_cast hKsum.symm ℓ', hκ_cast hKsum.symm ℓ',
          hcorr_cast hKsum.symm ℓ, hprod_eq, hfac]
        ring
  · intro ℓ _
    rw [Finset.mem_Iic]
    intro j
    change bulkProfile ℓ j ≤ n
    calc bulkProfile ℓ j ≤ ∑ x : J, bulkProfile ℓ x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = n := hprof_sum ℓ

/-- Abstract evaluation of the signed linear substitution sum for a homogeneous bulk coefficient
family supported in a single weight `w0`, over any `ℤ`-graded commutative `ℂ`-algebra `R` with
vanishing odd pieces and additive constant-term extraction `coeff0`. -/
theorem zBulkSeries_linear_substitution_sum
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (deg : J → ℕ)
    (hEven : ∀ v : ℤ, Odd v → pieces v = ⊥)
    (hParity : ∀ j : J, ((2 - (deg j : ℤ) : ℤ) : ZMod 2) = (deg j : ZMod 2))
    (M : J → J → ℂ) (hM : ∀ j k, M j k ≠ 0 → deg j = deg k)
    (K : {I : J →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
    (corr : (m : ℕ) → (Fin m → J) → ℂ)
    (ε' : (m : ℕ) → (Fin m → J) → ℤˣ)
    (hε'_deg : ∀ (m : ℕ) (ℓ ℓ' : Fin m → J), (∀ r, deg (ℓ r) = deg (ℓ' r)) → ε' m ℓ = ε' m ℓ')
    (hε'_cast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (ℓ : Fin m₁ → J),
      ε' m₁ ℓ = ε' m₂ (fun r => ℓ (Fin.cast h.symm r)))
    (hcorr_cast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (ℓ : Fin m₁ → J),
      corr m₁ ℓ = corr m₂ (fun r => ℓ (Fin.cast h.symm r)))
    (coeff0 : R →+ ℂ) (hcoeff0 : ∀ c : ℂ, coeff0 (algebraMap ℂ R c) = c)
    (w0 w : ℤ)
    (f : ℤ → {I : J →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1} → ℂ)
    (hf : ∀ v I, f v I = if v = w0 then bulkCoefficient (fun t => (deg t : ℤ)) corr ε' I.1 else 0)
    (hKz : ∀ j : WithBot J, Option.elim j 0 (fun i => (deg i : ZMod 2)) = 1 →
      (K.1.embDomain ⟨fun j : J => (j : WithBot J), WithBot.coe_injective⟩) j ≤ 1)
    (Iset : Finset (J →₀ ℕ))
    (hIset : Iset = Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => Finsupp.degree K.1))
    (decI : ∀ I : J →₀ ℕ, Decidable (Finsupp.degree I = Finsupp.degree K.1 ∧ (∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1)))
    (s : List J) (hs : s = Finset.univ.sort) :
    let d : J → ℤ := fun i => 2 - (deg i : ℤ)
    let ε : J → ZMod 2 := fun i => (deg i : ZMod 2)
    let T := (zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).1
    let coordinate := (zBulkSeriesOperations (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).2.1
    let linear : J → T.1 := fun i =>
      ∑ j : J, T.2.1.1 (algebraMap ℂ R (M i j)) * coordinate (j : WithBot J)
    let embed : J ↪ WithBot J := ⟨fun j => (j : WithBot J), WithBot.coe_injective⟩
    let Kz := K.1.embDomain embed
    let n := Finsupp.degree K.1
    (∑ I ∈ Iset,
      @dite ℂ (Finsupp.degree I = n ∧ (∀ j, ε j = 1 → I j ≤ 1)) (decI I)
        (fun hI =>
          f (w - Finsupp.weight d K.1 + Finsupp.weight d I) ⟨I, hI.2⟩ *
            coeff0 (zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
              (Finsupp.weight d K.1) Kz hKz
              ((s.map fun i : J => linear i ^ I i).prod)))
        (fun _ => 0)) =
    if w = w0 then
      bulkCoefficient (fun t => (deg t : ℤ))
        (fun m ℓ' => ∑ ℓ : Fin m → J, (∏ r, M (ℓ r) (ℓ' r)) * corr m ℓ) ε' K.1
    else 0 := by
  classical
  intro d ε T coordinate linear embed Kz n
  subst hIset hs
  let bound : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n
  obtain ⟨hexp_ne, hexp_ell⟩ :=
    zBulkSeries_linear_substitution_expansion (R := R) pieces deg hEven hParity M hM K
  let E : (J →₀ ℕ) → ℂ := fun I =>
    coeff0 (zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
      (Finsupp.weight d K.1) Kz hKz
      (((Finset.univ.sort).map fun i : J => linear i ^ I i).prod))
  have hE_ell : ∀ ℓ : Fin (Finsupp.degree K.1) → J,
      (if ∀ x, Odd (deg x : ℤ) → bulkProfile ℓ x ≤ 1 then
        (bulkKoszulSign (fun t => (deg t : ℤ)) ℓ : ℂ) *
          E (Finsupp.equivFunOnFinite.symm (bulkProfile ℓ))
      else 0) =
      ∑ ℓ' ∈ Finset.univ.filter (fun ℓ' : Fin (Finsupp.degree K.1) → J =>
          bulkProfile ℓ' = (K.1 : J → ℕ)),
        (bulkKoszulSign (fun t => (deg t : ℤ)) ℓ' : ℂ) * ∏ r, M (ℓ r) (ℓ' r) := by
    intro ℓ
    have h1 := congrArg coeff0 (hexp_ell ℓ)
    rw [hcoeff0] at h1
    by_cases hadm : ∀ x, Odd (deg x : ℤ) → bulkProfile ℓ x ≤ 1
    · simp only [eq_true hadm, ↓reduceIte] at h1 ⊢
      rw [map_zsmul, zsmul_eq_mul] at h1
      exact h1
    · simp only [eq_false hadm, ↓reduceIte, map_zero] at h1 ⊢
      exact h1
  by_cases hw : w = w0
  · subst hw
    simp only [↓reduceIte]
    refine Eq.trans ?_ (bulkCoefficient_linear_substitution_sum deg M hM K corr ε'
      hε'_deg hε'_cast hcorr_cast E hE_ell)
    refine Finset.sum_congr (by ext I; simp) fun I _ => ?_
    dsimp only [ε, n]
    by_cases hI : Finsupp.degree I = Finsupp.degree K.1 ∧ (∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1)
    · simp only [eq_true hI, ↓reduceDIte, ↓reduceIte]
      by_cases hwt : Finsupp.weight d I = Finsupp.weight d K.1
      · rw [hwt, sub_add_cancel, hf]
        simp only [↓reduceIte]
        rfl
      · dsimp only [E]
        rw [hexp_ne I hwt, map_zero, mul_zero, mul_zero]
    · simp only [eq_false hI, ↓reduceDIte, ↓reduceIte]
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun I _ => ?_
    dsimp only [ε, n]
    by_cases hI : Finsupp.degree I = Finsupp.degree K.1 ∧ (∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1)
    · simp only [eq_true hI, ↓reduceDIte]
      by_cases hwt : Finsupp.weight d I = Finsupp.weight d K.1
      · rw [hwt, sub_add_cancel, hf]
        simp only [hw, ↓reduceIte, zero_mul]
      · rw [hexp_ne I hwt, map_zero, mul_zero]
    · simp only [eq_false hI, ↓reduceDIte]

/-- Extracting the coefficient of `bulkCorrelatorSeries` at degree `v`, admissible profile `I`,
and curve class `curve` yields `bulkCorrelatorCoefficient` in the series' own degree and `0` in
every other degree. -/
theorem bulkCorrelatorSeries_numericalCoeff
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (a b k : Fin (L + 1)) (v : ℤ)
    (I : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
    (curve : effectiveNumericalCurveClasses Y.over.hom) :
    numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
        (bulkCorrelatorSeries Y A hA L φ deg hφ hunit a b k) v I curve =
      if v = (deg a : ℤ) + deg b + deg k - 2 * (TopologicalSpace.dim Y.over.left : ℤ) then
        bulkCorrelatorCoefficient Y φ deg hφ a b k curve I.1
      else 0 := by
  let N := TopologicalSpace.dim Y.over.left
  let R := novikovRing ℂ Y.over N A hA
  let w0 : ℤ := (deg a : ℤ) + deg b + deg k - 2 * (N : ℤ)
  unfold numericalBulkSeriesCoefficient bulkCorrelatorSeries
  dsimp only [id]
  by_cases hv : v = w0
  · subst hv
    simp only [↓reduceIte, w0, N]
    have hof_pos : ∀ {ι : Type} (P : ℤ → ι → Submodule ℂ R)
        [∀ u, AddCommMonoid (∀ j : ι, ↥(P u j))]
        (u : ℤ) (g : ∀ j : ι, ↥(P u j)) (j : ι),
        (((DirectSum.of (fun u => ∀ j : ι, ↥(P u j)) u g) u j : R).val).coeff curve =
        ((g j : R).val).coeff curve :=
      fun {ι} P _ u g j => congrArg (fun x : ↥(P u j) => (x : R).val.coeff curve)
        (congrFun (DirectSum.of_eq_same (β := fun u => ∀ j : ι, ↥(P u j)) u g) j)
    exact hof_pos _ _ _ I
  · dsimp only [w0, N] at hv
    simp only [hv, ↓reduceIte]
    have hof_neg : ∀ {ι : Type} (P : ℤ → ι → Submodule ℂ R)
        [M : ∀ u, AddCommMonoid (∀ j : ι, ↥(P u j))]
        (u v : ℤ) (hvu : v ≠ u) (g : ∀ j : ι, ↥(P u j)) (j : ι)
        (hzero : (@Zero.zero _ (M v).toZero) j = 0),
        (((DirectSum.of (fun u => ∀ j : ι, ↥(P u j)) u g) v j : R).val).coeff curve = 0 := by
      intro ι P M u v hvu g j hzero
      have h0 : (DirectSum.of (fun u => ∀ j : ι, ↥(P u j)) u g) v j = 0 :=
        (congrFun (DirectSum.of_eq_of_ne (β := fun u => ∀ j : ι, ↥(P u j)) u v g hvu) j).trans hzero
      rw [h0]
      exact TauCeti.NovikovSeries.coeff_zero (N := energyOnEffectiveNumericalClasses Y.over.hom A) curve
    exact hof_neg _ _ _ hv _ I rfl

/-- Applying a degree-preserving linear substitution to the three-point bulk correlator series
transforms the bulk insertions of its correlators by the matrix. -/
@[blueprint "signed_bulk_substitution_correlator_series"]
theorem signedBulkSubstitution_correlatorSeries
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (M : Fin (L + 1) → Fin (L + 1) → ℂ) (hM : ∀ j k, M j k ≠ 0 → deg j = deg k)
    (a b k : Fin (L + 1)) (w : ℤ)
    (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
    (curve : effectiveNumericalCurveClasses Y.over.hom) :
    signedBulkLinearSubstitutionCoefficient Y A hA L φ deg hφ hunit M
        (bulkCorrelatorSeries Y A hA L φ deg hφ hunit a b k) w K curve =
      if w = (deg a : ℤ) + deg b + deg k - 2 * (TopologicalSpace.dim Y.over.left : ℤ) then
        bulkCoefficient (fun t => (deg t : ℤ))
          (fun m ℓ' => ∑ ℓ : Fin m → Fin (L + 1), (∏ r, M (ℓ r) (ℓ' r)) *
            numericalPrimaryCorrelator Y (3 + m) curve
              (fun t => bulkCorrelatorInsertion Y (fun s => φ s) (Fin.append ![a, b, k] ℓ t)))
          (fun (m : ℕ) (ℓ : Fin m → Fin (L + 1)) => ((-1 : ℤˣ) ^ (∑ t : Fin m, deg (ℓ t) *
          (deg a + deg b + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u))))) K.1
      else 0 := by
  classical
  let N := TopologicalSpace.dim Y.over.left
  let w0 : ℤ := (deg a : ℤ) + deg b + deg k - 2 * (N : ℤ)
  let corr : (m : ℕ) → (Fin m → Fin (L + 1)) → ℂ := fun m ℓ =>
    numericalPrimaryCorrelator Y (3 + m) curve
      (fun t => bulkCorrelatorInsertion Y (fun s => φ s) (Fin.append ![a, b, k] ℓ t))
  let ε' : (m : ℕ) → (Fin m → Fin (L + 1)) → ℤˣ := fun m ℓ =>
    (-1 : ℤˣ) ^ (∑ t : Fin m,
      deg (ℓ t) * (deg a + deg b + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u)))
  have hcorr_eq : ∀ (I : Fin (L + 1) →₀ ℕ),
      bulkCorrelatorCoefficient Y φ deg hφ a b k curve I =
        bulkCoefficient (fun t => (deg t : ℤ)) corr ε' I := by
    intro I
    unfold bulkCorrelatorCoefficient bulkCoefficient
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    dsimp only [corr]
    congr 3
    funext t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · fin_cases i <;> simp [Fin.append_left]
    · simp [Fin.append_right]
  let R := novikovRing ℂ Y.over N A hA
  have hcoeff_correlator :
      ∀ (v : ℤ) (I : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1}),
        numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
          (bulkCorrelatorSeries Y A hA L φ deg hφ hunit a b k) v I curve =
        if v = w0 then bulkCoefficient (fun t => (deg t : ℤ)) corr ε' I.1 else 0 := by
    intro v I
    rw [bulkCorrelatorSeries_numericalCoeff, hcorr_eq I.1]
  have hgoal := fun (cR : CommRing R) (aR : @Algebra ℂ R _ cR.toSemiring)
      (pieces : ℤ → @Submodule ℂ R _ cR.toAddCommMonoid aR.toModule)
      (g : @GradedAlgebra ℤ ℂ R _ _ _ cR.toSemiring aR pieces)
      (hE : ∀ v : ℤ, Odd v → pieces v = ⊥)
      (hP : ∀ j, ((2 - (deg j : ℤ) : ℤ) : ZMod 2) = (deg j : ZMod 2))
      (hKz : ∀ j : WithBot (Fin (L + 1)), Option.elim j 0 (fun i => (deg i : ZMod 2)) = 1 →
        (K.1.embDomain ⟨fun j : Fin (L + 1) => (j : WithBot (Fin (L + 1))), WithBot.coe_injective⟩) j ≤ 1)
      (Iset : Finset (Fin (L + 1) →₀ ℕ))
      (hIset : Iset = Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => Finsupp.degree K.1))
      (decI : ∀ I : Fin (L + 1) →₀ ℕ,
        Decidable (Finsupp.degree I = Finsupp.degree K.1 ∧ (∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1)))
      (s : List (Fin (L + 1))) (hs : s = Finset.univ.sort)
      (hzero : (@Zero.zero R cR.toZero).val.coeff 0 = 0)
      (hadd : ∀ x y : R, (@HAdd.hAdd R R R (@instHAdd R cR.toAdd) x y).val.coeff 0 =
        x.val.coeff 0 + y.val.coeff 0)
      (halg : ∀ c : ℂ, (@algebraMap ℂ R _ cR.toSemiring aR c).val.coeff 0 = c) =>
    @zBulkSeries_linear_substitution_sum R cR aR pieces g (Fin (L + 1)) _ _ deg
      hE hP M hM K corr ε'
      (fun m ℓ ℓ' hdeg => by
        dsimp only [ε']
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hdeg t]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun u _ => hdeg u)
      (fun {m₁ m₂} h ℓ => by subst h; rfl)
      (fun {m₁ m₂} h ℓ => by subst h; rfl)
      (@AddMonoidHom.mk R ℂ cR.toAddZero _
        (@ZeroHom.mk R ℂ cR.toZero _ (fun r => r.val.coeff 0) hzero) hadd)
      halg w0 w
      (fun v I => numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
        (bulkCorrelatorSeries Y A hA L φ deg hφ hunit a b k) v I curve)
      hcoeff_correlator hKz Iset hIset decI s hs
  obtain ⟨_, _, _, hspec⟩ := signedBulkLinearSubstitutionCoefficient_spec Y A hA L φ deg
    hφ hunit M (bulkCorrelatorSeries Y A hA L φ deg hφ hunit a b k) w K curve
  rw [hspec]
  refine hgoal _ _ _ _ _ _ _ _ ?_ _ _ ?_ ?_ ?_ ?_
  · ext I; simp
  · congr 1
  · exact TauCeti.NovikovSeries.coeff_zero 0
  · intro x y
    exact TauCeti.NovikovSeries.coeff_add x.val y.val 0
  · intro c
    rw [Algebra.algebraMap_eq_smul_one]
    change (c • (1 : TauCeti.NovikovSeries ℂ _ _)).coeff 0 = c
    rw [TauCeti.NovikovSeries.coeff_smul, TauCeti.NovikovSeries.coeff_one]
    simp

end HodgeAtoms
