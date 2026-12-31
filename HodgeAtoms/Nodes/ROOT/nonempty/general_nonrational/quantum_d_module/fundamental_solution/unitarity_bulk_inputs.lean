module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_bridge
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.def.iritani.stationary_factorization.solution_value_eq
public import HodgeAtoms.Nodes.def.iritani.fourier_left_bulk_coefficient.api
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Ring

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation:max "fsPar" o:arg => ite (o = true) (1 : ℕ) 0

local notation:max "fsCnt" odd:arg q:arg =>
  Multiset.countP (fun i => odd i = true) (Finsupp.toMultiset q)

local notation:max "fsKap" odd:arg q:arg r:arg =>
  bulkKoszulSign (fun i => ite (odd i = true) (1 : ℤ) 0)
    (List.get (Multiset.sort (Finsupp.toMultiset q) (· ≤ ·) ++
      Multiset.sort (Finsupp.toMultiset r) (· ≤ ·)))

/-- The exponent of the sign of a swap of two insertions with parities `odd x` and `odd y`
splits as a product. -/
theorem fsUnit_insert_sign_and {x y : Bool} :
    (if x = true ∧ y = true then (1 : ℕ) else 0) = (if x = true then (1 : ℕ) else 0) *
      (if y = true then (1 : ℕ) else 0) := by
  cases x <;> cases y <;> simp

/-- Fusion: mapping a list through `Sum.inr` and then through the insertion function is the
same as mapping through `⇑b`. -/
theorem fsUnit_map_inr_elim (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (l : List (Fin N)) :
    (l.map Sum.inr).map (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) =
      l.map ⇑b := by
  induction l with
  | nil => rfl
  | cons e t ih => simp only [List.map_cons, ih, Sum.elim_inr]

/-- Frobenius-style pairing flip: for a homogeneous basis class `b a`, the pairing with any
class equals the pairing with the arguments swapped, up to the sign `(-1)^(odd a)`. -/
theorem ordinaryFSUnitarity_pairing_flip (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (a : Fin N)
    (v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    B (b a) v = (-1 : ℂ) ^ (fsPar (odd a)) * B v (b a) := by
  classical
  obtain ⟨-, -, hsign⟩ := ordinaryPairing_dual_properties Y b deg hb B cor hIn
  have hdega : deg a % 2 = fsPar (odd a) := by
    rw [hodd a]
    cases h : deg a % 2 with
    | zero => simp
    | succ n =>
      have hn : n = 0 := by omega
      subst hn
      simp
  have hpow : (-1 : ℂ) ^ (deg a) = (-1 : ℂ) ^ (fsPar (odd a)) := by
    conv_lhs => rw [← Nat.div_add_mod (deg a) 2]
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul, hdega]
  have hexp : B v = ∑ e : Fin N, (B v) (b e) • b.coord e := by
    apply b.ext
    intro j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun e _ hej => by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right (Ne.symm hej), mul_zero]) (by simp)]
    simp
  have hv : v = B.symm (B v) := (LinearEquiv.symm_apply_apply B v).symm
  conv_lhs =>
    rw [hv, hexp]
    simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun e _ => by rw [hsign e a]),
    Finset.sum_eq_single a
      (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), mul_zero, mul_zero]) (by simp),
    ite_eq_left rfl, mul_one, hpow]
  ring

/-- Graded symmetry of the identified correlator at cotangent power zero under moving one
insertion `b a` past a whole list `w` of homogeneous insertions and then past the final test
class `b c`: the total sign is the product of the pairwise parities. -/
theorem ordinaryFSUnitarity_cor_swap_last (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (i a c : Fin N) (w : List (Fin N)) :
    cor d 0 (b i :: b a :: w.map ⇑b) (b c) =
      (-1 : ℂ) ^ (fsPar (odd a) * w.countP odd + fsPar (odd a) * fsPar (odd c) +
        fsPar (odd c) * w.countP odd) * cor d 0 (b i :: b c :: w.map ⇑b) (b a) := by
  classical
  have hmove : ∀ (l : List (Fin N)) (u : Fin N) (w : List (Fin N)) (v : Fin N),
      cor d 0 (l.map ⇑b ++ b u :: w.map ⇑b) (b v) =
        (-1 : ℂ) ^ (fsPar (odd u) * w.countP odd) *
          cor d 0 (l.map ⇑b ++ w.map ⇑b ++ [b u]) (b v) := by
    intro l u w v
    induction w generalizing l with
    | nil =>
        rw [List.countP_nil, mul_zero, pow_zero, one_mul, List.map_nil, List.append_nil]
    | cons w₀ wt ih =>
        have ihL := ih (l ++ [w₀])
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.nil_append, List.cons_append] at ihL
        simp only [List.map_cons, List.append_assoc, List.cons_append]
        have hsw := ordinaryCor_adjacent_swap Y b deg odd hodd hb B cor hIn d l u w₀ wt
        simp only [List.map_append, List.map_cons] at hsw
        rw [hsw, fsUnit_insert_sign_and]
        simp only [LinearMap.smul_apply, smul_eq_mul]
        rw [ihL, List.countP_cons, mul_add, pow_add, ← mul_assoc]
        ring
  have hswap : ∀ (l : List (Fin N)) (u v : Fin N),
      cor d 0 (l.map ⇑b ++ [b u]) (b v) =
        (-1 : ℂ) ^ (fsPar (odd u) * fsPar (odd v)) * cor d 0 (l.map ⇑b ++ [b v]) (b u) := by
    intro l u v
    have h := ordinaryCor_hsymFull0 Y b deg odd hodd hb B cor hIn d (l.map Sum.inr) (Sum.inr u)
      (Sum.inr v)
    have e1 : (l.map Sum.inr ++ [Sum.inr u]).map
        (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) = l.map ⇑b ++ [b u] := by
      rw [List.map_append, fsUnit_map_inr_elim Y B, List.map_cons, List.map_nil, Sum.elim_inr]
    have e2 : (l.map Sum.inr ++ [Sum.inr v]).map
        (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) = l.map ⇑b ++ [b v] := by
      rw [List.map_append, fsUnit_map_inr_elim Y B, List.map_cons, List.map_nil, Sum.elim_inr]
    rw [e1, e2,
      show (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) (Sum.inr u) = b u from rfl,
      show (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) (Sum.inr v) = b v from rfl,
      show (Sum.elim odd odd) (Sum.inr u) = odd u from rfl,
      show (Sum.elim odd odd) (Sum.inr v) = odd v from rfl,
      fsUnit_insert_sign_and, smul_eq_mul] at h
    exact h
  have hmove' : ∀ (l : List (Fin N)) (u : Fin N) (w : List (Fin N)) (v : Fin N),
      cor d 0 (l.map ⇑b ++ w.map ⇑b ++ [b u]) (b v) =
        (-1 : ℂ) ^ (fsPar (odd u) * w.countP odd) *
          cor d 0 (l.map ⇑b ++ b u :: w.map ⇑b) (b v) := by
    intro l u w v
    induction w generalizing l with
    | nil =>
        rw [List.countP_nil, mul_zero, pow_zero, one_mul, List.map_nil, List.append_nil]
    | cons w₀ wt ih =>
        have ihL := ih (l ++ [w₀])
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.nil_append, List.cons_append] at ihL
        simp only [List.map_cons, List.append_assoc, List.cons_append]
        rw [ihL]
        have hsw := ordinaryCor_adjacent_swap Y b deg odd hodd hb B cor hIn d l w₀ u wt
        simp only [List.map_append, List.map_cons] at hsw
        rw [hsw, fsUnit_insert_sign_and]
        simp only [LinearMap.smul_apply, smul_eq_mul]
        rw [mul_comm (if odd w₀ = true then 1 else 0) (if odd u = true then 1 else 0),
          List.countP_cons, mul_add, pow_add, ← mul_assoc]
  calc cor d 0 (b i :: b a :: w.map ⇑b) (b c)
      = (-1 : ℂ) ^ (fsPar (odd a) * w.countP odd) *
          cor d 0 (b i :: w.map ⇑b ++ [b a]) (b c) := by
        have h1 := hmove [i] a w c
        simp only [List.map_cons, List.map_nil, List.cons_append,
          List.nil_append] at h1
        simp only [List.cons_append]
        exact h1
    _ = (-1 : ℂ) ^ (fsPar (odd a) * w.countP odd) *
          ((-1 : ℂ) ^ (fsPar (odd a) * fsPar (odd c)) *
            cor d 0 (b i :: w.map ⇑b ++ [b c]) (b a)) := by
        have h1 := hswap ([i] ++ w) a c
        simp only [List.map_cons, List.cons_append, List.nil_append] at h1
        simp only [List.cons_append]
        rw [h1]
    _ = (-1 : ℂ) ^ (fsPar (odd a) * w.countP odd + fsPar (odd a) * fsPar (odd c) +
          fsPar (odd c) * w.countP odd) * cor d 0 (b i :: b c :: w.map ⇑b) (b a) := by
        have h1 := hmove' [i] c w a
        simp only [List.map_cons, List.map_nil, List.cons_append,
          List.nil_append] at h1
        simp only [List.cons_append]
        rw [h1, pow_add, pow_add]
        ring

/-- Parity of the degree-zero bulk monomial in the fundamental solution: if a coefficient of
`M a d m j` in the basis direction `t` is nonzero, the total parity of `a`, `m` and `t` is
even. -/
theorem ordinaryFSUnitarity_hMpar (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (a : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (m : Fin N →₀ ℕ) (j : ℕ) (t : Fin N)
    (hne : b.repr (genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m j) t ≠ 0) :
    (fsPar (odd a) + fsCnt odd m + fsPar (odd t)) % 2 = 0 := by
  classical
  have hletters : m.toMultiset.toList.countP odd = fsCnt odd m := by
    conv_rhs => rw [← Multiset.coe_toList (s := m.toMultiset)]
    rw [Multiset.coe_countP]
    apply List.countP_congr
    intro a' _
    simp
  rcases j with _ | k
  · rw [genusZeroFundamentalSolution_zero] at hne
    by_cases h : d = 0 ∧ m = 0
    · rw [ite_eq_left h] at hne
      have ht : t = a := by
        by_contra hta
        apply hne
        rw [Module.Basis.repr_self]
        exact Finsupp.single_eq_of_ne hta
      subst ht
      rw [h.2]
      have h0 : fsCnt odd 0 = 0 := by
        show Multiset.countP (fun i => odd i = true)
          (Finsupp.toMultiset (0 : Fin N →₀ ℕ)) = 0
        rw [Finsupp.toMultiset_zero]
        simp
      rw [h0]
      omega
    · rw [ite_eq_right h, map_zero] at hne
      exact absurd hne (by simp)
  · rw [genusZeroFundamentalSolution_succ B b odd cor (b a) (odd a) d m k] at hne
    by_cases h : d = 0 ∧ m = 0
    · rw [ite_eq_left h, map_zero] at hne
      exact absurd hne (by simp)
    · rw [ite_eq_right h] at hne
      set F := descendantBulkCoefficient odd m fun word => cor d k (b a :: word.map ⇑b)
      have hne1 : b.repr (B.symm F) t ≠ 0 := by
        intro h0
        apply hne
        split_ifs with ha
        · simp [map_smul, h0]
        · rw [pow_zero, one_smul]
          exact h0
      have hg : b.coord t (B.symm F) ≠ 0 := hne1
      have hglue := ordinaryCor_hglue Y b deg odd hodd hb B cor hIn F (b.coord t)
      rw [hglue] at hg
      have hsum : (∑ e : Fin N, (-1 : ℂ) ^ (fsPar (odd e)) * F (B.symm (b.coord e)) *
            b.coord t (b e)) = (-1 : ℂ) ^ (fsPar (odd t)) * F (B.symm (b.coord t)) := by
        rw [Finset.sum_eq_single t (fun e _ het => by
          simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
            ite_eq_right het, mul_zero]) (by simp)]
        simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          mul_one]
      rw [hsum] at hg
      have hFt : F (B.symm (b.coord t)) ≠ 0 := by
        intro h0
        exact hg (by rw [h0, mul_zero])
      set v0 := B.symm (b.coord t) with hv0
      have hmap := descendantBulkCoefficient_map
        ((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) v0).restrictScalars ℚ) odd m
        (fun word => cor d k (b a :: word.map ⇑b))
      have hFt2 : ((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) v0).restrictScalars ℚ)
          (descendantBulkCoefficient odd m (fun word => cor d k (b a :: word.map ⇑b))) ≠ 0
          := hFt
      rw [hmap] at hFt2
      have hfeq : (fun (word : List (Fin N)) =>
          ((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) v0).restrictScalars ℚ)
            (cor d k (b a :: word.map ⇑b)))
          = fun (word : List (Fin N)) => (cor d k (b a :: word.map ⇑b)) v0 := by
        funext word
        rfl
      rw [hfeq] at hFt2
      by_contra hpar
      have h1 : (fsPar (odd a) + fsCnt odd m + fsPar (odd t)) % 2 = 1 := by
        have h3 : (fsPar (odd a) + fsCnt odd m + fsPar (odd t)) % 2 < 2 :=
          Nat.mod_lt _ (by decide)
        omega
      apply hFt2
      apply descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero
      intro word hword
      have hperm : List.Perm word m.toMultiset.toList :=
        List.mem_permutations.mp (Multiset.mem_toFinset.mp hword)
      have hcount : word.countP odd = m.toMultiset.toList.countP odd :=
        hperm.countP_eq odd
      have hlmap : (Sum.inr a :: word.map Sum.inr).map
          (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) = b a :: word.map ⇑b := by
        rw [List.map_cons, Sum.elim_inr, fsUnit_map_inr_elim Y B]
      have hzmap : (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) (Sum.inl t) = v0
          := rfl
      have hv := ordinaryCor_hvanish Y b deg odd hodd hb B cor hIn d k
        (Sum.inr a :: word.map Sum.inr) (Sum.inl t) ?_
      · rw [hlmap, hzmap] at hv
        exact hv
      · have hc : (Sum.elim odd odd) ∘ Sum.inr = odd := rfl
        rw [List.countP_cons, List.countP_map, Sum.elim_inr, Sum.elim_inl, hc, hcount, hletters]
        omega

/-- The bulk differential equation at the level of the fundamental solution, in the form used by
the unitarity argument: raising the degree of the monomial by the letter `i` multiplies the
fundamental-solution coefficient by `(m i) + 1`, and the right side is the antidiagonal assembly
of level-`j` fundamental-solution values at loop level `0` against the product loop of
coefficients of `φ_i ⋆_τ φ_t`. -/
theorem ordinaryFSUnitarity_hQDE (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (ω : AmpleRealDivisorClass Y.scheme)
    (i a : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (m : Fin N →₀ ℕ) (j : ℕ)
    (hsupp : ∀ k ∈ m.support, i ≤ k)
    (hm2 : ∀ k, odd k = true → m k + Finsupp.single i 1 k ≤ 1) :
    letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    ((m i : ℂ) + 1) •
      genusZeroFundamentalSolution B b odd cor (b a) (odd a) d (m + Finsupp.single i 1) (j + 1) =
    ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal m,
      (fsKap odd q.1 q.2 : ℂ) • ∑ o : Fin N,
        b.repr (((-1 : ℤ) ^ (if odd i then TauCeti.oddDegree (fun t =>
          if odd t then (1 : ZMod 2) else 0) q.1 else 0)) •
          B.symm (descendantBulkCoefficient odd q.1 (fun word =>
            cor p.1 0 (b i :: (gradedSign (fun k => Odd k ∧ Odd (TauCeti.oddDegree
              (fun t => if odd t then (1 : ZMod 2) else 0) q.1)) (b a) :
                          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b))))) o •
          genusZeroFundamentalSolution B b odd cor (b o) (odd o) p.2 q.2 j := by
  classical
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  have hsq : ∀ k, odd k = true → m k ≤ 1 := by
    intro k hk
    have h2 := hm2 k hk
    by_cases hki : k = i
    · subst hki
      rw [Finsupp.single_eq_same] at h2
      omega
    · rw [Finsupp.single_eq_of_ne hki, Nat.add_zero] at h2
      exact h2
  have h1odd : Odd (1 : ℤ) := ⟨0, by norm_num⟩
  have h0even : ¬ Odd (0 : ℤ) := fun ⟨n, hn⟩ => by omega
  have hOdd : ∀ k, Odd ((fun k => if odd k then (1 : ℤ) else 0) k) ↔ odd k = true := by
    intro k
    show Odd (if odd k = true then (1 : ℤ) else 0) ↔ odd k = true
    by_cases h : odd k = true
    · rw [ite_eq_left h]
      exact ⟨fun _ => h, fun _ => h1odd⟩
    · rw [ite_eq_right h]
      exact ⟨fun hn => absurd hn h0even, fun h' => absurd h' h⟩
  have hcoef : (fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) =
      (m i : ℤ) + 1 := by
    by_cases hi : odd i = true
    · have hmi : m i = 0 := by
        have h3 := hm2 i hi
        rw [Finsupp.single_eq_same] at h3
        omega
      have hrep : ¬ ∃ i', Odd ((fun k => if odd k then (1 : ℤ) else 0) i') ∧
          1 < m i' + Finsupp.single i 1 i' := by
        rintro ⟨i', hi', hlt⟩
        rw [hOdd i'] at hi'
        have h3 := hm2 i' hi'
        omega
      rw [fourierLeftBulkCoefficient_of_not_repeated _ i m hrep]
      have hsum0 : m.sum (fun i' n =>
          if i' < i ∧ Odd ((fun k => if odd k then (1 : ℤ) else 0) i') then n else 0) = 0 := by
        show ∑ i' ∈ m.support,
          (if i' < i ∧ Odd ((fun k => if odd k then (1 : ℤ) else 0) i') then m i' else 0) = 0
        apply Finset.sum_eq_zero
        intro i' hi'
        rw [ite_eq_right (by simp [not_lt.mpr (hsupp i' hi')])]
      rw [hsum0, ite_eq_left ((hOdd i).mpr hi), pow_zero, one_mul, hmi]
    · have ha : ¬ Odd ((fun k => if odd k then (1 : ℤ) else 0) i) := by
        rw [hOdd i]
        exact hi
      exact fourierLeftBulkCoefficient_of_even _ i ha m (fun j hj => hsq j ((hOdd j).mp hj))
  have hbridge := bulkQDEOrdinaryTRRBridge Y b deg odd hodd hb B cor hIn ω i a d m j
  extract_lets prodOrd pOrd at hbridge
  rw [hcoef] at hbridge
  push_cast at hbridge
  rw [hbridge]
  rw [fundamentalSolutionTangentCoefficient_eq_sum B b odd cor b odd pOrd d m (-(j : ℤ)) hsq]
  simp only [pOrd, prodOrd, fundamentalSolutionPolynomialCoefficient_mapDomain_zero]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  rw [Finsupp.sum_fintype _ _ (fun o => by simp), Int.cast_smul_eq_zsmul]

/-- Two powers of `-1 : ℂ` agree as soon as the exponents agree modulo `2`. -/
theorem pow_neg_one_eq_of_mod_two_eq (a b : ℕ) (h : a % 2 = b % 2) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  conv_lhs => rw [← Nat.mod_add_div a 2, pow_add, pow_mul, h2, one_pow, mul_one]
  conv_rhs => rw [← Nat.mod_add_div b 2, pow_add, pow_mul, h2, one_pow, mul_one]
  rw [h]

/-- The scalar sign identity behind the Frobenius flip of the product-loop coefficient,
in the case where the total parity of the bulk letter, the output letter, the odd count of
the monomial and the test letter is even. `Q` is the odd count of the monomial. -/
theorem ordinaryFSUnitarity_hFrob_sign (oddI oddA oddC : Bool) (Q : ℕ)
    (hEven : (fsPar oddI + fsPar oddA + Q + fsPar oddC) % 2 = 0) :
    (if oddA = true ∧ Q % 2 = 1 then (-1 : ℂ) else 1) *
        (-1 : ℂ) ^ (fsPar oddA * Q + fsPar oddA * fsPar oddC + fsPar oddC * Q) =
      (-1 : ℂ) ^ (fsPar oddA * (fsPar oddI + Q)) *
        ((-1 : ℂ) ^ (fsPar oddA) * (if oddC = true ∧ Q % 2 = 1 then (-1 : ℂ) else 1)) := by
  have hε : ∀ x : Bool, (if x = true ∧ Q % 2 = 1 then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (if x = true ∧ Q % 2 = 1 then 1 else 0) := by
    intro x
    cases x <;> by_cases h : Q % 2 = 1 <;> simp [h]
  rw [hε oddA, hε oddC, ← pow_add, ← pow_add, ← pow_add]
  apply pow_neg_one_eq_of_mod_two_eq
  rcases Nat.mod_two_eq_zero_or_one Q with hQ | hQ <;>
    cases oddI <;> cases oddA <;> cases oddC <;>
    simp [hQ] at hEven ⊢ <;>
    omega

/-- Frobenius-style flip of the product-loop coefficient pairing: pairing the
coefficient `P i a d m` of the bulk monomial against the basis class `b c` equals the
pairing of the swapped coefficient `P i c d m` against `b a`, up to the sign
`(-1) ^ (par a * (par i + |m|))`. Here `P i a d m` is written out as the product-loop
coefficient `prodOrd (b i) (odd i) (b a) d m`. -/
theorem ordinaryFSUnitarity_hFrob (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (i a c : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (m : Fin N →₀ ℕ)
    (hm : ∀ k, odd k = true → m k ≤ 1) :
    B ((-1 : ℤ) ^ (if odd i = true then
          TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m else 0) •
        B.symm (descendantBulkCoefficient odd m (fun word =>
          cor d 0 (b i ::
            (gradedSign (fun k => Odd k ∧ Odd (TauCeti.oddDegree
                (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b a) :
              OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b)))) (b c)
    =
    (-1 : ℂ) ^ (fsPar (odd a) * (fsPar (odd i) + fsCnt odd m)) *
      B (b a) ((-1 : ℤ) ^ (if odd i = true then
          TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m else 0) •
        B.symm (descendantBulkCoefficient odd m (fun word =>
          cor d 0 (b i ::
            (gradedSign (fun k => Odd k ∧ Odd (TauCeti.oddDegree
                (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b c) :
              OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b)))) := by
  classical
  have hletters : m.toMultiset.toList.countP odd = fsCnt odd m := by
    conv_rhs => rw [← Multiset.coe_toList (s := m.toMultiset)]
    rw [Multiset.coe_countP]
    exact List.countP_congr (fun a' _ => by simp)
  have hod : TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m =
      fsCnt odd m := (oddDegree_eq_countP odd m).trans hletters
  have hodddeg : ∀ t : Fin N, Odd (deg t) ↔ odd t = true := by
    intro t
    rw [hodd t, Nat.odd_iff]
    simp
  have hrep : ¬ ∃ k ∈ m.support, odd k = true ∧ 1 < m k := by
    rintro ⟨k, _, hkodd, hlt⟩
    have h1 := hm k hkodd
    omega
  set s' := if odd i = true then
    TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m else 0
    with hs'_def
  set Fa := descendantBulkCoefficient odd m (fun word =>
    cor d 0 (b i :: (gradedSign (fun k => Odd k ∧ Odd
        (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b a) :
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b))
  set Fc := descendantBulkCoefficient odd m (fun word =>
    cor d 0 (b i :: (gradedSign (fun k => Odd k ∧ Odd
        (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b c) :
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b))
  set evalA := fun word : List (Fin N) => (cor d 0 (b i :: b a :: word.map ⇑b)) (b c) with hevalA_def
  set evalC := fun word : List (Fin N) => (cor d 0 (b i :: b c :: word.map ⇑b)) (b a) with hevalC_def
  set Da := descendantBulkCoefficient odd m evalA with hDa_def
  set Dc := descendantBulkCoefficient odd m evalC with hDc_def
  set epsA := if (Odd (deg a) ∧ Odd
      (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m))
    then (-1 : ℂ) else 1 with hepsA_def
  set epsC := if (Odd (deg c) ∧ Odd
      (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m))
    then (-1 : ℂ) else 1 with hepsC_def
  have hcastZ (v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
      ((-1 : ℤ) ^ s') • v = ((-1 : ℂ) ^ s') • v := by
    rw [← Int.cast_smul_eq_zsmul (R := ℂ)]
    norm_cast
  have hdistrC (c' : ℂ) (ev : List (Fin N) → ℂ) :
      descendantBulkCoefficient odd m (fun word => c' * ev word) =
        c' * descendantBulkCoefficient odd m ev :=
    (descendantBulkCoefficient_map ((LinearMap.mulLeft ℂ c').restrictScalars ℚ) odd m ev).symm
  have hswA : ∀ word : List (Fin N),
      cor d 0 (b i :: (gradedSign (fun k => Odd k ∧ Odd
          (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b a) :
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b) =
        epsA • cor d 0 (b i :: b a :: word.map ⇑b) := by
    intro word
    rw [gradedSign_basis Y b deg hb (fun k => Odd k ∧ Odd
      (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) a,
      hepsA_def]
    have hsw := ordinaryCor_smul_insert Y B cor hIn d 0 [b i] (word.map ⇑b)
      (if Odd (deg a) ∧ Odd
        (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)
        then (-1 : ℂ) else 1) (b a)
    rw [List.singleton_append] at hsw
    exact hsw
  have hswC : ∀ word : List (Fin N),
      cor d 0 (b i :: (gradedSign (fun k => Odd k ∧ Odd
          (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b c) :
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b) =
        epsC • cor d 0 (b i :: b c :: word.map ⇑b) := by
    intro word
    rw [gradedSign_basis Y b deg hb (fun k => Odd k ∧ Odd
      (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) c,
      hepsC_def]
    have hsw := ordinaryCor_smul_insert Y B cor hIn d 0 [b i] (word.map ⇑b)
      (if Odd (deg c) ∧ Odd
        (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)
        then (-1 : ℂ) else 1) (b c)
    rw [List.singleton_append] at hsw
    exact hsw
  have hevA : (fun word => (cor d 0 (b i ::
        (gradedSign (fun k => Odd k ∧ Odd (TauCeti.oddDegree
            (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b a) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b)) (b c)) =
      fun word => epsA * evalA word := by
    funext word
    rw [hswA word, LinearMap.smul_apply, smul_eq_mul, hevalA_def]
  have hevC : (fun word => (cor d 0 (b i ::
        (gradedSign (fun k => Odd k ∧ Odd (TauCeti.oddDegree
            (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b c) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b)) (b a)) =
      fun word => epsC * evalC word := by
    funext word
    rw [hswC word, LinearMap.smul_apply, smul_eq_mul, hevalC_def]
  have hFa_eval : Fa (b c) =
      descendantBulkCoefficient odd m (fun word => (cor d 0 (b i ::
        (gradedSign (fun k => Odd k ∧ Odd
          (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b a) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b)) (b c)) :=
    descendantBulkCoefficient_map
      ((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (b c)).restrictScalars ℚ) odd m _
  have hFc_eval : Fc (b a) =
      descendantBulkCoefficient odd m (fun word => (cor d 0 (b i ::
        (gradedSign (fun k => Odd k ∧ Odd
          (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)) (b c) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map ⇑b)) (b a)) :=
    descendantBulkCoefficient_map
      ((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (b a)).restrictScalars ℚ) odd m _
  have hL : B ((-1 : ℤ) ^ s' • B.symm Fa) (b c) = (-1 : ℂ) ^ s' * (epsA * Da) := by
    rw [hcastZ, LinearMapClass.map_smul, LinearMap.smul_apply, smul_eq_mul,
      LinearEquiv.apply_symm_apply, hFa_eval, hevA, hdistrC epsA evalA, ← hDa_def]
  have hR : B (b a) ((-1 : ℤ) ^ s' • B.symm Fc) =
      (-1 : ℂ) ^ s' * ((-1 : ℂ) ^ (fsPar (odd a)) * (epsC * Dc)) := by
    rw [hcastZ, LinearMapClass.map_smul, smul_eq_mul,
      ordinaryFSUnitarity_pairing_flip Y b deg odd hodd hb B cor hIn a (B.symm Fc),
      LinearEquiv.apply_symm_apply, hFc_eval, hevC, hdistrC epsC evalC, ← hDc_def]
  have hcount : ∀ word : List (Fin N),
      word ∈ m.toMultiset.toList.permutations.toFinset →
        word.countP odd = fsCnt odd m := fun word hw =>
    (List.mem_permutations.mp (Multiset.mem_toFinset.mp hw)).countP_eq odd |>.trans hletters
  have hevalA : ∀ word : List (Fin N),
      word ∈ m.toMultiset.toList.permutations.toFinset →
        evalA word = (-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd m +
          fsPar (odd a) * fsPar (odd c) + fsPar (odd c) * fsCnt odd m) * evalC word := by
    intro word hw
    simp only [hevalA_def, hevalC_def]
    rw [ordinaryFSUnitarity_cor_swap_last Y b deg odd hodd hb B cor hIn d i a c word,
      hcount word hw]
  have hD : Da = (-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd m + fsPar (odd a) * fsPar (odd c) +
      fsPar (odd c) * fsCnt odd m) * Dc := by
    rw [hDa_def, hDc_def,
      descendantBulkCoefficient_eq_sum_words odd m evalA hrep,
      descendantBulkCoefficient_eq_sum_words odd m evalC hrep]
    have hsumAC : (∑ w ∈ m.toMultiset.toList.permutations.toFinset,
          ((-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
            (m.toMultiset.toList.countP odd - 1) / 2 +
              monomialInversionCount odd w)) • evalA w) =
        ((-1 : ℚ) ^ (fsPar (odd a) * fsCnt odd m + fsPar (odd a) * fsPar (odd c) +
            fsPar (odd c) * fsCnt odd m)) •
          (∑ w ∈ m.toMultiset.toList.permutations.toFinset,
            ((-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
              (m.toMultiset.toList.countP odd - 1) / 2 +
                monomialInversionCount odd w)) • evalC w) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hevalA w hw]
      simp only [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul]
      push_cast
      ring
    rw [hsumAC]
    simp only [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul]
    push_cast
    ring
  by_cases htot : (fsPar (odd i) + fsPar (odd a) + fsCnt odd m + fsPar (odd c)) % 2 = 1
  · -- The total insertion parity is odd: both correlators vanish, so both sides agree.
    have hvanA : ∀ word ∈ m.toMultiset.toList.permutations.toFinset, evalA word = 0 := by
      intro word hword
      have hperm : List.Perm word m.toMultiset.toList :=
        List.mem_permutations.mp (Multiset.mem_toFinset.mp hword)
      have hcount' : word.countP odd = fsCnt odd m :=
        hperm.countP_eq odd |>.trans hletters
      have hlmap : (Sum.inr i :: Sum.inr a :: word.map Sum.inr).map
          (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) =
            b i :: b a :: word.map ⇑b := by
        rw [List.map_cons, List.map_cons, Sum.elim_inr, Sum.elim_inr,
          fsUnit_map_inr_elim Y B]
      have hv := ordinaryCor_hvanish Y b deg odd hodd hb B cor hIn d 0
        (Sum.inr i :: Sum.inr a :: word.map Sum.inr) (Sum.inr c) ?_
      · rw [hlmap] at hv
        simp only [hevalA_def]
        exact hv
      · have hcp : (Sum.elim odd odd) ∘ Sum.inr = odd := rfl
        rw [List.countP_cons, List.countP_cons, List.countP_map, hcp, hcount',
          Sum.elim_inr, Sum.elim_inr, Sum.elim_inr]
        omega
    have hvanC : ∀ word ∈ m.toMultiset.toList.permutations.toFinset, evalC word = 0 := by
      intro word hword
      have hperm : List.Perm word m.toMultiset.toList :=
        List.mem_permutations.mp (Multiset.mem_toFinset.mp hword)
      have hcount' : word.countP odd = fsCnt odd m :=
        hperm.countP_eq odd |>.trans hletters
      have hlmap : (Sum.inr i :: Sum.inr c :: word.map Sum.inr).map
          (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) =
            b i :: b c :: word.map ⇑b := by
        rw [List.map_cons, List.map_cons, Sum.elim_inr, Sum.elim_inr,
          fsUnit_map_inr_elim Y B]
      have hv := ordinaryCor_hvanish Y b deg odd hodd hb B cor hIn d 0
        (Sum.inr i :: Sum.inr c :: word.map Sum.inr) (Sum.inr a) ?_
      · rw [hlmap] at hv
        simp only [hevalC_def]
        exact hv
      · have hcp : (Sum.elim odd odd) ∘ Sum.inr = odd := rfl
        rw [List.countP_cons, List.countP_cons, List.countP_map, hcp, hcount',
          Sum.elim_inr, Sum.elim_inr, Sum.elim_inr]
        omega
    rw [hL, hR, hDa_def, hDc_def,
      descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero odd m evalA hvanA,
      descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero odd m evalC hvanC]
    simp
  · have hEven : (fsPar (odd i) + fsPar (odd a) + fsCnt odd m + fsPar (odd c)) % 2 = 0 := by
      have hmod := Nat.mod_lt (fsPar (odd i) + fsPar (odd a) + fsCnt odd m +
        fsPar (odd c)) (by decide : 0 < 2)
      omega
    have hsk : s' = fsPar (odd i) * fsCnt odd m := by
      rw [hs'_def, hod]
      cases odd i <;> simp
    have hepsAa : epsA = if odd a = true ∧ fsCnt odd m % 2 = 1 then (-1 : ℂ) else 1 := by
      simp only [hepsA_def, hodddeg a, hod, Nat.odd_iff]
    have hepsCc : epsC = if odd c = true ∧ fsCnt odd m % 2 = 1 then (-1 : ℂ) else 1 := by
      simp only [hepsC_def, hodddeg c, hod, Nat.odd_iff]
    rw [hL, hR, hD, hsk, hepsAa, hepsCc]
    have hd := ordinaryFSUnitarity_hFrob_sign (odd i) (odd a) (odd c) (fsCnt odd m) hEven
    rw [show ((if odd a = true ∧ fsCnt odd m % 2 = 1 then (-1 : ℂ) else 1) *
          ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd m + fsPar (odd a) * fsPar (odd c) +
            fsPar (odd c) * fsCnt odd m) * Dc)) =
        ((if odd a = true ∧ fsCnt odd m % 2 = 1 then (-1 : ℂ) else 1) *
          (-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd m + fsPar (odd a) * fsPar (odd c) +
            fsPar (odd c) * fsCnt odd m)) * Dc from by ring, hd]
    ring

end HodgeAtoms
