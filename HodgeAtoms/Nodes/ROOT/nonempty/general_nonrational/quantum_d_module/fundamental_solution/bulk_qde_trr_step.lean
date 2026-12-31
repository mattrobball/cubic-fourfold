module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.sorted
public import HodgeAtoms.Nodes.def.iritani.fourier_left_bulk_coefficient.insert
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The positive-loop step of the bulk QDE identity for an abstract correlator family:
from graded symmetry of the insertions (in the list at every cotangent power, and in
the full marking tuple at power zero), multilinearity of the insertions, the dual-basis
gluing identity, parity vanishing, and the topological recursion relation in subset
form, the left-derivative coefficient at loop level `k + 1` against the bulk monomial
`m + e_i` equals the antidiagonal assembly over splittings of the degree and of `m`
of the fundamental solution applied to the product loop at `i, t`. -/
@[blueprint "bulk_qde_trr_step"]
theorem bulkQDETRRStep {A H D I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H]
    [Module A H] [AddCommMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D]
    [LinearOrder I] [Fintype I] [DecidableEq I]
    (B : H ≃ₗ[A] Module.Dual A H) (Btab : Module.Basis I A H) (dualIns : I → H)
    (deg : I → ℕ) (odd : I → Bool)
    (cor : D → ℕ → List H → Module.Dual A H)
    (hsymList : ∀ (d : D) (k : ℕ) (l₁ : List (I ⊕ I)) (x y : I ⊕ I) (l₂ : List (I ⊕ I)),
      cor d k ((l₁ ++ x :: y :: l₂).map (Sum.elim dualIns ⇑Btab)) =
        ((-1 : A) ^ (if (Sum.elim odd odd) x = true ∧ (Sum.elim odd odd) y = true
          then 1 else 0)) •
          cor d k ((l₁ ++ y :: x :: l₂).map (Sum.elim dualIns ⇑Btab)))
    (hsymFull0 : ∀ (d : D) (l₁ : List (I ⊕ I)) (x y : I ⊕ I),
      cor d 0 ((l₁ ++ [x]).map (Sum.elim dualIns ⇑Btab)) (Sum.elim dualIns ⇑Btab y) =
        ((-1 : A) ^ (if (Sum.elim odd odd) x = true ∧ (Sum.elim odd odd) y = true
          then 1 else 0)) •
          cor d 0 ((l₁ ++ [y]).map (Sum.elim dualIns ⇑Btab)) (Sum.elim dualIns ⇑Btab x))
    (hmulSmul : ∀ (d : D) (k : ℕ) (l₁ l₂ : List H) (c : A) (x : H),
      cor d k (l₁ ++ (c • x) :: l₂) = c • cor d k (l₁ ++ x :: l₂))
    (hmulAdd : ∀ (d : D) (k : ℕ) (l₁ l₂ : List H) (x y : H),
      cor d k (l₁ ++ (x + y) :: l₂) = cor d k (l₁ ++ x :: l₂) + cor d k (l₁ ++ y :: l₂))
    (hglue : ∀ (F : Module.Dual A H) (G : H →ₗ[A] A),
      G (B.symm F) = ∑ e : I, ((-1 : A) ^ (if odd e = true then 1 else 0)) *
        F (dualIns e) * G (Btab e))
    (hvanish : ∀ (d : D) (k : ℕ) (l : List (I ⊕ I)) (z : I ⊕ I),
      (l.countP (Sum.elim odd odd) +
        (if (Sum.elim odd odd) z = true then 1 else 0)) % 2 = 1 →
      cor d k (l.map (Sum.elim dualIns ⇑Btab)) (Sum.elim dualIns ⇑Btab z) = 0)
    (hTRR : ∀ (d : D) (k : ℕ) (i t : I) (γ : List I) (z : H) (oz : Bool),
      cor d (k + 1) (Btab t :: Btab i :: γ.map (⇑Btab)) z =
        ∑ dg ∈ Finset.antidiagonal d, ∑ S : Finset (Fin γ.length), ∑ e : I,
          ((-1 : A) ^ ((∑ p ∈ S, deg (γ.get p) * (deg i + deg t +
              ∑ q ∈ Sᶜ.filter (· < p), deg (γ.get q))) +
            (if odd i = true ∧ odd t = true then 1 else 0) +
            (if odd t = true then
              (List.ofFn (γ.get ∘ (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
            (if oz = true then (if odd i = true then 1 else 0) +
              (if odd t = true then 1 else 0) + γ.countP odd else 0) +
            (if oz = true then
              (List.ofFn (γ.get ∘ (S.orderEmbOfFin rfl))).countP odd +
                (if odd e = true then 1 else 0) else 0) +
            (if odd e = true then 1 + (if odd i = true then 1 else 0) +
              (if odd t = true then 1 else 0) +
              (List.ofFn (γ.get ∘ (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
          cor dg.1 k (((List.ofFn (γ.get ∘ (S.orderEmbOfFin rfl))).map (⇑Btab)) ++
            [Btab e]) z *
          cor dg.2 0 (dualIns e :: Btab i ::
            (List.ofFn (γ.get ∘ (Sᶜ.orderEmbOfFin rfl))).map (⇑Btab)) (Btab t))
    (hdegodd : ∀ j, Odd (deg j) ↔ odd j = true)
    (htwo : ∀ (kk : ℕ) (x z : H), cor 0 kk [x] z = 0)
    (i t : I) (d : D) (m : I →₀ ℕ) (k : ℕ)
    (hsq : ∀ j, odd j = true → m j ≤ 1) :
    (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : A) •
        (((-1 : A) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) •
          descendantBulkCoefficient odd (m + Finsupp.single i 1)
            (fun word => cor d (k + 1) (Btab t :: word.map (⇑Btab))))) =
      ∑ dg ∈ Finset.antidiagonal d, ∑ pw ∈ Finset.antidiagonal m,
        B (bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
              (((pw.1.toMultiset.sort (· ≤ ·)) ++
                (pw.2.toMultiset.sort (· ≤ ·))).get) •
            (Btab.repr (((-1 : A) ^ (if odd i = true then
                pw.1.toMultiset.toList.countP odd else 0)) •
              B.symm (descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                  word.map (⇑Btab)))))).sum
              (fun o c => c • genusZeroFundamentalSolution B (⇑Btab) odd cor
                (Btab o) (odd o) dg.2 pw.2 (k + 1))) := by
  classical
  have hcast : ∀ (q : ℚ) (x : Module.Dual A H), algebraMap ℚ A q • x = q • x :=
    fun q x => algebraMap_smul A q x
  have hcastA : ∀ (q : ℚ) (x : A), algebraMap ℚ A q • x = q • x :=
    fun q x => algebraMap_smul A q x
  have hsymC : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
      cor d (k + 1) (Btab t :: (l₁ ++ x :: y :: l₂).map ⇑Btab) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          cor d (k + 1) (Btab t :: (l₁ ++ y :: x :: l₂).map ⇑Btab) := by
    intro l₁ x y l₂
    have h := hsymList d (k + 1) (Sum.inr t :: l₁.map Sum.inr) (Sum.inr x) (Sum.inr y)
      (l₂.map Sum.inr)
    have e1 : ((Sum.inr t :: l₁.map Sum.inr) ++ Sum.inr x :: Sum.inr y ::
        l₂.map Sum.inr).map (Sum.elim dualIns ⇑Btab) =
        Btab t :: (l₁ ++ x :: y :: l₂).map ⇑Btab := by
      simp [List.map_append, List.map_map, Function.comp_def]
    have e2 : ((Sum.inr t :: l₁.map Sum.inr) ++ Sum.inr y :: Sum.inr x ::
        l₂.map Sum.inr).map (Sum.elim dualIns ⇑Btab) =
        Btab t :: (l₁ ++ y :: x :: l₂).map ⇑Btab := by
      simp [List.map_append, List.map_map, Function.comp_def]
    rw [e1, e2] at h
    rw [h]
    rw [← hcast]
    by_cases hc : odd x = true ∧ odd y = true
    · have hc' : Sum.elim odd odd (Sum.inr x) = true ∧
          Sum.elim odd odd (Sum.inr y) = true := by simpa using hc
      rw [if_pos hc', if_pos hc]
      congr 1
      simp only [map_ratCast, map_pow, map_neg, map_one]
    · have hc' : ¬ (Sum.elim odd odd (Sum.inr x) = true ∧
          Sum.elim odd odd (Sum.inr y) = true) := by simpa using hc
      rw [if_neg hc', if_neg hc]
      congr 1
      simp only [map_ratCast, map_pow, map_neg, map_one]
  have hsymC' : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
      cor d (k + 1) (Btab t :: Btab i :: (l₁ ++ x :: y :: l₂).map ⇑Btab) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          cor d (k + 1) (Btab t :: Btab i :: (l₁ ++ y :: x :: l₂).map ⇑Btab) := by
    intro l₁ x y l₂
    have h := hsymList d (k + 1) (Sum.inr t :: Sum.inr i :: l₁.map Sum.inr) (Sum.inr x)
      (Sum.inr y) (l₂.map Sum.inr)
    have e1 : ((Sum.inr t :: Sum.inr i :: l₁.map Sum.inr) ++ Sum.inr x :: Sum.inr y ::
        l₂.map Sum.inr).map (Sum.elim dualIns ⇑Btab) =
        Btab t :: Btab i :: (l₁ ++ x :: y :: l₂).map ⇑Btab := by
      simp [List.map_append, List.map_map, Function.comp_def]
    have e2 : ((Sum.inr t :: Sum.inr i :: l₁.map Sum.inr) ++ Sum.inr y :: Sum.inr x ::
        l₂.map Sum.inr).map (Sum.elim dualIns ⇑Btab) =
        Btab t :: Btab i :: (l₁ ++ y :: x :: l₂).map ⇑Btab := by
      simp [List.map_append, List.map_map, Function.comp_def]
    rw [e1, e2] at h
    rw [h]
    rw [← hcast]
    by_cases hc : odd x = true ∧ odd y = true
    · have hc' : Sum.elim odd odd (Sum.inr x) = true ∧
          Sum.elim odd odd (Sum.inr y) = true := by simpa using hc
      rw [if_pos hc', if_pos hc]
      congr 1
      simp only [map_ratCast, map_pow, map_neg, map_one]
    · have hc' : ¬ (Sum.elim odd odd (Sum.inr x) = true ∧
          Sum.elim odd odd (Sum.inr y) = true) := by simpa using hc
      rw [if_neg hc', if_neg hc]
      congr 1
      simp only [map_ratCast, map_pow, map_neg, map_one]
  have hLHS : (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : A) •
        (((-1 : A) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) •
          descendantBulkCoefficient odd (m + Finsupp.single i 1)
            (fun word => cor d (k + 1) (Btab t :: word.map (⇑Btab))))) =
      ((-1 : A) ^ (if odd t = true then
          (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) •
        (((-1 : A) ^ (if odd i = true then
            m.toMultiset.countP (fun j => odd j = true) else 0)) •
          descendantBulkCoefficient odd m
            (fun w => cor d (k + 1) (Btab t :: Btab i :: w.map (⇑Btab)))) := by
    have hins := fourierLeft_insert_descendantBulkCoefficient odd
      (fun word => cor d (k + 1) (Btab t :: word.map ⇑Btab)) hsymC i m
    have hins' : (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : A)) •
          descendantBulkCoefficient odd (m + Finsupp.single i 1)
            (fun word => cor d (k + 1) (Btab t :: word.map (⇑Btab))) =
        ((-1 : A) ^ (if odd i = true then
            m.toMultiset.countP (fun j => odd j = true) else 0)) •
          descendantBulkCoefficient odd m
            (fun w => cor d (k + 1) (Btab t :: Btab i :: w.map (⇑Btab))) := by
      rw [← hcast, ← hcast] at hins
      push_cast at hins
      simp only [map_intCast] at hins
      exact hins
    calc (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : A) •
          (((-1 : A) ^ (if odd t = true then
              (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) •
            descendantBulkCoefficient odd (m + Finsupp.single i 1)
              (fun word => cor d (k + 1) (Btab t :: word.map (⇑Btab))))) =
        ((-1 : A) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) •
          ((((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : A)) •
            descendantBulkCoefficient odd (m + Finsupp.single i 1)
              (fun word => cor d (k + 1) (Btab t :: word.map (⇑Btab)))) := by
          rw [smul_comm]
      _ = ((-1 : A) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) •
          (((-1 : A) ^ (if odd i = true then
              m.toMultiset.countP (fun j => odd j = true) else 0)) •
            descendantBulkCoefficient odd m
              (fun w => cor d (k + 1) (Btab t :: Btab i :: w.map (⇑Btab)))) := by
          rw [hins']
  have hsorted := descendantBulkCoefficient_eq_sorted odd
    (fun w => cor d (k + 1) (Btab t :: Btab i :: w.map (⇑Btab))) hsymC' m
    (fun j _ hj => hsq j hj)
  have hRHS : ∀ (dg : D × D) (pw : (I →₀ ℕ) × (I →₀ ℕ)),
      B (bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
            (((pw.1.toMultiset.sort (· ≤ ·)) ++
              (pw.2.toMultiset.sort (· ≤ ·))).get) •
          (Btab.repr (((-1 : A) ^ (if odd i = true then
                pw.1.toMultiset.toList.countP odd else 0)) •
              B.symm (descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                  word.map (⇑Btab)))))).sum
            (fun o c => c • genusZeroFundamentalSolution B (⇑Btab) odd cor
              (Btab o) (odd o) dg.2 pw.2 (k + 1))) =
        (if dg.2 = 0 ∧ pw.2 = 0 then 0 else
          (bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
              (((pw.1.toMultiset.sort (· ≤ ·)) ++
                (pw.2.toMultiset.sort (· ≤ ·))).get) • ∑ o : I,
            (((-1 : A) ^ (if odd i = true then
                  pw.1.toMultiset.toList.countP odd else 0)) *
              ((-1 : A) ^ (if odd o = true then 1 else 0)) *
              ((-1 : A) ^ (if odd o = true then
                  pw.2.toMultiset.toList.countP odd else 0))) •
              ((descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                  (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                      Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                    word.map (⇑Btab))) (dualIns o)) •
                descendantBulkCoefficient odd pw.2
                  (fun word => cor dg.2 k (Btab o :: word.map (⇑Btab)))))) := by
    intro dg pw
    by_cases hz : dg.2 = 0 ∧ pw.2 = 0
    · rw [if_pos hz]
      have hzG : ∀ o : I, genusZeroFundamentalSolution B (⇑Btab) odd cor
          (Btab o) (odd o) dg.2 pw.2 (k + 1) = 0 := by
        intro o
        simp [genusZeroFundamentalSolution, hz]
      have hsum0 : (Btab.repr (((-1 : A) ^ (if odd i = true then
            pw.1.toMultiset.toList.countP odd else 0)) •
          B.symm (descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
            (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
              word.map (⇑Btab)))))).sum
          (fun o c => c • genusZeroFundamentalSolution B (⇑Btab) odd cor
            (Btab o) (odd o) dg.2 pw.2 (k + 1)) = 0 := by
        rw [Finsupp.sum_fintype _ _ (fun o => by simp)]
        simp [hzG]
      rw [hsum0]; simp
    · rw [if_neg hz]
      have hGFS : ∀ o : I, genusZeroFundamentalSolution B (⇑Btab) odd cor
            (Btab o) (odd o) dg.2 pw.2 (k + 1) =
          ((-1 : A) ^ (if odd o = true then
              pw.2.toMultiset.toList.countP odd else 0)) •
            B.symm (descendantBulkCoefficient odd pw.2
              (fun word => cor dg.2 k (Btab o :: word.map (⇑Btab)))) := by
        intro o
        simp [genusZeroFundamentalSolution, hz]
      have hrepr : ∀ o : I,
          (Btab.repr (((-1 : A) ^ (if odd i = true then
                pw.1.toMultiset.toList.countP odd else 0)) •
              B.symm (descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                  word.map (⇑Btab)))))) o =
            ((-1 : A) ^ (if odd i = true then
                pw.1.toMultiset.toList.countP odd else 0)) *
              (((-1 : A) ^ (if odd o = true then 1 else 0)) *
                (descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                  (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                      Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                    word.map (⇑Btab))) (dualIns o))) := by
        intro o
        change Btab.coord o _ = _
        rw [map_smul, smul_eq_mul, hglue _ (Btab.coord o)]
        rw [Finset.sum_eq_single o]
        · simp [Module.Basis.coord_apply]
        · intro e _ heo
          simp [Module.Basis.coord_apply, Ne.symm heo]
        · simp
      rw [map_zsmul]
      congr 1
      rw [Finsupp.sum_fintype _ _ (fun o => by simp)]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [map_smul B, hGFS o, map_smul B, LinearEquiv.apply_symm_apply, hrepr o,
        smul_smul, smul_smul]
      congr 1
      ring

  have bubbleLeft : ∀ (dd : D) (kk : ℕ) (pref L : List (I ⊕ I)) (e : I ⊕ I) (z : H),
      cor dd kk (((pref ++ L).map (Sum.elim dualIns ⇑Btab)) ++
          [Sum.elim dualIns ⇑Btab e]) z =
        ((-1 : A) ^ (if (Sum.elim odd odd) e = true then
            L.countP (Sum.elim odd odd) else 0)) •
          cor dd kk ((pref ++ e :: L).map (Sum.elim dualIns ⇑Btab)) z := by
    intro dd kk pref L
    induction L generalizing pref with
    | nil =>
      intro e z
      simp
    | cons x L ih =>
      intro e z
      have hIH := ih (pref := pref ++ [x]) e z
      have hswap := LinearMap.congr_fun (hsymList dd kk pref x e L) z
      simp only [List.map_append, List.append_assoc, List.singleton_append, List.map_cons,
        List.map_nil, List.append_nil] at hIH hswap ⊢
      rw [hIH, hswap, LinearMap.smul_apply, smul_smul, ← pow_add]
      congr 2
      by_cases he : (Sum.elim odd odd) e = true <;>
        by_cases hx : (Sum.elim odd odd) x = true <;>
        simp [he, hx, List.countP_cons] <;> omega
  have bubbleRight : ∀ (dd : D) (pref L : List (I ⊕ I)) (a : I ⊕ I) (z : H),
      cor dd 0 ((pref ++ a :: L).map (Sum.elim dualIns ⇑Btab)) z =
        ((-1 : A) ^ (if (Sum.elim odd odd) a = true then
            L.countP (Sum.elim odd odd) else 0)) •
          cor dd 0 ((pref ++ L ++ [a]).map (Sum.elim dualIns ⇑Btab)) z := by
    intro dd pref L
    induction L generalizing pref with
    | nil =>
      intro a z
      simp [List.append_assoc]
    | cons x L ih =>
      intro a z
      have hswap := LinearMap.congr_fun (hsymList dd 0 pref a x L) z
      have hIH := ih (pref := pref ++ [x]) a z
      simp only [List.map_append, List.append_assoc, List.singleton_append, List.map_cons,
        List.map_nil, List.append_nil] at hswap hIH ⊢
      rw [hswap, LinearMap.smul_apply, hIH, smul_smul, ← pow_add]
      congr 2
      by_cases ha : (Sum.elim odd odd) a = true <;>
        by_cases hx : (Sum.elim odd odd) x = true <;>
        simp [ha, hx, List.countP_cons] <;> omega
  have hreorder2 : ∀ (dd : D) (e i t : I) (w : List I),
      cor dd 0 (dualIns e :: Btab i :: w.map (⇑Btab)) (Btab t) =
        ((-1 : A) ^ ((if odd e = true ∧ odd i = true then 1 else 0) +
            (if odd e = true then w.countP odd else 0) +
            (if odd e = true ∧ odd t = true then 1 else 0) +
            (if odd t = true then w.countP odd else 0))) •
          cor dd 0 (Btab i :: Btab t :: w.map (⇑Btab)) (dualIns e) := by
    intro dd e i t w
    have hA := LinearMap.congr_fun (hsymList dd 0 [] (Sum.inl e) (Sum.inr i)
      (w.map Sum.inr)) (Btab t)
    have hB := bubbleRight dd [Sum.inr i] (w.map Sum.inr) (Sum.inl e) (Btab t)
    have hC := hsymFull0 dd ([Sum.inr i] ++ w.map Sum.inr) (Sum.inl e) (Sum.inr t)
    have hD := bubbleLeft dd 0 [Sum.inr i] (w.map Sum.inr) (Sum.inr t) (dualIns e)
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.append_nil, List.nil_append, List.singleton_append, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr] at hA hB hC hD ⊢
    rw [hA, LinearMap.smul_apply, hB, hC, hD]
    rw [smul_smul, smul_smul, smul_smul, ← pow_add, ← pow_add, ← pow_add]
    congr 2
    have hcount : (w.map Sum.inr).countP (Sum.elim odd odd) = w.countP odd := by
      rw [List.countP_map]
      rfl
    rw [hcount]
    by_cases he : odd e = true <;> by_cases ht : odd t = true <;>
      by_cases hi : odd i = true <;> simp [he, ht, hi] <;> omega
  have hfinal : ∀ z : H,
      descendantBulkCoefficient odd m
          (fun w => cor d (k + 1) (Btab t :: Btab i :: w.map (⇑Btab))) z =
        (((-1 : A) ^ (if odd t = true then (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) * ((-1 : A) ^ (if odd i = true then m.toMultiset.countP (fun j => odd j = true) else 0))) *
          (∑ dg ∈ Finset.antidiagonal d, ∑ pw ∈ Finset.antidiagonal m,
          (if dg.2 = 0 ∧ pw.2 = 0 then 0 else
            ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                (((pw.1.toMultiset.sort (· ≤ ·)) ++
                  (pw.2.toMultiset.sort (· ≤ ·))).get) : A) * ∑ o : I,
              (((-1 : A) ^ (if odd i = true then
                    pw.1.toMultiset.toList.countP odd else 0)) *
                ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                ((-1 : A) ^ (if odd o = true then
                    pw.2.toMultiset.toList.countP odd else 0))) *
                ((descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                    (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                        Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                      word.map (⇑Btab))) (dualIns o)) *
                  (descendantBulkCoefficient odd pw.2
                    (fun word => cor dg.2 k (Btab o :: word.map (⇑Btab))) z))))) := by
    intro z
    show descendantBulkCoefficient odd m (fun w => cor d (k + 1) (Btab t :: Btab i :: w.map (⇑Btab))) z = (((-1 : A) ^ (if odd t = true then (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) * ((-1 : A) ^ (if odd i = true then m.toMultiset.countP (fun j => odd j = true) else 0))) *
                  (∑ dg ∈ Finset.antidiagonal d,
                  ∑ pw ∈ Finset.antidiagonal m,
                  (if dg.2 = 0 ∧ pw.2 = 0 then 0 else
                    ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                        (((pw.1.toMultiset.sort (· ≤ ·)) ++
                          (pw.2.toMultiset.sort (· ≤ ·))).get) : A) * ∑ o : I,
                      (((-1 : A) ^ (if odd i = true then
                            pw.1.toMultiset.toList.countP odd else 0)) *
                        ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                        ((-1 : A) ^ (if odd o = true then
                            pw.2.toMultiset.toList.countP odd else 0))) *
                        ((descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                            (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                                Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                              word.map (⇑Btab))) (dualIns o)) *
                          (descendantBulkCoefficient odd pw.2
                            (fun word => cor dg.2 k (Btab o :: word.map (⇑Btab))) z)))))
    have hL : descendantBulkCoefficient odd m
          (fun w => cor d (k + 1) (Btab t :: Btab i :: w.map (⇑Btab))) z =
        (algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
          (((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
              (m.toMultiset.countP (fun j => odd j = true) - 1) / 2)) *
            cor d (k + 1) (Btab t :: Btab i ::
              (m.toMultiset.sort (· ≤ ·)).map (⇑Btab)) z) := by
      rw [hsorted, LinearMap.smul_apply, LinearMap.smul_apply, ← hcastA, ← hcastA,
        smul_eq_mul, smul_eq_mul]
      congr 1
      congr 1
      simp
    exact calc
      descendantBulkCoefficient odd m
            (fun w => cor d (k + 1) (Btab t :: Btab i :: w.map (⇑Btab))) z
        = (algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
            (((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                (m.toMultiset.countP (fun j => odd j = true) - 1) / 2)) *
              cor d (k + 1) (Btab t :: Btab i ::
                (m.toMultiset.sort (· ≤ ·)).map (⇑Btab)) z) := hL
      _ = (algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
            (((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                (m.toMultiset.countP (fun j => odd j = true) - 1) / 2)) *
              ∑ dg ∈ Finset.antidiagonal d,
                ∑ S : Finset (Fin (m.toMultiset.sort (· ≤ ·)).length),
                  ∑ e : I, ((-1 : A) ^ ((∑ p ∈ S, deg ((m.toMultiset.sort (· ≤ ·)).get p) *
                      (deg i + deg t + ∑ q ∈ Sᶜ.filter (· < p),
                        deg ((m.toMultiset.sort (· ≤ ·)).get q))) +
                    (if odd i = true ∧ odd t = true then 1 else 0) +
                    (if odd t = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                    (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                      (if odd t = true then 1 else 0) +
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
                    cor dg.1 k (((List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (S.orderEmbOfFin rfl))).map (⇑Btab)) ++ [Btab e]) z *
                    cor dg.2 0 (dualIns e :: Btab i ::
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).map (⇑Btab)) (Btab t)) := by
          congr 1
          congr 1
          simp only [hTRR d k i t (m.toMultiset.sort (· ≤ ·)) z false,
            Bool.false_eq_true, ↓reduceIte, add_zero]
      _ = ∑ dg ∈ Finset.antidiagonal d,
            ∑ S : Finset (Fin (m.toMultiset.sort (· ≤ ·)).length), ∑ e : I,
              ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                    (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                ((((-1 : A) ^ ((∑ p ∈ S, deg ((m.toMultiset.sort (· ≤ ·)).get p) *
                      (deg i + deg t + ∑ q ∈ Sᶜ.filter (· < p),
                        deg ((m.toMultiset.sort (· ≤ ·)).get q))) +
                    (if odd i = true ∧ odd t = true then 1 else 0) +
                    (if odd t = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                    (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                      (if odd t = true then 1 else 0) +
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
                  ((-1 : A) ^ (if odd e = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (S.orderEmbOfFin rfl))).countP odd else 0)) *
                  ((-1 : A) ^ ((if odd e = true ∧ odd i = true then 1 else 0) +
                      (if odd e = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                      (if odd e = true ∧ odd t = true then 1 else 0) +
                      (if odd t = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0)))) *
                (cor dg.1 k (Btab e ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (S.orderEmbOfFin rfl))).map (⇑Btab)) z *
                  cor dg.2 0 (Btab i :: Btab t ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (Sᶜ.orderEmbOfFin rfl))).map (⇑Btab)) (dualIns e))) := by
          simp only [← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro dg _
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro e _
          have hb := bubbleLeft dg.1 k []
            ((List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
              (S.orderEmbOfFin rfl))).map Sum.inr) (Sum.inr e) z
          simp only [List.nil_append, List.append_nil, List.map_map, List.map_cons,
            Sum.elim_inr, Sum.elim_comp_inr, List.countP_map] at hb
          rw [hb, hreorder2 dg.2 e i t
            (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘ (Sᶜ.orderEmbOfFin rfl)))]
          simp only [smul_eq_mul]
          ring
      _ = (((-1 : A) ^ (if odd t = true then (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) * ((-1 : A) ^ (if odd i = true then m.toMultiset.countP (fun j => odd j = true) else 0))) *
            (∑ dg ∈ Finset.antidiagonal d,
            ∑ pw ∈ Finset.antidiagonal m,
            (if dg.2 = 0 ∧ pw.2 = 0 then 0 else
              ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                  (((pw.1.toMultiset.sort (· ≤ ·)) ++
                    (pw.2.toMultiset.sort (· ≤ ·))).get) : A) * ∑ o : I,
                (((-1 : A) ^ (if odd i = true then
                      pw.1.toMultiset.toList.countP odd else 0)) *
                  ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                  ((-1 : A) ^ (if odd o = true then
                      pw.2.toMultiset.toList.countP odd else 0))) *
                  ((descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                      (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                          Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                        word.map (⇑Btab))) (dualIns o)) *
                    (descendantBulkCoefficient odd pw.2
                      (fun word => cor dg.2 k (Btab o :: word.map (⇑Btab))) z))))) := by
          show ∑ dg ∈ Finset.antidiagonal d,
            ∑ S : Finset (Fin (m.toMultiset.sort (· ≤ ·)).length), ∑ e : I,
              ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                    (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                ((((-1 : A) ^ ((∑ p ∈ S, deg ((m.toMultiset.sort (· ≤ ·)).get p) *
                      (deg i + deg t + ∑ q ∈ Sᶜ.filter (· < p),
                        deg ((m.toMultiset.sort (· ≤ ·)).get q))) +
                    (if odd i = true ∧ odd t = true then 1 else 0) +
                    (if odd t = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                    (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                      (if odd t = true then 1 else 0) +
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
                  ((-1 : A) ^ (if odd e = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (S.orderEmbOfFin rfl))).countP odd else 0)) *
                  ((-1 : A) ^ ((if odd e = true ∧ odd i = true then 1 else 0) +
                      (if odd e = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                      (if odd e = true ∧ odd t = true then 1 else 0) +
                      (if odd t = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0)))) *
                (cor dg.1 k (Btab e ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (S.orderEmbOfFin rfl))).map (⇑Btab)) z *
                  cor dg.2 0 (Btab i :: Btab t ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (Sᶜ.orderEmbOfFin rfl))).map (⇑Btab)) (dualIns e))) =
              (((-1 : A) ^ (if odd t = true then (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) * ((-1 : A) ^ (if odd i = true then m.toMultiset.countP (fun j => odd j = true) else 0))) *
                    (∑ dg ∈ Finset.antidiagonal d,
                    ∑ pw ∈ Finset.antidiagonal m,
                    (if dg.2 = 0 ∧ pw.2 = 0 then 0 else
                      ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                          (((pw.1.toMultiset.sort (· ≤ ·)) ++
                            (pw.2.toMultiset.sort (· ≤ ·))).get) : A) * ∑ o : I,
                        (((-1 : A) ^ (if odd i = true then
                              pw.1.toMultiset.toList.countP odd else 0)) *
                          ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                          ((-1 : A) ^ (if odd o = true then
                              pw.2.toMultiset.toList.countP odd else 0))) *
                          ((descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                              (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                                  Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                                word.map (⇑Btab))) (dualIns o)) *
                            (descendantBulkCoefficient odd pw.2
                              (fun word => cor dg.2 k (Btab o :: word.map (⇑Btab))) z)))))
          set w₀ := m.toMultiset.sort (· ≤ ·) with hw₀def
          set pw2of : Finset (Fin w₀.length) → (I →₀ ℕ) :=
            fun S => ∑ p ∈ S, Finsupp.single (w₀.get p) 1 with hpw2of
          have hle : ∀ S : Finset (Fin w₀.length), pw2of S ≤ m := by
            intro S
            rw [Finsupp.le_iff]
            intro j _hj
            have hmono : (pw2of S).toMultiset ≤ (pw2of Finset.univ).toMultiset := by
              rw [hpw2of]
              dsimp only
              rw [Finsupp.toMultiset_sum, Finsupp.toMultiset_sum]
              simp only [Finsupp.toMultiset_single, one_smul]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                (fun p _ _ => zero_le)
            have huniv_ms : (pw2of Finset.univ).toMultiset = m.toMultiset := by
              rw [hpw2of]
              dsimp only
              rw [Finsupp.toMultiset_sum]
              simp only [Finsupp.toMultiset_single, one_smul]
              have htop : m.toMultiset = ↑w₀ := by
                rw [hw₀def]
                exact (Multiset.sort_eq _ _).symm
              rw [htop]
              ext j
              rw [Multiset.coe_count]
              have hgen : ∀ (l : List I),
                  Multiset.count j (∑ p : Fin l.length, {l.get p}) = l.count j := by
                intro l
                induction l with
                | nil => simp
                | cons x xs ih =>
                  simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
                    Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
                    List.getElem_cons_succ, Multiset.count_add, Multiset.count_singleton,
                    Multiset.coe_count, List.count_cons]
                  simp only [List.get_eq_getElem] at ih
                  rw [ih]
                  by_cases h : j = x
                  · simp only [h, beq_self_eq_true, eq_self_iff_true, if_true]
                    rw [add_comm]
                  · have h2 : ¬ (x == j) = true := fun hb => h (beq_iff_eq.mp hb).symm
                    simp [h, h2]
              exact hgen w₀
            rw [← Finsupp.count_toMultiset, ← Finsupp.count_toMultiset, ← huniv_ms]
            exact Multiset.le_iff_count.mp hmono j
          have hmeq : m = ∑ p : Fin w₀.length, Finsupp.single (w₀.get p) 1 := by
            have huniv_ms : (pw2of Finset.univ).toMultiset = m.toMultiset := by
              rw [hpw2of]
              dsimp only
              rw [Finsupp.toMultiset_sum]
              simp only [Finsupp.toMultiset_single, one_smul]
              have htop : m.toMultiset = ↑w₀ := by
                rw [hw₀def]
                exact (Multiset.sort_eq _ _).symm
              rw [htop]
              ext j
              rw [Multiset.coe_count]
              have hgen : ∀ (l : List I),
                  Multiset.count j (∑ p : Fin l.length, {l.get p}) = l.count j := by
                intro l
                induction l with
                | nil => simp
                | cons x xs ih =>
                  simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
                    Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
                    List.getElem_cons_succ, Multiset.count_add, Multiset.count_singleton,
                    Multiset.coe_count, List.count_cons]
                  simp only [List.get_eq_getElem] at ih
                  rw [ih]
                  by_cases h : j = x
                  · simp only [h, beq_self_eq_true, eq_self_iff_true, if_true]
                    rw [add_comm]
                  · have h2 : ¬ (x == j) = true := fun hb => h (beq_iff_eq.mp hb).symm
                    simp [h, h2]
              exact hgen w₀
            ext j
            rw [← Finsupp.count_toMultiset, ← huniv_ms, Finsupp.count_toMultiset]
          have hcount : ∀ (pw2 : I →₀ ℕ), (∀ j, pw2 j ≤ m j) →
              ((Finset.univ.powerset).filter (fun S => pw2of S = pw2)).card =
                ∏ j ∈ m.support, (m j).choose (pw2 j) := by
            intro pw2 hpw2
            exact bulkQDETRRCount w₀.get m pw2 hmeq hpw2
          have hmono : Monotone w₀.get := by
            intro a b hab
            rcases hab.eq_or_lt with rfl | hlt
            · exact le_refl _
            · exact List.pairwise_iff_get.mp (Multiset.pairwise_sort _ _) a b hlt
          have hsignid : ∀ (dg : D × D) (S : Finset (Fin w₀.length)) (e : I),
              ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                    (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                ((((-1 : A) ^ ((∑ p ∈ S, deg ((m.toMultiset.sort (· ≤ ·)).get p) *
                      (deg i + deg t + ∑ q ∈ Sᶜ.filter (· < p),
                        deg ((m.toMultiset.sort (· ≤ ·)).get q))) +
                    (if odd i = true ∧ odd t = true then 1 else 0) +
                    (if odd t = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                    (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                      (if odd t = true then 1 else 0) +
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
                  ((-1 : A) ^ (if odd e = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (S.orderEmbOfFin rfl))).countP odd else 0)) *
                  ((-1 : A) ^ ((if odd e = true ∧ odd i = true then 1 else 0) +
                      (if odd e = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                      (if odd e = true ∧ odd t = true then 1 else 0) +
                      (if odd t = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0)))) *
                (cor dg.2 k (Btab e ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (S.orderEmbOfFin rfl))).map (⇑Btab)) z *
                  cor dg.1 0 (Btab i :: Btab t ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (Sᶜ.orderEmbOfFin rfl))).map (⇑Btab)) (dualIns e))) =
                ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                  ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                      (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                  ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                      ((((m - pw2of S).toMultiset.sort (· ≤ ·)) ++
                        ((pw2of S).toMultiset.sort (· ≤ ·))).get) : A) *
                    (((-1 : A) ^ ((if odd i = true then
                          (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        (if odd t = true then
                          (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        ((m - pw2of S).toMultiset.countP (fun j => odd j = true) *
                          (pw2of S).toMultiset.countP (fun j => odd j = true)) +
                        (if odd i = true ∧ odd t = true then 1 else 0) +
                        (if odd t = true then
                          (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                          (if odd t = true then 1 else 0) +
                          (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        (if odd e = true then
                          (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        ((if odd e = true ∧ odd i = true then 1 else 0) +
                          (if odd e = true then
                            (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                          (if odd e = true ∧ odd t = true then 1 else 0) +
                          (if odd t = true then
                            (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0)))) *
                    (cor dg.2 k (Btab e ::
                        ((pw2of S).toMultiset.sort (· ≤ ·)).map (⇑Btab)) z *
                      cor dg.1 0 (Btab i :: Btab t ::
                        ((m - pw2of S).toMultiset.sort (· ≤ ·)).map (⇑Btab)) (dualIns e)))) := by
            intro dg S e
            have h := bulkQDETRRSignId Btab dualIns deg odd cor i t m k z w₀.get
              hmeq hmono hdegodd hsq dg S e
            simp only [hw₀def] at h
            simp only [hpw2of, hw₀def]
            rw [h]
          have hfold : ∀ (dg : D × D) (pw : (I →₀ ℕ) × (I →₀ ℕ)),
              pw ∈ Finset.antidiagonal m →
              ((∏ j ∈ m.support, (m j).choose (pw.2 j) : ℕ) : A) *
                  ∑ e : I, ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                    ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                        (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                    ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                        (((pw.1.toMultiset.sort (· ≤ ·)) ++
                          (pw.2.toMultiset.sort (· ≤ ·))).get) : A) *
                      (((-1 : A) ^ ((if odd i = true then
                            pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                          (if odd t = true then
                            pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                          (pw.1.toMultiset.countP (fun j => odd j = true) *
                            pw.2.toMultiset.countP (fun j => odd j = true)) +
                          (if odd i = true ∧ odd t = true then 1 else 0) +
                          (if odd t = true then
                            pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                          (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                            (if odd t = true then 1 else 0) +
                            pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                          (if odd e = true then
                            pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                          ((if odd e = true ∧ odd i = true then 1 else 0) +
                            (if odd e = true then
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true ∧ odd t = true then 1 else 0) +
                            (if odd t = true then
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0)))) *
                      (cor dg.2 k (Btab e ::
                          (pw.2.toMultiset.sort (· ≤ ·)).map (⇑Btab)) z *
                        cor dg.1 0 (Btab i :: Btab t ::
                          (pw.1.toMultiset.sort (· ≤ ·)).map (⇑Btab)) (dualIns e)))) =
                (((-1 : A) ^ (if odd t = true then pw.1.toMultiset.countP (fun j => odd j = true) + pw.2.toMultiset.countP (fun j => odd j = true) + (if odd i = true then 1 else 0) else 0)) * ((-1 : A) ^ (if odd i = true then (pw.1.toMultiset.countP (fun j => odd j = true) + pw.2.toMultiset.countP (fun j => odd j = true)) else 0))) * ((if dg.2 = 0 ∧ pw.2 = 0 then 0 else
                  ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                      (((pw.1.toMultiset.sort (· ≤ ·)) ++
                        (pw.2.toMultiset.sort (· ≤ ·))).get) : A) * ∑ o : I,
                    (((-1 : A) ^ (if odd i = true then
                          pw.1.toMultiset.toList.countP odd else 0)) *
                      ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                      ((-1 : A) ^ (if odd o = true then
                          pw.2.toMultiset.toList.countP odd else 0))) *
                      ((descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                          (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                              Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                            word.map (⇑Btab))) (dualIns o)) *
                        (descendantBulkCoefficient odd pw.2
                          (fun word => cor dg.2 k (Btab o :: word.map (⇑Btab))) z))))) := by
            intro dg pw hpw
            have hpwadd : pw.1 + pw.2 = m := Finset.mem_antidiagonal.mp hpw
            have hpm : ∀ j, pw.1 j + pw.2 j = m j := fun j => by
              have h2 : (pw.1 + pw.2) j = m j := by rw [hpwadd]
              rwa [Finsupp.add_apply] at h2
            have hsq1 : ∀ j ∈ pw.1.support, odd j = true → pw.1 j ≤ 1 := by
              intro j _ hj
              have h1 := hsq j hj
              have h2 := hpm j
              omega
            have hsq2 : ∀ j ∈ pw.2.support, odd j = true → pw.2 j ≤ 1 := by
              intro j _ hj
              have h1 := hsq j hj
              have h2 := hpm j
              omega
            have hc1 : pw.1.toMultiset.toList.countP odd =
                pw.1.toMultiset.countP (fun j => odd j = true) := by
              have h1 : (pw.1.toMultiset.toList : Multiset I).countP
                  (fun j => odd j = true) =
                  pw.1.toMultiset.toList.countP odd := by
                rw [Multiset.coe_countP] <;> congr 1 <;> funext j <;>
                  cases h : odd j <;> simp [h]
              rw [Multiset.coe_toList] at h1
              exact h1.symm
            have hc2 : pw.2.toMultiset.toList.countP odd =
                pw.2.toMultiset.countP (fun j => odd j = true) := by
              have h1 : (pw.2.toMultiset.toList : Multiset I).countP
                  (fun j => odd j = true) =
                  pw.2.toMultiset.toList.countP odd := by
                rw [Multiset.coe_countP] <;> congr 1 <;> funext j <;>
                  cases h : odd j <;> simp [h]
              rw [Multiset.coe_toList] at h1
              exact h1.symm
            have hcm : m.toMultiset.countP (fun j => odd j = true) =
                pw.1.toMultiset.countP (fun j => odd j = true) +
                  pw.2.toMultiset.countP (fun j => odd j = true) := by
              rw [← hpwadd, Finsupp.toMultiset_add, Multiset.countP_add]
            have hsymGen : ∀ (dd : D) (kk : ℕ) (pref : List I) (l₁ : List I) (x y : I)
                (l₂ : List I),
                cor dd kk (pref.map ⇑Btab ++ (l₁ ++ x :: y :: l₂).map ⇑Btab) =
                  ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
                    cor dd kk (pref.map ⇑Btab ++ (l₁ ++ y :: x :: l₂).map ⇑Btab) := by
              intro dd kk pref l₁ x y l₂
              have h := hsymList dd kk (pref.map Sum.inr ++ l₁.map Sum.inr)
                (Sum.inr x) (Sum.inr y) (l₂.map Sum.inr)
              have e1 : ((pref.map Sum.inr ++ l₁.map Sum.inr) ++ Sum.inr x :: Sum.inr y ::
                  l₂.map Sum.inr).map (Sum.elim dualIns ⇑Btab) =
                  pref.map ⇑Btab ++ (l₁ ++ x :: y :: l₂).map ⇑Btab := by
                simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
              have e2 : ((pref.map Sum.inr ++ l₁.map Sum.inr) ++ Sum.inr y :: Sum.inr x ::
                  l₂.map Sum.inr).map (Sum.elim dualIns ⇑Btab) =
                  pref.map ⇑Btab ++ (l₁ ++ y :: x :: l₂).map ⇑Btab := by
                simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
              rw [e1, e2] at h
              rw [h, ← hcast]
              by_cases hc : odd x = true ∧ odd y = true
              · have hc' : Sum.elim odd odd (Sum.inr x) = true ∧
                    Sum.elim odd odd (Sum.inr y) = true := by simpa using hc
                rw [if_pos hc', if_pos hc]
                congr 1
                simp only [map_ratCast, map_pow, map_neg, map_one]
              · have hc' : ¬ (Sum.elim odd odd (Sum.inr x) = true ∧
                    Sum.elim odd odd (Sum.inr y) = true) := by simpa using hc
                rw [if_neg hc', if_neg hc]
                congr 1
                simp only [map_ratCast, map_pow, map_neg, map_one]
            have hsym1 : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
                cor dg.1 0 (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                  (l₁ ++ x :: y :: l₂).map ⇑Btab) =
                  ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
                    cor dg.1 0 (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                  (l₁ ++ y :: x :: l₂).map ⇑Btab) := by
              intro l₁ x y l₂
              show cor dg.1 0 ([Btab i] ++ (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                  (l₁ ++ x :: y :: l₂).map ⇑Btab) =
                ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
                  cor dg.1 0 ([Btab i] ++ (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                  (l₁ ++ y :: x :: l₂).map ⇑Btab)
              rw [hmulSmul dg.1 0 [Btab i] ((l₁ ++ x :: y :: l₂).map ⇑Btab)
                  (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0))) (Btab t),
                hmulSmul dg.1 0 [Btab i] ((l₁ ++ y :: x :: l₂).map ⇑Btab)
                  (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0))) (Btab t)]
              show (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) •
                  cor dg.1 0 ([i, t].map ⇑Btab ++ (l₁ ++ x :: y :: l₂).map ⇑Btab)) =
                ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
                  (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) •
                    cor dg.1 0 ([i, t].map ⇑Btab ++ (l₁ ++ y :: x :: l₂).map ⇑Btab))
              rw [hsymGen dg.1 0 [i, t] l₁ x y l₂]
              simp only [← hcast, map_pow, map_neg, map_one]
              rw [smul_comm]
            have hsym2 : ∀ (o : I) (l₁ : List I) (x y : I) (l₂ : List I),
                cor dg.2 k (Btab o :: (l₁ ++ x :: y :: l₂).map ⇑Btab) =
                  ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
                    cor dg.2 k (Btab o :: (l₁ ++ y :: x :: l₂).map ⇑Btab) := by
              intro o l₁ x y l₂
              exact hsymGen dg.2 k [o] l₁ x y l₂
            have hDBC1 : ∀ o : I,
                (descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                  (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                    word.map ⇑Btab))) (dualIns o) =
                (algebraMap ℚ A ((pw.1.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                  (-1 : A) ^ (pw.1.toMultiset.countP (fun j => odd j = true) *
                    (pw.1.toMultiset.countP (fun j => odd j = true) - 1) / 2)) *
                  (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) *
                    cor dg.1 0 (Btab i :: Btab t ::
                      (pw.1.toMultiset.sort (· ≤ ·)).map ⇑Btab) (dualIns o)) := by
              intro o
              have h1 := descendantBulkCoefficient_eq_sorted odd
                (fun word => cor dg.1 0 (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                  Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                    word.map ⇑Btab)) hsym1 pw.1 hsq1
              have h2 : cor dg.1 0 (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                    (pw.1.toMultiset.sort (· ≤ ·)).map ⇑Btab) =
                  (((-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) •
                    cor dg.1 0 (Btab i :: Btab t ::
                      (pw.1.toMultiset.sort (· ≤ ·)).map ⇑Btab)) :=
                hmulSmul dg.1 0 [Btab i] _ _ (Btab t)
              rw [h1, h2]
              simp only [LinearMap.smul_apply, Algebra.smul_def, smul_eq_mul, map_pow,
                map_neg, map_one]
              ring
            have hDBC2 : ∀ o : I,
                (descendantBulkCoefficient odd pw.2 (fun word =>
                  cor dg.2 k (Btab o :: word.map ⇑Btab))) z =
                (algebraMap ℚ A ((pw.2.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                  (-1 : A) ^ (pw.2.toMultiset.countP (fun j => odd j = true) *
                    (pw.2.toMultiset.countP (fun j => odd j = true) - 1) / 2)) *
                  cor dg.2 k (Btab o ::
                    (pw.2.toMultiset.sort (· ≤ ·)).map ⇑Btab) z := by
              intro o
              have h1 := descendantBulkCoefficient_eq_sorted odd
                (fun word => cor dg.2 k (Btab o :: word.map ⇑Btab))
                (hsym2 o) pw.2 hsq2
              rw [h1]
              simp only [LinearMap.smul_apply, Algebra.smul_def, map_pow, map_neg,
                map_one]
              ring
            have hfact : ((∏ j ∈ m.support, ((m j).choose (pw.2 j) : ℚ)) *
                ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹) =
                ((pw.1.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                ((pw.2.prod fun _ n => (n.factorial : ℚ)))⁻¹ := by
              have hfact0 : ∀ j : I, ((m j).choose (pw.2 j) : ℚ) *
                  ((m j).factorial : ℚ)⁻¹ =
                  ((pw.1 j).factorial : ℚ)⁻¹ * ((pw.2 j).factorial : ℚ)⁻¹ := by
                intro j
                have hjm := hpm j
                have hle : pw.2 j ≤ m j := by omega
                have h1 : ((m j).choose (pw.2 j) : ℚ) * (pw.1 j).factorial *
                    (pw.2 j).factorial = (m j).factorial := by
                  have h2 := Nat.choose_mul_factorial_mul_factorial hle
                  rw [show m j - pw.2 j = pw.1 j by omega] at h2
                  have h3 : (((m j).choose (pw.2 j) * (pw.2 j).factorial *
                      (pw.1 j).factorial : ℕ) : ℚ) = ((m j).factorial : ℚ) := by
                    exact_mod_cast h2
                  push_cast at h3
                  linear_combination h3
                have hpos1 : ((pw.1 j).factorial : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                have hpos2 : ((pw.2 j).factorial : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                have hposm : ((m j).factorial : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                field_simp
                ring_nf at h1 ⊢
                linarith [h1]
              have hsub1 : pw.1.support ⊆ m.support := by
                intro j hj
                rw [Finsupp.mem_support_iff] at hj ⊢
                have h2 := hpm j
                omega
              have hsub2 : pw.2.support ⊆ m.support := by
                intro j hj
                rw [Finsupp.mem_support_iff] at hj ⊢
                have h2 := hpm j
                omega
              have hprod1 : ((pw.1.prod fun _ n => (n.factorial : ℚ)))⁻¹ =
                  ∏ j ∈ m.support, ((pw.1 j).factorial : ℚ)⁻¹ := by
                rw [Finsupp.prod, Finset.prod_inv_distrib]
                congr 1
                exact Finset.prod_subset hsub1 (fun j _ hj => by
                  simp [Finsupp.notMem_support_iff.mp hj])
              have hprod2 : ((pw.2.prod fun _ n => (n.factorial : ℚ)))⁻¹ =
                  ∏ j ∈ m.support, ((pw.2 j).factorial : ℚ)⁻¹ := by
                rw [Finsupp.prod, Finset.prod_inv_distrib]
                congr 1
                exact Finset.prod_subset hsub2 (fun j _ hj => by
                  simp [Finsupp.notMem_support_iff.mp hj])
              have hprodm : ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ =
                  ∏ j ∈ m.support, ((m j).factorial : ℚ)⁻¹ := by
                rw [Finsupp.prod, Finset.prod_inv_distrib]
              rw [hprodm, hprod1, hprod2, ← Finset.prod_mul_distrib,
                ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl (fun j _ => hfact0 j)
            have hfactcast : ((∏ j ∈ m.support, (m j).choose (pw.2 j) : ℕ) : A) *
                algebraMap ℚ A ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ =
                algebraMap ℚ A ((pw.1.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                algebraMap ℚ A ((pw.2.prod fun _ n => (n.factorial : ℚ)))⁻¹ := by
              have hcastprod : ((∏ j ∈ m.support, (m j).choose (pw.2 j) : ℕ) : A) =
                  algebraMap ℚ A (∏ j ∈ m.support, ((m j).choose (pw.2 j) : ℚ)) := by
                rw [Nat.cast_prod, map_prod]
                apply Finset.prod_congr rfl
                intro j _
                exact (map_natCast (algebraMap ℚ A) _).symm
              rw [hcastprod, ← map_mul, hfact, map_mul]
            have hrcast : ∀ a b : ℕ,
                (((a + b) * ((a + b) - 1) / 2 : ℕ) : ZMod 2) =
                  (((a * (a - 1) / 2 : ℕ)) : ZMod 2) +
                    (((b * (b - 1) / 2 : ℕ)) : ZMod 2) + (((a * b : ℕ)) : ZMod 2) := by
              intro a b
              have hev : ∀ c : ℕ, 2 * (c * (c - 1) / 2) = c * (c - 1) := by
                intro c
                cases c with
                | zero => simp
                | succ c =>
                  rw [Nat.succ_sub_one]
                  exact Nat.two_mul_div_two_of_even (by
                    rw [mul_comm]; exact Nat.even_mul_succ_self c)
              have hkey : (a + b) * ((a + b) - 1) / 2 =
                  a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
                apply Nat.mul_left_cancel (show 0 < 2 by norm_num)
                calc 2 * ((a + b) * ((a + b) - 1) / 2) = (a + b) * ((a + b) - 1) := hev _
                  _ = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
                      cases a with
                      | zero => simp
                      | succ a =>
                        cases b with
                        | zero =>
                          simp only [Nat.add_zero, Nat.succ_sub_one, Nat.zero_sub,
                            mul_zero, add_zero, zero_mul]
                        | succ b =>
                          simp only [Nat.add_succ, Nat.succ_sub_one]
                          simp only [Nat.succ_eq_add_one]
                          ring
                  _ = 2 * (a * (a - 1) / 2 + b * (b - 1) / 2 + a * b) := by
                      rw [Nat.mul_add, Nat.mul_add, hev a, hev b]
              rw [hkey]
              push_cast
              ring
            have hstcast : ∀ (tt : I) (nn : ℕ),
                (((if Odd (deg tt) ∧ Odd nn then 1 else 0 : ℕ)) : ZMod 2) =
                  (if odd tt = true then (1 : ZMod 2) else 0) * ((nn : ℕ) : ZMod 2) := by
              intro tt nn
              have h2z : (2 : ZMod 2) = 0 := by decide
              by_cases ht : odd tt = true
              · have hdeg : Odd (deg tt) := (hdegodd tt).mpr ht
                by_cases hn : Odd nn
                · obtain ⟨k, hk⟩ := hn
                  simp [ht, hdeg, hk, h2z]
                · have hnn : ((nn : ℕ) : ZMod 2) = 0 := by
                    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
                    have hkk : ((k + k : ℕ) : ZMod 2) = ((2 * k : ℕ) : ZMod 2) := by
                      congr 1; ring
                    rw [hk, hkk]; push_cast; simp [h2z]
                  simp [ht, hdeg, hn, hnn]
              · have hdeg : ¬ Odd (deg tt) := fun h => ht ((hdegodd tt).mp h)
                simp [ht, hdeg]
            have hx2 : ∀ x : ZMod 2, x * 2 = 0 := fun x => by
              rw [show (2 : ZMod 2) = 0 by decide, mul_zero]
            have hpow : ∀ o : I, (-1 : A) ^
                  (m.toMultiset.countP (fun j => odd j = true) *
                    (m.toMultiset.countP (fun j => odd j = true) - 1) / 2) *
                (-1 : A) ^ ((if odd i = true then
                      pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                    (if odd t = true then
                      pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                    (pw.1.toMultiset.countP (fun j => odd j = true) *
                      pw.2.toMultiset.countP (fun j => odd j = true)) +
                    (if odd i = true ∧ odd t = true then 1 else 0) +
                    (if odd t = true then
                      pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                    (if odd o = true then 1 + (if odd i = true then 1 else 0) +
                      (if odd t = true then 1 else 0) +
                      pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                    (if odd o = true then
                      pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                    ((if odd o = true ∧ odd i = true then 1 else 0) +
                      (if odd o = true then
                        pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                      (if odd o = true ∧ odd t = true then 1 else 0) +
                      (if odd t = true then
                        pw.1.toMultiset.countP (fun j => odd j = true) else 0))) =
                (-1 : A) ^ (pw.1.toMultiset.countP (fun j => odd j = true) *
                    (pw.1.toMultiset.countP (fun j => odd j = true) - 1) / 2) *
                  (-1 : A) ^ (pw.2.toMultiset.countP (fun j => odd j = true) *
                    (pw.2.toMultiset.countP (fun j => odd j = true) - 1) / 2) *
                  (-1 : A) ^ (if Odd (deg t) ∧
                    Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0) *
                  (((-1 : A) ^ (if odd t = true then
                      pw.1.toMultiset.countP (fun j => odd j = true) +
                        pw.2.toMultiset.countP (fun j => odd j = true) +
                        (if odd i = true then 1 else 0) else 0)) *
                    ((-1 : A) ^ (if odd i = true then
                      pw.1.toMultiset.countP (fun j => odd j = true) +
                        pw.2.toMultiset.countP (fun j => odd j = true) else 0))) *
                  (((-1 : A) ^ (if odd i = true then
                      pw.1.toMultiset.toList.countP odd else 0)) *
                    ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                    ((-1 : A) ^ (if odd o = true then
                      pw.2.toMultiset.toList.countP odd else 0))) := by
              intro o
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
                ← pow_add, ← pow_add]
              apply bulkQDETRRNegOnePowEqOfModTwo
              apply (ZMod.natCast_eq_natCast_iff _ _ 2).mp
              rw [hcm]
              simp only [Nat.cast_add]
              rw [hrcast, hstcast t (pw.1.toMultiset.toList.countP odd), hc1, hc2]
              simp only [Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              by_cases hi : odd i = true <;> by_cases ht : odd t = true <;>
                by_cases ho : odd o = true <;>
                simp only [hi, ht, ho, eq_self_iff_true, and_true, true_and, and_false,
                  false_and, if_true, if_false] <;>
                push_cast <;>
                ring_nf <;>
                simp only [hx2, show ∀ x : ZMod 2, x * 3 = x from fun x => by
                    rw [show (3 : ZMod 2) = 1 by decide, mul_one],
                  show ∀ x : ZMod 2, x * 4 = 0 from fun x => by
                    rw [show (4 : ZMod 2) = 0 by decide, mul_zero],
                  show ∀ x : ZMod 2, x * 6 = 0 from fun x => by
                    rw [show (6 : ZMod 2) = 0 by decide, mul_zero],
                  show (3 : ZMod 2) = 1 by decide, show (2 : ZMod 2) = 0 by decide,
                  show (6 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide,
                  mul_one, mul_zero, zero_mul, add_zero] <;>
                simp
            by_cases hcase : dg.2 = 0 ∧ pw.2 = 0
            · obtain ⟨h1, h2⟩ := hcase
              simp [h1, h2, htwo]
            · rw [if_neg hcase]
              rw [Finset.mul_sum]
              conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro o _
              rw [hDBC1 o, hDBC2 o]
              have h1 : ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                              (m.toMultiset.countP (fun j => odd j = true) - 1) / 2) * (-1 : A) ^ ((if odd i = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd t = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            (pw.1.toMultiset.countP (fun j => odd j = true) *
                              pw.2.toMultiset.countP (fun j => odd j = true)) +
                            (if odd i = true ∧ odd t = true then 1 else 0) +
                            (if odd t = true then
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd o = true then 1 + (if odd i = true then 1 else 0) +
                              (if odd t = true then 1 else 0) +
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd o = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            ((if odd o = true ∧ odd i = true then 1 else 0) +
                              (if odd o = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                              (if odd o = true ∧ odd t = true then 1 else 0) +
                              (if odd t = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) else 0)))) = ((-1 : A) ^ (pw.1.toMultiset.countP (fun j => odd j = true) *
                              (pw.1.toMultiset.countP (fun j => odd j = true) - 1) / 2) *
                            (-1 : A) ^ (pw.2.toMultiset.countP (fun j => odd j = true) *
                              (pw.2.toMultiset.countP (fun j => odd j = true) - 1) / 2) *
                            (-1 : A) ^ (if Odd (deg t) ∧
                              Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0) *
                            (((-1 : A) ^ (if odd t = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) +
                                  pw.2.toMultiset.countP (fun j => odd j = true) +
                                  (if odd i = true then 1 else 0) else 0)) *
                              ((-1 : A) ^ (if odd i = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) +
                                  pw.2.toMultiset.countP (fun j => odd j = true) else 0))) *
                            (((-1 : A) ^ (if odd i = true then
                                pw.1.toMultiset.toList.countP odd else 0)) *
                              ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                              ((-1 : A) ^ (if odd o = true then
                                pw.2.toMultiset.toList.countP odd else 0)))) := hpow o
              linear_combination
                (((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                          (((pw.1.toMultiset.sort (· ≤ ·)) ++
                            (pw.2.toMultiset.sort (· ≤ ·))).get) : A) * ((cor dg.2 k (Btab o ::
                              (pw.2.toMultiset.sort (· ≤ ·)).map ⇑Btab) z) * (cor dg.1 0 (Btab i :: Btab t ::
                              (pw.1.toMultiset.sort (· ≤ ·)).map ⇑Btab) (dualIns o))) *
                  ((∏ j ∈ m.support, (m j).choose (pw.2 j) : ℕ) : A) * algebraMap ℚ A ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹)) * h1 +
                (((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                          (((pw.1.toMultiset.sort (· ≤ ·)) ++
                            (pw.2.toMultiset.sort (· ≤ ·))).get) : A) * ((cor dg.2 k (Btab o ::
                              (pw.2.toMultiset.sort (· ≤ ·)).map ⇑Btab) z) * (cor dg.1 0 (Btab i :: Btab t ::
                              (pw.1.toMultiset.sort (· ≤ ·)).map ⇑Btab) (dualIns o))) * ((-1 : A) ^ (pw.1.toMultiset.countP (fun j => odd j = true) *
                              (pw.1.toMultiset.countP (fun j => odd j = true) - 1) / 2) *
                            (-1 : A) ^ (pw.2.toMultiset.countP (fun j => odd j = true) *
                              (pw.2.toMultiset.countP (fun j => odd j = true) - 1) / 2) *
                            (-1 : A) ^ (if Odd (deg t) ∧
                              Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0) *
                            (((-1 : A) ^ (if odd t = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) +
                                  pw.2.toMultiset.countP (fun j => odd j = true) +
                                  (if odd i = true then 1 else 0) else 0)) *
                              ((-1 : A) ^ (if odd i = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) +
                                  pw.2.toMultiset.countP (fun j => odd j = true) else 0))) *
                            (((-1 : A) ^ (if odd i = true then
                                pw.1.toMultiset.toList.countP odd else 0)) *
                              ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                              ((-1 : A) ^ (if odd o = true then
                                pw.2.toMultiset.toList.countP odd else 0)))))) * hfactcast

          refine calc
            ∑ dg ∈ Finset.antidiagonal d,
                ∑ S : Finset (Fin w₀.length), ∑ e : I, ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                    (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                ((((-1 : A) ^ ((∑ p ∈ S, deg ((m.toMultiset.sort (· ≤ ·)).get p) *
                      (deg i + deg t + ∑ q ∈ Sᶜ.filter (· < p),
                        deg ((m.toMultiset.sort (· ≤ ·)).get q))) +
                    (if odd i = true ∧ odd t = true then 1 else 0) +
                    (if odd t = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                    (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                      (if odd t = true then 1 else 0) +
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
                  ((-1 : A) ^ (if odd e = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (S.orderEmbOfFin rfl))).countP odd else 0)) *
                  ((-1 : A) ^ ((if odd e = true ∧ odd i = true then 1 else 0) +
                      (if odd e = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                      (if odd e = true ∧ odd t = true then 1 else 0) +
                      (if odd t = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0)))) *
                (cor dg.1 k (Btab e ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (S.orderEmbOfFin rfl))).map (⇑Btab)) z *
                  cor dg.2 0 (Btab i :: Btab t ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (Sᶜ.orderEmbOfFin rfl))).map (⇑Btab)) (dualIns e))) =
              ∑ dg ∈ Finset.antidiagonal d,
                ∑ S : Finset (Fin w₀.length), ∑ e : I, ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                    (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                ((((-1 : A) ^ ((∑ p ∈ S, deg ((m.toMultiset.sort (· ≤ ·)).get p) *
                      (deg i + deg t + ∑ q ∈ Sᶜ.filter (· < p),
                        deg ((m.toMultiset.sort (· ≤ ·)).get q))) +
                    (if odd i = true ∧ odd t = true then 1 else 0) +
                    (if odd t = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                    (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                      (if odd t = true then 1 else 0) +
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
                  ((-1 : A) ^ (if odd e = true then
                      (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                        (S.orderEmbOfFin rfl))).countP odd else 0)) *
                  ((-1 : A) ^ ((if odd e = true ∧ odd i = true then 1 else 0) +
                      (if odd e = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
                      (if odd e = true ∧ odd t = true then 1 else 0) +
                      (if odd t = true then
                        (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                          (Sᶜ.orderEmbOfFin rfl))).countP odd else 0)))) *
                (cor dg.2 k (Btab e ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (S.orderEmbOfFin rfl))).map (⇑Btab)) z *
                  cor dg.1 0 (Btab i :: Btab t ::
                    (List.ofFn ((m.toMultiset.sort (· ≤ ·)).get ∘
                      (Sᶜ.orderEmbOfFin rfl))).map (⇑Btab)) (dualIns e))) := by
              exact Finset.sum_bij (fun dg _ => (dg.2, dg.1))
                (fun dg hdg => by
                  rw [Finset.mem_antidiagonal] at hdg ⊢
                  exact add_comm dg.1 dg.2 ▸ hdg)
                (fun dg1 _ dg2 _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
                (fun dg hdg => ⟨(dg.2, dg.1), by
                  rw [Finset.mem_antidiagonal] at hdg ⊢
                  exact add_comm dg.2 dg.1 ▸ hdg, by simp⟩)
                (fun dg _ => rfl)
            _ = ∑ dg ∈ Finset.antidiagonal d,
                  ∑ S : Finset (Fin w₀.length), ∑ e : I, ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                  ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                      (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                  ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                      ((((m - pw2of S).toMultiset.sort (· ≤ ·)) ++
                        ((pw2of S).toMultiset.sort (· ≤ ·))).get) : A) *
                    (((-1 : A) ^ ((if odd i = true then
                          (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        (if odd t = true then
                          (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        ((m - pw2of S).toMultiset.countP (fun j => odd j = true) *
                          (pw2of S).toMultiset.countP (fun j => odd j = true)) +
                        (if odd i = true ∧ odd t = true then 1 else 0) +
                        (if odd t = true then
                          (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                          (if odd t = true then 1 else 0) +
                          (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        (if odd e = true then
                          (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                        ((if odd e = true ∧ odd i = true then 1 else 0) +
                          (if odd e = true then
                            (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                          (if odd e = true ∧ odd t = true then 1 else 0) +
                          (if odd t = true then
                            (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0)))) *
                    (cor dg.2 k (Btab e ::
                        ((pw2of S).toMultiset.sort (· ≤ ·)).map (⇑Btab)) z *
                      cor dg.1 0 (Btab i :: Btab t ::
                        ((m - pw2of S).toMultiset.sort (· ≤ ·)).map (⇑Btab)) (dualIns e)))) := by
                  apply Finset.sum_congr rfl
                  intro dg _
                  apply Finset.sum_congr rfl
                  intro S _
                  apply Finset.sum_congr rfl
                  intro e _
                  exact hsignid dg S e
              _ = (((-1 : A) ^ (if odd t = true then (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) * ((-1 : A) ^ (if odd i = true then m.toMultiset.countP (fun j => odd j = true) else 0))) *
                    (∑ dg ∈ Finset.antidiagonal d,
                    ∑ pw ∈ Finset.antidiagonal m,
                    (if dg.2 = 0 ∧ pw.2 = 0 then 0 else
                      ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                          (((pw.1.toMultiset.sort (· ≤ ·)) ++
                            (pw.2.toMultiset.sort (· ≤ ·))).get) : A) * ∑ o : I,
                        (((-1 : A) ^ (if odd i = true then
                              pw.1.toMultiset.toList.countP odd else 0)) *
                          ((-1 : A) ^ (if odd o = true then 1 else 0)) *
                          ((-1 : A) ^ (if odd o = true then
                              pw.2.toMultiset.toList.countP odd else 0))) *
                          ((descendantBulkCoefficient odd pw.1 (fun word => cor dg.1 0
                              (Btab i :: (((-1 : A) ^ (if Odd (deg t) ∧
                                  Odd (pw.1.toMultiset.toList.countP odd) then 1 else 0)) • Btab t) ::
                                word.map (⇑Btab))) (dualIns o)) *
                            (descendantBulkCoefficient odd pw.2
                              (fun word => cor dg.2 k (Btab o :: word.map (⇑Btab))) z))))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro dg _
              rw [Finset.mul_sum]
              have hmaps : ∀ S ∈ Finset.univ.powerset,
                  (m - pw2of S, pw2of S) ∈ Finset.antidiagonal m := by
                intro S _
                rw [Finset.mem_antidiagonal]
                exact tsub_add_cancel_of_le (hle S)
              rw [← Finset.powerset_univ]
              rw [← Finset.sum_fiberwise_of_maps_to hmaps]
              apply Finset.sum_congr rfl
              intro pw hpw
              have hpw1 : pw.1 = m - pw.2 :=
                eq_tsub_of_add_eq (Finset.mem_antidiagonal.mp hpw)
              have hf : (Finset.univ.powerset).filter
                    (fun S => (m - pw2of S, pw2of S) = pw) =
                  (Finset.univ.powerset).filter (fun S => pw2of S = pw.2) := by
                apply Finset.filter_congr
                intro S _
                constructor
                · intro h
                  exact congrArg Prod.snd h
                · intro h
                  apply Prod.ext
                  · rw [h, ← hpw1]
                  · exact h
              have hcardcast : (((Finset.univ.powerset).filter
                    (fun S => (m - pw2of S, pw2of S) = pw)).card : A) =
                  ((∏ j ∈ m.support, (m j).choose (pw.2 j) : ℕ) : A) := by
                rw [hf]
                have hpw2le : ∀ j, pw.2 j ≤ m j := by
                  intro j
                  have h2 := Finset.mem_antidiagonal.mp hpw
                  have h3 : (pw.1 + pw.2) j = m j := by rw [h2]
                  rw [Finsupp.add_apply] at h3
                  omega
                exact congrArg (fun n : ℕ => (n : A)) (hcount pw.2 hpw2le)
              have hterm : ∀ e : I,
                  (∑ S ∈ (Finset.univ.powerset).filter
                      (fun S => (m - pw2of S, pw2of S) = pw),
                    ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                      ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                          (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                      ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                          ((((m - pw2of S).toMultiset.sort (· ≤ ·)) ++
                            ((pw2of S).toMultiset.sort (· ≤ ·))).get) : A) *
                        (((-1 : A) ^ ((if odd i = true then
                              (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd t = true then
                              (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                            ((m - pw2of S).toMultiset.countP (fun j => odd j = true) *
                              (pw2of S).toMultiset.countP (fun j => odd j = true)) +
                            (if odd i = true ∧ odd t = true then 1 else 0) +
                            (if odd t = true then
                              (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                              (if odd t = true then 1 else 0) +
                              (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true then
                              (pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                            ((if odd e = true ∧ odd i = true then 1 else 0) +
                              (if odd e = true then
                                (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0) +
                              (if odd e = true ∧ odd t = true then 1 else 0) +
                              (if odd t = true then
                                (m - pw2of S).toMultiset.countP (fun j => odd j = true) else 0)))) *
                        (cor dg.2 k (Btab e ::
                            ((pw2of S).toMultiset.sort (· ≤ ·)).map (⇑Btab)) z *
                          cor dg.1 0 (Btab i :: Btab t ::
                            ((m - pw2of S).toMultiset.sort (· ≤ ·)).map (⇑Btab)) (dualIns e)))) =
                  (((Finset.univ.powerset).filter
                      (fun S => (m - pw2of S, pw2of S) = pw)).card : A) *
                    (((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                      ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                          (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                      ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                          (((pw.1.toMultiset.sort (· ≤ ·)) ++
                            (pw.2.toMultiset.sort (· ≤ ·))).get) : A) *
                        (((-1 : A) ^ ((if odd i = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd t = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            (pw.1.toMultiset.countP (fun j => odd j = true) *
                              pw.2.toMultiset.countP (fun j => odd j = true)) +
                            (if odd i = true ∧ odd t = true then 1 else 0) +
                            (if odd t = true then
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                              (if odd t = true then 1 else 0) +
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            ((if odd e = true ∧ odd i = true then 1 else 0) +
                              (if odd e = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                              (if odd e = true ∧ odd t = true then 1 else 0) +
                              (if odd t = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) else 0)))) *
                        (cor dg.2 k (Btab e ::
                            (pw.2.toMultiset.sort (· ≤ ·)).map (⇑Btab)) z *
                          cor dg.1 0 (Btab i :: Btab t ::
                            (pw.1.toMultiset.sort (· ≤ ·)).map (⇑Btab)) (dualIns e)))))) := by
                intro e
                refine Eq.trans (b := ∑ S ∈ (Finset.univ.powerset).filter
                    (fun S => (m - pw2of S, pw2of S) = pw), ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                      ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                          (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                      ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                          (((pw.1.toMultiset.sort (· ≤ ·)) ++
                            (pw.2.toMultiset.sort (· ≤ ·))).get) : A) *
                        (((-1 : A) ^ ((if odd i = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd t = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            (pw.1.toMultiset.countP (fun j => odd j = true) *
                              pw.2.toMultiset.countP (fun j => odd j = true)) +
                            (if odd i = true ∧ odd t = true then 1 else 0) +
                            (if odd t = true then
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                              (if odd t = true then 1 else 0) +
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            ((if odd e = true ∧ odd i = true then 1 else 0) +
                              (if odd e = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                              (if odd e = true ∧ odd t = true then 1 else 0) +
                              (if odd t = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) else 0)))) *
                        (cor dg.2 k (Btab e ::
                            (pw.2.toMultiset.sort (· ≤ ·)).map (⇑Btab)) z *
                          cor dg.1 0 (Btab i :: Btab t ::
                            (pw.1.toMultiset.sort (· ≤ ·)).map (⇑Btab)) (dualIns e))))) ?_ ?_
                apply Finset.sum_congr rfl
                intro S hS
                have hS2 : pw2of S = pw.2 := congrArg Prod.snd (Finset.mem_filter.mp hS).2
                rw [hS2, ← hpw1]
                rw [Finset.sum_const, nsmul_eq_mul] <;> ring
              rw [Finset.sum_comm, Finset.sum_congr rfl (fun e _ => hterm e),
                ← Finset.mul_sum, hcardcast]
              have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
                (f := fun e => ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                      ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                          (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                      ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                          (((pw.1.toMultiset.sort (· ≤ ·)) ++
                            (pw.2.toMultiset.sort (· ≤ ·))).get) : A) *
                        (((-1 : A) ^ ((if odd i = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd t = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            (pw.1.toMultiset.countP (fun j => odd j = true) *
                              pw.2.toMultiset.countP (fun j => odd j = true)) +
                            (if odd i = true ∧ odd t = true then 1 else 0) +
                            (if odd t = true then
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                              (if odd t = true then 1 else 0) +
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true then
                              pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                            ((if odd e = true ∧ odd i = true then 1 else 0) +
                              (if odd e = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                              (if odd e = true ∧ odd t = true then 1 else 0) +
                              (if odd t = true then
                                pw.1.toMultiset.countP (fun j => odd j = true) else 0)))) *
                        (cor dg.2 k (Btab e ::
                            (pw.2.toMultiset.sort (· ≤ ·)).map (⇑Btab)) z *
                          cor dg.1 0 (Btab i :: Btab t ::
                            (pw.1.toMultiset.sort (· ≤ ·)).map (⇑Btab)) (dualIns e))))) (g := fun e => ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
                    ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
                        (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
                    ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                        (((pw.1.toMultiset.sort (· ≤ ·)) ++
                          (pw.2.toMultiset.sort (· ≤ ·))).get) : A) *
                      (((-1 : A) ^ ((if odd i = true then
                            pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                          (if odd t = true then
                            pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                          (pw.1.toMultiset.countP (fun j => odd j = true) *
                            pw.2.toMultiset.countP (fun j => odd j = true)) +
                          (if odd i = true ∧ odd t = true then 1 else 0) +
                          (if odd t = true then
                            pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                          (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                            (if odd t = true then 1 else 0) +
                            pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                          (if odd e = true then
                            pw.2.toMultiset.countP (fun j => odd j = true) else 0) +
                          ((if odd e = true ∧ odd i = true then 1 else 0) +
                            (if odd e = true then
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0) +
                            (if odd e = true ∧ odd t = true then 1 else 0) +
                            (if odd t = true then
                              pw.1.toMultiset.countP (fun j => odd j = true) else 0)))) *
                      (cor dg.2 k (Btab e ::
                          (pw.2.toMultiset.sort (· ≤ ·)).map (⇑Btab)) z *
                        cor dg.1 0 (Btab i :: Btab t ::
                          (pw.1.toMultiset.sort (· ≤ ·)).map (⇑Btab)) (dualIns e)))))
                rfl (fun e _ => by ring)
              rw [hsum, hfold dg pw hpw]
              congr 1
              have hsi : pw.1.toMultiset.countP (fun j => odd j = true) +
                  pw.2.toMultiset.countP (fun j => odd j = true) =
                m.toMultiset.countP (fun j => odd j = true) := by
                rw [← Multiset.countP_add, ← Finsupp.toMultiset_add,
                  Finset.mem_antidiagonal.mp hpw]
              have hst : pw.1.toMultiset.countP (fun j => odd j = true) +
                  pw.2.toMultiset.countP (fun j => odd j = true) +
                  (if odd i = true then 1 else 0) =
                (m + Finsupp.single i 1).toMultiset.toList.countP odd := by
                have hcoe : (m + Finsupp.single i 1).toMultiset.toList.countP odd =
                    ((m + Finsupp.single i 1).toMultiset).countP
                      (fun j => odd j = true) := by
                  conv_rhs => rw [← Multiset.coe_toList ((m + Finsupp.single i (1 : ℕ)).toMultiset)]
                  exact (Multiset.coe_countP (p := fun j => odd j = true)
                    (l := (m + Finsupp.single i (1 : ℕ)).toMultiset.toList)).symm
                rw [hcoe, Finsupp.toMultiset_add, Multiset.countP_add, hsi]
                simp only [Finsupp.toMultiset_single, one_smul]
                congr 1
              rw [hst, hsi]

  rw [hLHS]
  rw [Finset.sum_congr rfl (fun dg _ => Finset.sum_congr rfl
    (fun pw _ => hRHS dg pw))]
  ext z
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, zsmul_eq_mul]
  rw [hfinal z]
  have hsq : ∀ a b : ℕ, (((-1 : A) ^ a * (-1 : A) ^ b) * ((-1 : A) ^ a * (-1 : A) ^ b)) = 1 := by
    intro a b
    rw [← pow_add, ← pow_add, ← two_mul (a + b), pow_mul]
    simp
  rw [← mul_assoc, ← mul_assoc, hsq, one_mul]
  apply Finset.sum_congr rfl
  intro dg _
  apply Finset.sum_congr rfl
  intro pw _
  by_cases hz : dg.2 = 0 ∧ pw.2 = 0
  · simp [hz]
  · simp only [hz, if_false, zsmul_eq_mul, smul_eq_mul, LinearMap.smul_apply,
      LinearMap.sum_apply]
end HodgeAtoms
