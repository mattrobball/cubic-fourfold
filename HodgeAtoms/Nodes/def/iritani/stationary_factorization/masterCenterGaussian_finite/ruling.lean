module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ruling_graph_point

public noncomputable section

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped Classical

namespace HodgeAtoms

/-- Extract the normalized primary and regular factors of a specified graph
point. The Hessian expansion is at that same point in every mode. -/
theorem OrdinaryRulingAtCoefficients.exists_factors_of_graph
    {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    [SupercommutativeRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    {L : ℕ} (unitIndex : Fin L) (degree : Fin L → ℕ) (dim : ℕ)
    (dualBasis : (Fin L → K) ≃ₗ[K] (Fin L → K))
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → A)
    (h : OrdinaryRulingAtCoefficients unitIndex degree dim dualBasis F)
    (pt : ℤ → Fin L → A)
    (hpt : pt ∈ formalGermGraph degree unitIndex (fun a b => dualBasis (Pi.single a 1) b) F) :
    ∃ (τ : Fin L → A) (v : ℕ → Fin L → A),
      (∀ a, τ a ∈ SupercommutativeRing.grading (A := A)
        (2 - (degree a : ℤ), -(degree a : ZMod 2))) ∧
      (∀ a, IsTopologicallyNilpotent (τ a)) ∧
      (∀ (n : ℕ) a, v n a ∈ SupercommutativeRing.grading (A := A)
        (-(degree a : ℤ) - 2 * (n : ℤ), -(degree a : ZMod 2))) ∧
      (∀ n a, IsTopologicallyNilpotent (v n a - (if n = 0 ∧ a = unitIndex then 1 else 0))) ∧
      (∀ U ∈ nhds (0 : A), {j : ℕ × Fin L | v j.1 j.2 ∉ U}.Finite) ∧
    let θ : ℕ ×ₗ Fin L → ℤ := fun j => (degree (ofLex j).2 : ℤ)
    let hess (t c : Fin L) (k : ℕ) (P : Fin L →₀ ℕ) : A :=
      coordinateLeftDerivative θ (toLex (0, t)) (coordinateLeftDerivative θ (toLex (k, c)) F)
        (P.mapDomain fun i => toLex (0, i))
    (∀ t c k, Summable fun P => hess t c k P * superMonomial τ P) ∧
      ∀ n a, HasSum
        (fun l : ℕ × Fin L => v l.1 l.2 *
          (if n ≤ (l.1 : ℤ) then
            ∑ c, algebraMap K A (dualBasis (Pi.single c 1) a) *
              (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
              ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P
          else 0))
        (pt n a - (if 1 ≤ n then v (n - 1).toNat a else 0)) := by
  classical
  obtain ⟨x,hx,hxpt⟩ := (mem_formalGermGraph_iff ..).mp hpt
  obtain ⟨hxg,hxn,hxf⟩ := (mem_germDisplacements_iff ..).mp hx
  have hr := h
  rw [ordinaryRulingAtCoefficients_iff] at h
  dsimp only at h ⊢
  obtain ⟨hK, hunit0, hdualNe, hdualSym, hFg, hFver, hFtn, hdispl, hprim, hpair, huniq⟩ := h
  -- Every coefficient of `F` is even (its parity exponent is `0`).
  have hFe : ∀ m : (ℕ ×ₗ Fin L) →₀ ℕ, ∃ w : ℤ,
      F m ∈ SupercommutativeRing.grading (A := A) (w, (0 : ZMod 2)) := by
    intro m
    exact ⟨6 - 2 * (dim : ℤ) - m.sum (fun j e => (e : ℤ) * (2 - (degree j.2 : ℤ) - 2 * (j.1 : ℤ))),
      hFg m⟩
  let D' (j : ℕ ×ₗ Fin L) (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) : ((ℕ ×ₗ Fin L) →₀ ℕ) → A := fun m =>
    let next := m + Finsupp.single j 1
    if (∀ j' : ℕ ×ₗ Fin L, (degree (ofLex j').2 : ZMod 2) = 1 → next j' ≤ 1) then
      let exponent := (degree j.2 : ZMod 2).val *
        m.sum (fun l e => if l < j then (degree l.2 : ZMod 2).val * e else 0)
      (-1 : A) ^ exponent * (m j + 1 : ℕ) * f next
    else 0
  let term' (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (t : ℤ → Fin L → A) (m : (ℕ ×ₗ Fin L) →₀ ℕ) : A :=
    f m * ((m.support.sort (· ≤ ·)).map fun j => t j.1 j.2 ^ m j).prod
  let eval' (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (t : ℤ → Fin L → A) : A := ∑' m, term' f t m
  let unit' : ℤ → Fin L → A := fun n a => if n = 0 ∧ a = unitIndex then 1 else 0
  let z' (v : ℤ → Fin L → A) : ℤ → Fin L → A := fun n a => v (n - 1) a
  let residue' (f : ℕ ×ₗ Fin L → A) : ℤ → Fin L → A := fun n b =>
    if n < 0 then
      let k := (-n - 1).toNat
      ∑ a, algebraMap K A (dualBasis (Pi.single a 1) b) *
        (-1 : A) ^ (k + (degree a : ZMod 2).val) * f (toLex (k, a))
    else 0
  let gradient' (t : ℤ → Fin L → A) : ℤ → Fin L → A := residue' fun j => eval' (D' j F) t
  let graph' (t : ℤ → Fin L → A) : ℤ → Fin L → A := z' unit' + t + gradient' t
  let pos' (v : ℤ → Fin L → A) : ℤ → Fin L → A := fun n a => if n < 0 then 0 else v n a
  let second' (t : ℤ → Fin L → A) (l : ℕ ×ₗ Fin L) : ℤ → Fin L → A :=
    residue' fun j => eval' (D' l (D' j F)) t
  let M' (τ : ℤ → Fin L → A) (v : ℤ → Fin L → A) : ℤ → Fin L → A :=
    v + fun n a => ∑' l : ℕ ×ₗ Fin L, v ((l.1 : ℕ)) l.2 * second' τ (toLex (0, l.2)) (n - (l.1 : ℤ)) a
  let t : ℤ → Fin L → A := fun n a => if 0 ≤ n then x n.toNat a else 0
  have ht (k : ℕ) (a : Fin L) : t k a = x k a := by simp [t]
  have htneg (n : ℤ) (hn : n < 0) (a : Fin L) : t n a = 0 := ite_eq_right (not_le.mpr hn)
  have htg (n : ℤ) (a : Fin L) : t n a ∈ SupercommutativeRing.grading (A := A)
      (2 - (degree a : ℤ) - 2 * n, (0 : ZMod 2) - (degree a : ZMod 2)) := by
    by_cases hn : 0 ≤ n
    · simpa only [t, ite_eq_left hn, zero_sub, Int.toNat_of_nonneg hn, Int.cast_natCast] using hxg n.toNat a
    · rw [htneg n (lt_of_not_ge hn)]
      exact AddSubgroup.zero_mem _
  have htf (U : Set A) (hU : U ∈ nhds (0 : A)) :
      {j : ℤ × Fin L | t j.1 j.2 ∉ U}.Finite := by
    refine ((hxf U hU).image fun j => ((j.1 : ℤ), j.2)).subset ?_
    rintro ⟨n,a⟩ (hn : t n a ∉ U)
    by_cases hpos : 0 ≤ n
    · exact ⟨(n.toNat,a), by simpa only [Set.mem_ofPred_eq, t, ite_eq_left hpos] using hn,
        Prod.ext (Int.toNat_of_nonneg hpos) rfl⟩
    · exact (hn (by rw [htneg n (lt_of_not_ge hpos)]; exact mem_of_mem_nhds hU)).elim
  have htw : ∃ W : Finset (ℤ × ZMod 2), ∀ (n : ℤ) (a : Fin L),
      t n a ∈ ⨆ w ∈ W, SupercommutativeRing.grading (A := A)
        (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2)) := by
    refine ⟨{(2,0)}, fun n a => ?_⟩
    simpa using htg n a
  have htpos : (fun n a => if n < 0 then (0 : A) else t n a) = t := by
    funext n a
    split
    · exact (htneg _ ‹_› _).symm
    · rfl
  have htn (n : ℤ) (a : Fin L) : IsTopologicallyNilpotent (t n a) := by
    unfold t
    split
    · exact hxn _ _
    · exact IsTopologicallyNilpotent.zero
  have hgraph : pt = graph' t := by
    rw [← hxpt]
    funext n b
    change _ = unit' (n-1) b + t n b + gradient' t n b
    by_cases hn : 0 ≤ n
    · rw [germGraphPoint_of_nonneg degree unitIndex _ F _ hn]
      have hg : gradient' t n b = 0 := ite_eq_right (not_lt.mpr hn)
      rw [hg, add_zero, add_comm (unit' _ _)]
      simp only [unit', sub_eq_zero, t, ite_eq_left hn]
    · have hn' := lt_of_not_ge hn
      rw [germGraphPoint_of_neg degree unitIndex _ F _ hn', htneg n hn',
        show unit' (n-1) b = 0 from ite_eq_right (by omega), zero_add, zero_add]
      unfold gradient' residue'
      rw [ite_eq_left hn']
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ruling_zmod2_val, ← ruling_neg_one_pow_add_mod_two]
      exact congrArg (_ * ·) (ruling_eval_leftDerivative_eq_germEvaluation
        (K := K) degree F hFe t x ht (toLex ((-n-1).toNat,a))).symm
  obtain ⟨⟨T,V⟩,hTV,-⟩ := huniq t ⟨⟨⟨htf,htw⟩,htpos⟩,htg,htn⟩
  let τ := T.val 0
  let v : ℕ → Fin L → A := fun k => V.val k
  have hτ (a) : τ a ∈ SupercommutativeRing.grading (A := A)
      (2 - (degree a : ℤ), -(degree a : ZMod 2)) := by
    simpa only [mul_zero, sub_zero, zero_sub] using T.property.1.2.1 0 a
  have hτn (a) : IsTopologicallyNilpotent (τ a) := T.property.1.2.2 0 a
  have hv (k : ℕ) (a) : v k a ∈ SupercommutativeRing.grading (A := A)
      (-(degree a : ℤ) - 2 * (k : ℤ), -(degree a : ZMod 2)) := by
    simpa only [zero_sub] using V.property.2.1 k a
  have hvn (k : ℕ) (a) : IsTopologicallyNilpotent (v k a -
      (if k = 0 ∧ a = unitIndex then 1 else 0)) := by
    change IsTopologicallyNilpotent (V.val k a - _)
    simpa only [Pi.sub_apply, Int.natCast_eq_zero] using V.property.2.2 k a
  have hvf (U : Set A) (hU : U ∈ nhds (0 : A)) :
      {j : ℕ × Fin L | v j.1 j.2 ∉ U}.Finite :=
    Set.Finite.preimage (f := fun j : ℕ × Fin L => ((j.1 : ℤ), j.2))
      (fun j _ j' _ hh => Prod.ext (Int.natCast_inj.mp (Prod.ext_iff.mp hh).1)
          (Prod.ext_iff.mp hh).2) (V.property.1.1.1 U hU)
  refine ⟨τ, v, hτ, hτn, hv, hvn, hvf,
    (hr.exists_graphPoint unitIndex degree dim dualBasis F τ v hτ hτn hv hvn hvf).1, ?_⟩
  let t0 : ℤ → Fin L → A := fun n a => if n = 0 then τ a else 0
  have hT : T.val = t0 := by
    funext n a
    by_cases hn : n = 0
    · subst n
      exact (ite_eq_left rfl).symm
    · exact (T.property.2 n hn a).trans (ite_eq_right hn).symm
  have heq : pt = z' (M' t0 V.val) := by
    rw [hgraph, ← hT]
    exact hTV
  have hsum := (hprim T.val T.property).1 V.val V.property.1
  rw [hT] at hsum
  intro n a
  have hv0eq : V.val (n-1) a = (if 1 ≤ n then v (n-1).toNat a else 0) := by
    split
    · change V.val _ _ = V.val _ _
      rw [Int.toNat_of_nonneg (by omega)]
    · have hvpos := congrFun (congrFun V.property.1.2 (n-1)) a
      exact hvpos.symm.trans (ite_eq_left (by omega))
  have hfe : ∀ (q : ℕ) (c c' : Fin L),
      eval' (D' (toLex (0, c)) (D' (toLex (q, c')) F)) t0 =
        ∑' P : Fin L →₀ ℕ,
          coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
            (toLex (0, c))
            (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
              (toLex (q, c')) F)
            (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P := by
    intro q c c'
    refine (ruling_tsum_eq_of_primary_support τ _).trans (tsum_congr fun P => ?_)
    refine congrArg₂ (fun (x y : A) => x * y) ?_ rfl
    exact (ruling_leftDerivative_eq_coordinateLeftDerivative degree
        (D' (toLex (q, c')) F) (toLex (0, c))
        (P.mapDomain fun i => toLex ((0 : ℕ), i))).trans
      (congrArg (fun (H : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) =>
          coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
            (toLex (0, c)) H (P.mapDomain fun i => toLex ((0 : ℕ), i)))
        (funext fun mm => ruling_leftDerivative_eq_coordinateLeftDerivative degree F
          (toLex (q, c')) mm))
  have hpeel : ∀ (k : ℕ) (c : Fin L),
      V.val ((k : ℤ)) c * (if (n - 1) - (k : ℤ) < 0 then
          ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
            (-1 : A) ^ ((-((n - 1) - (k : ℤ)) - 1).toNat + (degree c' : ZMod 2).val) *
            eval' (D' (toLex (0, c)) (D' (toLex ((-((n - 1) - (k : ℤ)) - 1).toNat, c')) F)) t0
        else 0)
      = v k c * (if n ≤ (k : ℤ) then
          ∑ c', algebraMap K A (dualBasis (Pi.single c' 1) a) *
            (-1 : A) ^ (((k : ℤ) - n).toNat + degree c') *
            ∑' P, coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
              (toLex (0, c))
              (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
                (toLex ((((k : ℤ) - n).toNat, c'))) F)
              (P.mapDomain fun i => toLex ((0 : ℕ), i)) * superMonomial τ P
        else 0) := by
    intro k c
    have hv0c : V.val ((k : ℤ)) c = v k c := rfl
    by_cases hk : n ≤ (k : ℤ)
    · rw [ite_eq_left hk, hv0c]
      have hm : (n - 1) - (k : ℤ) < 0 := by omega
      rw [ite_eq_left hm]
      rw [show (-((n - 1) - (k : ℤ)) - 1).toNat = ((k : ℤ) - n).toNat from by omega]
      congr 1
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [ruling_zmod2_val, ← ruling_neg_one_pow_add_mod_two
        (((k : ℤ) - n).toNat) (degree c')]
      rw [hfe ((k : ℤ) - n).toNat c c']
    · rw [ite_eq_right hk, ite_eq_right (by omega : ¬ (n - 1) - (k : ℤ) < 0), hv0c, mul_zero]
  rw [heq, ← hv0eq]
  unfold z' M'
  rw [Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
  exact ((Equiv.hasSum_iff toLex).mpr (hsum.1 (n-1) a).hasSum).congr_fun
    fun l => (hpeel l.1 l.2).symm

end HodgeAtoms
