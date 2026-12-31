module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.word_monomial_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open scoped BigOperators TensorProduct

namespace HodgeAtoms

open QRR

/-- Expanding `eulerStageCorrelator` on `r` copies of the linear bulk input
`t₀ = ∑_{a ∈ S} (x_a λ^{a.2}) ⊗ e_{a.1}` and a final insertion `1 ⊗ e_i` produces the signed sum
over all words `w : Fin r → S` of `eulerStageMonomial 0 m(w)` times the matching correlator on
`w.map bulk` evaluated at `b i`. -/
@[blueprint "HodgeAtoms.eulerStageCorrelator_linear_input"]
theorem eulerStageCorrelator_linear_input
    {Γ : Type} [AddCommMonoid Γ]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
    {N : ℕ} (deg : Fin N → ℕ) (pos : Fin N ×ₗ ℕ → ℕ)
    {M : Type} [AddCommGroup M] [Module (Polynomial ℂ) M]
    (b : Module.Basis (Fin N) (Polynomial ℂ) M)
    (cor : Γ → ℕ → List M → Module.Dual (Polynomial ℂ) M)
    (corr : ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin m → ℕ) → Polynomial ℂ)
    (hmatch : ∀ (d : Γ) (k₀ : ℕ) (word : List (Fin N ×ₗ ℕ)) (i : Fin N),
      cor d k₀
        (word.map (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)) (b i) =
        (Polynomial.X ^ (word.map (fun a => (ofLex a).2)).sum) *
          corr (word.length + 1) d
            (Fin.snoc (fun j : Fin word.length => (ofLex (word.get j)).1) i)
            (Fin.snoc (fun _ : Fin word.length => 0) k₀))
    (n : ℕ) (S : Finset (Fin N ×ₗ ℕ)) (r : ℕ) (d : Γ) (k₀ : ℕ) (i : Fin N) :
    let degx : Fin N ×ₗ ℕ → ℤ := fun a => 2 - (deg (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
    let odd : Fin N ×ₗ ℕ → Bool := fun a => decide (deg (ofLex a).1 % 2 = 1)
    let bulk : Fin N ×ₗ ℕ → M := fun a =>
      ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
    let t0 : EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ) :=
      ∑ a ∈ S, (eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
        laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))) ⊗ₜ[ℂ]
          Finsupp.single (ofLex a).1 1
    eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
      Finsupp.basisSingleOne deg n d
      (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
        (fun _ : Fin r => t0) (1 ⊗ₜ[ℂ] Finsupp.single i 1))
      (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) k₀) =
    ∑ w : Fin r → S,
      let word : List (Fin N ×ₗ ℕ) := List.ofFn (fun j => (w j).1)
      let m : (Fin N ×ₗ ℕ) →₀ ℕ := Multiset.toFinsupp (word : Multiset (Fin N ×ₗ ℕ))
      ((-1 : ℂ) ^ (word.countP odd * (word.countP odd - 1) / 2 +
          monomialInversionCount odd word)) •
        (eulerStageMonomial ω degx pos n 0 m *
          laurentToEulerStage ω degx pos n (Polynomial.toLaurent
            (cor d k₀ (word.map bulk) (b i)))) := by
  classical
  dsimp only
  let J := Fin N ×ₗ ℕ
  let degx : J → ℤ := fun a => 2 - (deg (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
  let odd : J → Bool := fun a => decide (deg (ofLex a).1 % 2 = 1)
  let bulk : J → M := fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
  let t0 : EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ) :=
    ∑ a ∈ S, (eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
      laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))) ⊗ₜ[ℂ]
        Finsupp.single (ofLex a).1 1
  have hodd_iff : ∀ a : J, odd a = true ↔ Odd (degx a) := by
    intro a
    simp only [odd, degx, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨-((deg (ofLex a).1 / 2 : ℕ) : ℤ) - ((ofLex a).2 : ℤ), ?_⟩
      omega
    · rintro ⟨k, hk⟩
      omega
  have hodd_eq_degx : odd = fun a : J => decide (Odd (degx a)) := by
    funext a
    exact Bool.eq_iff_iff.mpr (by rw [hodd_iff, decide_eq_true_eq])
  have hqdeg_odd : ∀ a : J, Odd (deg (ofLex a).1 : ℤ) ↔ Odd (degx a) := by
    intro a
    rw [← hodd_iff a]
    simp only [odd, decide_eq_true_eq, Int.odd_natCast, Nat.odd_iff]
  -- basisCorrelatorExtension on Finsupp.basisSingleOne
  have hbce : ∀ (m : ℕ) (idx : Fin m → Fin N) (ks : Fin m → ℕ),
      basisCorrelatorExtension corr m d (fun j => Finsupp.basisSingleOne (idx j)) ks =
        Polynomial.toLaurent (corr m d idx ks) := by
    intro m idx ks
    rw [basisCorrelatorExtension_def, Finset.sum_eq_single idx]
    · have hprod1 : (∏ j : Fin m, (Finsupp.basisSingleOne (R := ℂ) (idx j)) (idx j)) = 1 := by
        refine Finset.prod_eq_one fun j _ => by simp
      rw [hprod1, one_smul]
    · intro idx' _ hne
      obtain ⟨j, hj⟩ : ∃ j : Fin m, idx' j ≠ idx j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have hprod0 : (∏ l : Fin m, (Finsupp.basisSingleOne (R := ℂ) (idx l)) (idx' l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj])
      rw [hprod0, zero_smul]
    · intro h; exact absurd (Finset.mem_univ idx) h
  -- Distributing List.ofFn product over Finset.sum
  have hlist_sum_prod : ∀ {m : ℕ} (f : Fin m → J → EulerStage ω degx pos n),
      (List.ofFn fun j : Fin m => ∑ a ∈ S, f j a).prod =
        ∑ w : Fin m → S, (List.ofFn fun j : Fin m => f j (w j).1).prod := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [List.ofFn_succ, List.prod_cons, ih (fun j => f j.succ), Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun (w : Fin (m + 1) → S) _ => ((w 0).1, fun j : Fin m => w j.succ))
        (fun w _ => Finset.mem_product.mpr ⟨(w 0).2, Finset.mem_univ _⟩) ?_ ?_ ?_
      · intro w₁ _ w₂ _ heq
        have h0 : w₁ 0 = w₂ 0 := Subtype.ext (congrArg Prod.fst heq)
        have hs : (fun j : Fin m => w₁ j.succ) = (fun j : Fin m => w₂ j.succ) :=
          congrArg Prod.snd heq
        funext j
        exact Fin.cases h0 (fun j' => congrFun hs j') j
      · intro p hp
        refine ⟨Fin.cons ⟨p.1, (Finset.mem_product.mp hp).1⟩ p.2, Finset.mem_univ _, ?_⟩
        ext <;> simp
      · intro w _
        rw [List.ofFn_succ, List.prod_cons]
  -- Coordinates of 1 ⊗ e_i and t0 in Finsupp.basisSingleOne.baseChange
  have hrepr_last : ∀ j : Fin N,
      (Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr
        (1 ⊗ₜ[ℂ] Finsupp.single i (1 : ℂ)) j = if j = i then 1 else 0 := by
    intro j
    rw [Module.Basis.baseChange_repr_tmul, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
      Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  have hrepr_t0 : ∀ j : Fin N,
      (Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr t0 j =
        ∑ a ∈ S,
          if (ofLex a).1 = j then
            eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))
          else 0 := by
    intro j
    dsimp only [t0]
    have hrepr_sum :
        (Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr
          (∑ a ∈ S,
            (eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))) ⊗ₜ[ℂ]
                Finsupp.single (ofLex a).1 1) =
        ∑ a ∈ S,
          (Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr
            ((eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ))) ⊗ₜ[ℂ]
                Finsupp.single (ofLex a).1 1) :=
      map_sum (Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr.toAddMonoidHom _ S
    rw [hrepr_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Module.Basis.baseChange_repr_tmul, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
      Finsupp.single_apply]
    by_cases haj : (ofLex a).1 = j
    · rw [ite_eq_left haj, ite_eq_left haj, one_smul]
    · rw [ite_eq_right haj, ite_eq_right haj, zero_smul]
  -- Pull laurentToEulerStage scalars to the right of a List.ofFn product
  have hpull_laur : ∀ {m : ℕ} (u : Fin m → EulerStage ω degx pos n) (l : Fin m → ℕ),
      (List.ofFn fun j : Fin m =>
        u j * laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l j : ℤ))).prod =
      (List.ofFn u).prod *
        laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((List.ofFn l).sum : ℤ)) := by
    intro m
    induction m with
    | zero => intro u l; simp
    | succ m ih =>
      intro u l
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        List.sum_cons, ih (fun j => u j.succ) (fun j => l j.succ)]
      have hcomm := commute_laurentToEulerStage ω degx pos n
        (LaurentPolynomial.T (l 0 : ℤ)) (List.ofFn fun j : Fin m => u j.succ).prod
      calc (u 0 * laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l 0 : ℤ))) *
            ((List.ofFn fun j : Fin m => u j.succ).prod *
              laurentToEulerStage ω degx pos n
                (LaurentPolynomial.T ((List.ofFn fun j : Fin m => l j.succ).sum : ℤ)))
          = u 0 * ((laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l 0 : ℤ)) *
              (List.ofFn fun j : Fin m => u j.succ).prod) *
              laurentToEulerStage ω degx pos n
                (LaurentPolynomial.T ((List.ofFn fun j : Fin m => l j.succ).sum : ℤ))) := by
            simp only [mul_assoc]
        _ = u 0 * (((List.ofFn fun j : Fin m => u j.succ).prod *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l 0 : ℤ))) *
              laurentToEulerStage ω degx pos n
                (LaurentPolynomial.T ((List.ofFn fun j : Fin m => l j.succ).sum : ℤ))) := by
            rw [hcomm.eq]
        _ = (u 0 * (List.ofFn fun j : Fin m => u j.succ).prod) *
              (laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l 0 : ℤ)) *
                laurentToEulerStage ω degx pos n
                  (LaurentPolynomial.T ((List.ofFn fun j : Fin m => l j.succ).sum : ℤ))) := by
            simp only [mul_assoc]
        _ = _ := by
            rw [← map_mul, ← LaurentPolynomial.T_add, Nat.cast_add]
  -- Start expanding eulerStageCorrelator
  rw [eulerStageCorrelator_def]
  -- Restrict sum over idx : Fin (r + 1) → Fin N to idx = Fin.snoc idx' i
  have hsum_snoc :
      (∑ idx : Fin (r + 1) → Fin N,
        (List.ofFn fun j : Fin (r + 1) =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin (r + 1), if l < j then (deg (idx l) : ℤ) else 0) n
            ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr
              (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                (fun _ => t0) (1 ⊗ₜ[ℂ] Finsupp.single i 1) j) (idx j))).prod *
          laurentToEulerStage ω degx pos n
            (basisCorrelatorExtension corr (r + 1) d (fun j => Finsupp.basisSingleOne (idx j))
              (Fin.snoc (fun _ : Fin r => 0) k₀))) =
      ∑ idx' : Fin r → Fin N,
        (List.ofFn fun j : Fin r =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin r, if l < j then (deg (idx' l) : ℤ) else 0) n
            ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr t0 (idx' j))).prod *
          laurentToEulerStage ω degx pos n
            (Polynomial.toLaurent (corr (r + 1) d (Fin.snoc idx' i)
              (Fin.snoc (fun _ : Fin r => 0) k₀))) := by
    have hsnoc_term : ∀ idx' : Fin r → Fin N,
        (List.ofFn fun j : Fin (r + 1) =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin (r + 1), if l < j then (deg (Fin.snoc (α := fun _ => Fin N) idx' i l) : ℤ) else 0) n
            ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr
              (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                (fun _ => t0) (1 ⊗ₜ[ℂ] Finsupp.single i 1) j)
              (Fin.snoc (α := fun _ => Fin N) idx' i j))).prod *
          laurentToEulerStage ω degx pos n
            (basisCorrelatorExtension corr (r + 1) d
              (fun j => Finsupp.basisSingleOne (Fin.snoc (α := fun _ => Fin N) idx' i j))
              (Fin.snoc (fun _ : Fin r => 0) k₀)) =
        (List.ofFn fun j : Fin r =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin r, if l < j then (deg (idx' l) : ℤ) else 0) n
            ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr t0 (idx' j))).prod *
          laurentToEulerStage ω degx pos n
            (Polynomial.toLaurent (corr (r + 1) d (Fin.snoc (α := fun _ => Fin N) idx' i)
              (Fin.snoc (fun _ : Fin r => 0) k₀))) := by
      intro idx'
      rw [List.ofFn_succ', List.prod_concat, Fin.snoc_last, Fin.snoc_last, hrepr_last,
        ite_eq_left rfl, map_one, mul_one, hbce]
      congr 2
      congr 1
      funext j
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      congr 2
      rw [Fin.sum_univ_castSucc]
      have hnotlt : ¬ Fin.last r < j.castSucc := not_lt.mpr (Fin.le_last _)
      rw [ite_eq_right hnotlt, add_zero]
      refine Finset.sum_congr rfl fun l _ => by simp [Fin.castSucc_lt_castSucc_iff]
    symm
    refine Finset.sum_bij_ne_zero (fun (idx' : Fin r → Fin N) _ _ => Fin.snoc idx' i)
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun idx' _ _ => (hsnoc_term idx').symm)
    · intro idx₁ _ _ idx₂ _ _ h
      funext j
      have hj := congrFun h j.castSucc
      simpa only [Fin.snoc_castSucc] using hj
    · intro idx _ hne
      have hlast : idx (Fin.last r) = i := by
        by_contra hne_i
        apply hne
        have h0 : (List.ofFn fun j : Fin (r + 1) =>
            eulerStageTwist ω degx pos degΓ
              (∑ l : Fin (r + 1), if l < j then (deg (idx l) : ℤ) else 0) n
              ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr
                (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ))
                  (fun _ => t0) (1 ⊗ₜ[ℂ] Finsupp.single i 1) j) (idx j))).prod = 0 := by
          rw [List.ofFn_succ', List.prod_concat, Fin.snoc_last, hrepr_last,
            ite_eq_right hne_i, map_zero, mul_zero]
        rw [h0, zero_mul]
      have hidx_eq : idx = Fin.snoc (Fin.init idx) i := by
        funext j
        exact Fin.lastCases (by simp [hlast]) (fun j' => by simp [Fin.init]) j
      refine ⟨Fin.init idx, Finset.mem_univ _, ?_, hidx_eq.symm⟩
      intro hz
      apply hne
      rw [hidx_eq, hsnoc_term]
      exact hz
  rw [hsum_snoc]
  -- Expand each factor using hrepr_t0 and distribute over Fin r → S
  have hexp : ∀ idx' : Fin r → Fin N,
      (List.ofFn fun j : Fin r =>
        eulerStageTwist ω degx pos degΓ
          (∑ l : Fin r, if l < j then (deg (idx' l) : ℤ) else 0) n
          ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr t0 (idx' j))).prod =
      ∑ w : Fin r → S,
        (List.ofFn fun j : Fin r =>
          if (ofLex (w j).1).1 = idx' j then
            eulerStageTwist ω degx pos degΓ
              (∑ l : Fin r, if l < j then (deg (idx' l) : ℤ) else 0) n
              (eulerStageMonomial ω degx pos n 0 (Finsupp.single (w j).1 1) *
                laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex (w j).1).2 : ℤ)))
          else 0).prod := by
    intro idx'
    have hf : (fun j : Fin r =>
        eulerStageTwist ω degx pos degΓ
          (∑ l : Fin r, if l < j then (deg (idx' l) : ℤ) else 0) n
          ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr t0 (idx' j))) =
        fun j : Fin r => ∑ a ∈ S,
          if (ofLex a).1 = idx' j then
            eulerStageTwist ω degx pos degΓ
              (∑ l : Fin r, if l < j then (deg (idx' l) : ℤ) else 0) n
              (eulerStageMonomial ω degx pos n 0 (Finsupp.single a 1) *
                laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex a).2 : ℤ)))
          else 0 := by
      funext j
      rw [hrepr_t0, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · rfl
      · exact map_zero _
    rw [hf, hlist_sum_prod]
  simp_rw [hexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (fun j : Fin r => (ofLex (w j).1).1)]
  · simp only [ite_true]
    have htw_mul : (fun j : Fin r =>
        eulerStageTwist ω degx pos degΓ
          (∑ l : Fin r, if l < j then (deg (ofLex (w l).1).1 : ℤ) else 0) n
          (eulerStageMonomial ω degx pos n 0 (Finsupp.single (w j).1 1) *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex (w j).1).2 : ℤ)))) =
        fun j : Fin r =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin r, if l < j then (deg (ofLex (w l).1).1 : ℤ) else 0) n
            (eulerStageMonomial ω degx pos n 0 (Finsupp.single (w j).1 1)) *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex (w j).1).2 : ℤ)) := by
      funext j
      rw [map_mul, eulerStageTwist_laurentToEulerStage]
    rw [htw_mul, hpull_laur]
    let word : List J := List.ofFn (fun j : Fin r => (w j).1)
    have hword_len : word.length = r := List.length_ofFn
    have hword_prod := eulerStage_word_prod_eq_monomial ω degx pos degΓ
      (fun a => (deg (ofLex a).1 : ℤ)) hqdeg_odd n word
    dsimp only at hword_prod
    rw [← hodd_eq_degx] at hword_prod
    have hofFn_eq :
        (List.ofFn fun j : Fin r =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin r, if l < j then (deg (ofLex (w l).1).1 : ℤ) else 0) n
            (eulerStageMonomial ω degx pos n 0 (Finsupp.single (w j).1 1))) =
        (List.ofFn fun j : Fin word.length =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin word.length, if l < j then (deg (ofLex (word.get l)).1 : ℤ) else 0) n
            (eulerStageMonomial ω degx pos n 0 (Finsupp.single (word.get j) 1))) := by
      apply List.ext_getElem
      · simp [word]
      · intro m hm₁ hm₂
        have hm₁' : m < r := by simpa using hm₁
        have hm₂' : m < word.length := by simpa using hm₂
        simp only [List.getElem_ofFn]
        have hget : word.get ⟨m, hm₂'⟩ = (w ⟨m, hm₁'⟩).1 := by
          simp [word, List.get_eq_getElem]
        rw [hget]
        congr 2
        refine Finset.sum_bij (fun (l : Fin r) _ => (⟨l.val, by omega⟩ : Fin word.length))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l _ => ⟨⟨l.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun l _ => ?_)
        have hgl : word.get ⟨l.val, by omega⟩ = (w l).1 := by
          simp [word, List.get_eq_getElem]
        rw [hgl]
        rfl
    rw [hofFn_eq, hword_prod, smul_mul_assoc, smul_mul_assoc, mul_assoc]
    congr 2
    rw [hmatch d k₀ word i]
    have hsum_eq : (List.ofFn fun j : Fin r => (ofLex (w j).1).2).sum =
        (word.map fun a => (ofLex a).2).sum := by
      simp [word, List.map_ofFn, Function.comp_def]
    have hcorr_eq : corr (r + 1) d (Fin.snoc (fun j : Fin r => (ofLex (w j).1).1) i)
          (Fin.snoc (fun _ : Fin r => 0) k₀) =
        corr (word.length + 1) d
          (Fin.snoc (fun j : Fin word.length => (ofLex (word.get j)).1) i)
          (Fin.snoc (fun _ : Fin word.length => 0) k₀) := by
      have hcast_corr : ∀ (m : ℕ) (hm : r = m)
          (f : Fin m → Fin N),
          (∀ j : Fin r, (ofLex (w j).1).1 = f (Fin.cast hm j)) →
          corr (r + 1) d (Fin.snoc (fun j : Fin r => (ofLex (w j).1).1) i)
            (Fin.snoc (fun _ : Fin r => 0) k₀) =
          corr (m + 1) d (Fin.snoc f i) (Fin.snoc (fun _ : Fin m => 0) k₀) := by
        intro m hm f hf
        subst hm
        congr 1
        funext j
        exact Fin.lastCases (by simp) (fun j' => by simp [hf j']) j
      exact hcast_corr word.length hword_len.symm
        (fun j : Fin word.length => (ofLex (word.get j)).1)
        (fun j => by simp [word, List.get_eq_getElem])
    rw [← map_mul]
    congr 1
    rw [map_mul, Polynomial.toLaurent_X_pow, hsum_eq, hcorr_eq]
  · intro idx' _ hne
    obtain ⟨j, hj⟩ : ∃ j : Fin r, (ofLex (w j).1).1 ≠ idx' j := by
      by_contra hall; push Not at hall; exact hne (funext fun j => (hall j).symm)
    have hprod0 : (List.ofFn fun l : Fin r =>
        if (ofLex (w l).1).1 = idx' l then
          eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin r, if l' < l then (deg (idx' l') : ℤ) else 0) n
            (eulerStageMonomial ω degx pos n 0 (Finsupp.single (w l).1 1) *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T ((ofLex (w l).1).2 : ℤ)))
        else 0).prod = 0 := by
      apply List.prod_eq_zero
      rw [List.mem_ofFn]
      exact ⟨j, by rw [ite_eq_right hj]⟩
    rw [hprod0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end HodgeAtoms
