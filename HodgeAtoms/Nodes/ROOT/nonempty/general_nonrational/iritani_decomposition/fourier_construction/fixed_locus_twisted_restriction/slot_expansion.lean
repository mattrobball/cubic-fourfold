module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_parity

public section
open scoped TensorProduct
namespace HodgeAtoms
open QRR

/-- Distribute the ordered stage correlator on differences into a sum over choices of a positive or negated input in each slot before the final mark. -/
theorem bigJFixed_slot_expansion
    {Γ Γ' J I H : Type} [AddCommMonoid Γ'] [LinearOrder J]
    [Fintype I] [AddCommGroup H] [Module ℂ H]
    (ω : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ' →+ ℤ)
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) (d : Γ) {m : ℕ}
    (u v : Fin m → EulerStage ω degx pos n ⊗[ℂ] H)
    (z : EulerStage ω degx pos n ⊗[ℂ] H) (k : Fin (m+1) → ℕ) :
    let B := EulerStage ω degx pos n ⊗[ℂ] H
    eulerStageCorrelator ω degx pos degΓ corr φ deg n d
      (Fin.snoc (α := fun _ => B) (fun l => u l - v l) z) k =
    ∑ f : Fin m → Bool, eulerStageCorrelator ω degx pos degΓ corr φ deg n d
      (Fin.snoc (α := fun _ => B) (fun l => if f l then -v l else u l) z) k := by
  show eulerStageCorrelator ω degx pos degΓ corr φ deg n d
        (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] H) (fun l => u l - v l) z) k =
      ∑ f : Fin m → Bool, eulerStageCorrelator ω degx pos degΓ corr φ deg n d
        (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] H) (fun l => if f l then -v l else u l) z) k
  have hflag : ∀ (m : ℕ) (A B : Fin m → EulerStage ω degx pos n),
      (List.ofFn fun j => A j - B j).prod =
        ∑ f : Fin m → Bool, (List.ofFn fun j => if f j then -B j else A j).prod := by
    intro m
    induction m with
    | zero =>
        intro A B
        simp only [List.ofFn_zero, List.prod_nil]
        rw [Finset.sum_const, Finset.card_univ]
        simp
    | succ m ih =>
        intro A B
        have hL : (List.ofFn fun j : Fin (m + 1) => A j - B j).prod =
            (A 0 - B 0) * (List.ofFn fun j : Fin m => A j.succ - B j.succ).prod := by
          rw [List.ofFn_succ, List.prod_cons]
        have hR : ∀ f : Fin (m + 1) → Bool,
            (List.ofFn fun j => if f j then -B j else A j).prod =
              (if f 0 then -B 0 else A 0) *
                (List.ofFn fun j : Fin m => if f j.succ then -B j.succ else A j.succ).prod := by
          intro f
          rw [List.ofFn_succ, List.prod_cons]
        rw [hL]
        symm
        calc (∑ f : Fin (m + 1) → Bool, (List.ofFn fun j => if f j then -B j else A j).prod)
            = ∑ p : Bool × (Fin m → Bool),
                (List.ofFn fun j => if Fin.consEquiv (fun _ => Bool) p j then -B j else A j).prod :=
              (Equiv.sum_comp (Fin.consEquiv (fun _ => Bool))
                (fun f : Fin (m + 1) → Bool =>
                  (List.ofFn fun j => if f j then -B j else A j).prod)).symm
          _ = ∑ b : Bool, ∑ f' : Fin m → Bool,
                (List.ofFn fun j => if Fin.consEquiv (fun _ => Bool) (b, f') j then -B j else A j).prod :=
              Fintype.sum_prod_type _
          _ = ∑ b : Bool, ∑ f' : Fin m → Bool,
                (if b then -B 0 else A 0) *
                  (List.ofFn fun j : Fin m => if f' j then -B j.succ else A j.succ).prod := by
              apply Finset.sum_congr rfl
              intro b _
              apply Finset.sum_congr rfl
              intro f' _
              rw [hR]
              simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
          _ = ∑ f' : Fin m → Bool, ∑ b : Bool,
                (if b then -B 0 else A 0) *
                  (List.ofFn fun j : Fin m => if f' j then -B j.succ else A j.succ).prod :=
              Finset.sum_comm
          _ = ∑ f' : Fin m → Bool,
                ((-B 0) * (List.ofFn fun j : Fin m => if f' j then -B j.succ else A j.succ).prod +
                  A 0 * (List.ofFn fun j : Fin m => if f' j then -B j.succ else A j.succ).prod) := by
              apply Finset.sum_congr rfl
              intro f' _
              rw [Fintype.sum_bool]
              simp
          _ = ∑ f' : Fin m → Bool, (A 0 + -B 0) *
                (List.ofFn fun j : Fin m => if f' j then -B j.succ else A j.succ).prod := by
              apply Finset.sum_congr rfl
              intro f' _
              rw [add_mul]
              exact add_comm _ _
          _ = (A 0 + -B 0) * ∑ f' : Fin m → Bool,
                (List.ofFn fun j : Fin m => if f' j then -B j.succ else A j.succ).prod := by
              rw [Finset.mul_sum]
          _ = (A 0 - B 0) * (List.ofFn fun j : Fin m => A j.succ - B j.succ).prod := by
              rw [sub_eq_add_neg]
              congr 1
              simpa using (ih (fun j => A j.succ) (fun j => B j.succ)).symm
  simp only [eulerStageCorrelator_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hsplit : ∀ t : Fin (m + 1) → EulerStage ω degx pos n ⊗[ℂ] H,
      (List.ofFn fun j => eulerStageTwist ω degx pos degΓ
          (∑ l : Fin (m + 1), if l < j then (deg (i l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω degx pos n)).repr (t j) (i j))).prod =
        (List.ofFn fun l : Fin m => eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin (m + 1), if l' < l.castSucc then (deg (i l') : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (t l.castSucc) (i l.castSucc))).prod *
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin (m + 1), if l < Fin.last m then (deg (i l) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (t (Fin.last m)) (i (Fin.last m))) := by
    intro t
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
  have hq : ∀ l : Fin m,
      (∑ l' : Fin (m + 1), if l' < l.castSucc then (deg (i l') : ℤ) else 0) =
        ∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0 := by
    intro l
    rw [Fin.sum_univ_castSucc]
    have h0 : ¬ (Fin.last m < l.castSucc) := not_lt.mpr (le_of_lt (Fin.castSucc_lt_last l))
    simp [h0, Fin.castSucc_lt_castSucc_iff]
  have hdiff : ∀ l : Fin m,
      eulerStageTwist ω degx pos degΓ
          (∑ l' : Fin (m + 1), if l' < l.castSucc then (deg (i l') : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω degx pos n)).repr (u l - v l) (i l.castSucc)) =
        eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc)) -
          eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc)) := by
    intro l
    rw [hq l]
    have hr : (φ.baseChange (EulerStage ω degx pos n)).repr (u l - v l) (i l.castSucc) =
        (φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc) -
          (φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc) := by
      rw [map_sub, Finsupp.sub_apply]
    rw [hr, map_sub]
  have hchoice : ∀ (f : Fin m → Bool) (l : Fin m),
      eulerStageTwist ω degx pos degΓ
          (∑ l' : Fin (m + 1), if l' < l.castSucc then (deg (i l') : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω degx pos n)).repr (if f l then -v l else u l) (i l.castSucc)) =
        if f l then
          - eulerStageTwist ω degx pos degΓ
              (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
              ((φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc))
        else
          eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc)) := by
    intro f l
    rw [hq l]
    by_cases hf : f l = true <;> simp [hf, map_neg, Finsupp.neg_apply]
  have hL : (List.ofFn fun j : Fin (m + 1) => eulerStageTwist ω degx pos degΓ
        (∑ l : Fin (m + 1), if l < j then (deg (i l) : ℤ) else 0) n
        ((φ.baseChange (EulerStage ω degx pos n)).repr
          ((Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] H) (fun l => u l - v l) z) j) (i j))).prod *
      laurentToEulerStage ω degx pos n (corr (m + 1) d (fun j => φ (i j)) k) =
      (List.ofFn fun l : Fin m =>
        eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc)) -
          eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc))).prod *
      (eulerStageTwist ω degx pos degΓ
          (∑ l : Fin (m + 1), if l < Fin.last m then (deg (i l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω degx pos n)).repr z (i (Fin.last m))) *
        laurentToEulerStage ω degx pos n (corr (m + 1) d (fun j => φ (i j)) k)) := by
    rw [hsplit]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_assoc]
    congr 1
    apply congrArg List.prod
    apply List.ofFn_inj.mpr
    funext l
    exact hdiff l
  have hR : ∀ f : Fin m → Bool,
      (List.ofFn fun j : Fin (m + 1) => eulerStageTwist ω degx pos degΓ
          (∑ l : Fin (m + 1), if l < j then (deg (i l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω degx pos n)).repr
            ((Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] H)
              (fun l => if f l then -v l else u l) z) j) (i j))).prod *
        laurentToEulerStage ω degx pos n (corr (m + 1) d (fun j => φ (i j)) k) =
      (List.ofFn fun l : Fin m =>
        if f l then
          - eulerStageTwist ω degx pos degΓ
              (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
              ((φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc))
        else
          eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc))).prod *
      (eulerStageTwist ω degx pos degΓ
          (∑ l : Fin (m + 1), if l < Fin.last m then (deg (i l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω degx pos n)).repr z (i (Fin.last m))) *
        laurentToEulerStage ω degx pos n (corr (m + 1) d (fun j => φ (i j)) k)) := by
    intro f
    rw [hsplit]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_assoc]
    congr 1
    apply congrArg List.prod
    apply List.ofFn_inj.mpr
    funext l
    exact hchoice f l
  have hsum : (∑ f : Fin m → Bool,
        (List.ofFn fun l : Fin m =>
          if f l then
            - eulerStageTwist ω degx pos degΓ
                (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
                ((φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc))
          else
            eulerStageTwist ω degx pos degΓ
              (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
              ((φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc))).prod) =
      (List.ofFn fun l : Fin m =>
        eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc)) -
          eulerStageTwist ω degx pos degΓ
            (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc))).prod := by
    simpa using (hflag m
      (fun l => eulerStageTwist ω degx pos degΓ
        (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
        ((φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc)))
      (fun l => eulerStageTwist ω degx pos degΓ
        (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
        ((φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc)))).symm
  rw [hL]
  have hsumR : (∑ f : Fin m → Bool,
        (List.ofFn fun j : Fin (m + 1) => eulerStageTwist ω degx pos degΓ
            (∑ l : Fin (m + 1), if l < j then (deg (i l) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr
              ((Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] H)
                (fun l => if f l then -v l else u l) z) j) (i j))).prod *
          laurentToEulerStage ω degx pos n (corr (m + 1) d (fun j => φ (i j)) k)) =
      (∑ f : Fin m → Bool,
        (List.ofFn fun l : Fin m =>
          if f l then
            - eulerStageTwist ω degx pos degΓ
                (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
                ((φ.baseChange (EulerStage ω degx pos n)).repr (v l) (i l.castSucc))
          else
            eulerStageTwist ω degx pos degΓ
              (∑ l' : Fin m, if l' < l then (deg (i l'.castSucc) : ℤ) else 0) n
              ((φ.baseChange (EulerStage ω degx pos n)).repr (u l) (i l.castSucc))).prod) *
      (eulerStageTwist ω degx pos degΓ
          (∑ l : Fin (m + 1), if l < Fin.last m then (deg (i l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω degx pos n)).repr z (i (Fin.last m))) *
        laurentToEulerStage ω degx pos n (corr (m + 1) d (fun j => φ (i j)) k)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => hR f
  rw [hsumR, hsum]

end HodgeAtoms
