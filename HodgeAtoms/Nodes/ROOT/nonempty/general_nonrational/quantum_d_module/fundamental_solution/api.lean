module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
public import Mathlib.Algebra.Module.LinearMap.Basic

public section

namespace HodgeAtoms

/-- At inverse-loop power `k + 1`, the genus-zero fundamental solution coefficient is zero at the
identity term `(d, m) = (0, 0)`, and otherwise is the signed dual of the descendant bulk
coefficient of `⟨a, τ, …, τ, ψ^k ·⟩`. -/
@[blueprint "bulk_qde_fs_succ"]
theorem genusZeroFundamentalSolution_succ
    {A H D I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder I]
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H)
    (odd : I → Bool) (correlator : D → ℕ → List H → Module.Dual A H)
    (a : H) (aOdd : Bool) (d : D) (m : I →₀ ℕ) (k : ℕ) :
    genusZeroFundamentalSolution pairing insertion odd correlator a aOdd d m (k + 1) =
      if d = 0 ∧ m = 0 then 0
      else ((-1 : A) ^ (if aOdd then m.toMultiset.toList.countP odd else 0)) •
        pairing.symm (descendantBulkCoefficient odd m fun word =>
          correlator d k (a :: word.map insertion)) := by
  classical
  rw [genusZeroFundamentalSolution.eq_def]
  dsimp only
  split_ifs <;> rfl

/-- At inverse-loop power `0`, the genus-zero fundamental solution coefficient is the input
class on the identity term `(d, m) = (0, 0)` and zero otherwise. -/
theorem genusZeroFundamentalSolution_zero
    {A H D I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder I]
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H)
    (odd : I → Bool) (correlator : D → ℕ → List H → Module.Dual A H)
    (a : H) (aOdd : Bool) (d : D) (m : I →₀ ℕ) :
    genusZeroFundamentalSolution pairing insertion odd correlator a aOdd d m 0 =
      if d = 0 ∧ m = 0 then a else 0 := by
  classical
  rw [genusZeroFundamentalSolution.eq_def]
  dsimp only
  by_cases h : d = 0 ∧ m = 0 <;> simp [h]

/-- The coefficient family of `genusZeroFundamentalSolution` applied through a parity
decomposition exists as an `A`-linear endomorphism family: it is the identity at
`(0, 0, 0)`, zero at `(0, 0, j + 1)`, and has finite support in `j` at each fixed
`(d, m)`. This is the `T` input to `fundamental_solution_invertible`. -/
theorem fundamentalSolutionInvertible_coeffFamily_exists
    {A H D I : Type*} [CommRing A] [Algebra ℚ A]
    [AddCommGroup H] [Module A H] [LinearOrder I]
    [AddCommMonoid D] [DecidableEq D]
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H) (odd : I → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (evenPart oddPart : H →ₗ[A] H)
    (hDecomp : evenPart + oddPart = LinearMap.id)
    (hAdd : ∀ (d : D) (k : ℕ) (xs : List H) (a b : H),
      correlator d k ((a + b) :: xs) = correlator d k (a :: xs) + correlator d k (b :: xs))
    (hSmul : ∀ (d : D) (k : ℕ) (xs : List H) (r : A) (a : H),
      correlator d k ((r • a) :: xs) = r • correlator d k (a :: xs))
    (hBound : ∀ (d : D) (n : ℕ), ∃ K : ℕ, ∀ (k : ℕ) (xs : List H),
      xs.length = n → K < k → correlator d k xs = 0) :
    ∃ T : D × (I →₀ ℕ) × ℕ → Module.End A H,
      (∀ (a : H) (d : D) (m : I →₀ ℕ) (j : ℕ),
        T (d, m, j) a =
          genusZeroFundamentalSolution pairing insertion odd correlator (evenPart a) false d m j +
          genusZeroFundamentalSolution pairing insertion odd correlator (oddPart a) true d m j)
      ∧ T (0, 0, 0) = 1
      ∧ (∀ j : ℕ, T (0, 0, j + 1) = 0)
      ∧ (∀ (d : D) (m : I →₀ ℕ), ∃ J : ℕ, ∀ j : ℕ, J < j → T (d, m, j) = 0) := by
  classical
  -- Evaluation equations for `genusZeroFundamentalSolution`, from its defining equation.
  have hgen0_true : ∀ (inp : H) (p : Bool) (d : D) (m : I →₀ ℕ), d = 0 ∧ m = 0 →
      genusZeroFundamentalSolution pairing insertion odd correlator inp p d m 0 = inp := by
    intro inp p d m h
    rw [genusZeroFundamentalSolution.eq_def]
    dsimp only
    rw [ite_eq_left h]
  have hgen0_false : ∀ (inp : H) (p : Bool) (d : D) (m : I →₀ ℕ), ¬(d = 0 ∧ m = 0) →
      genusZeroFundamentalSolution pairing insertion odd correlator inp p d m 0 = 0 := by
    intro inp p d m h
    rw [genusZeroFundamentalSolution.eq_def]
    dsimp only
    rw [ite_eq_right h]
  have hgenSucc_zero : ∀ (inp : H) (p : Bool) (d : D) (m : I →₀ ℕ) (k : ℕ), d = 0 ∧ m = 0 →
      genusZeroFundamentalSolution pairing insertion odd correlator inp p d m (k + 1) = 0 := by
    intro inp p d m k h
    rw [genusZeroFundamentalSolution.eq_def]
    dsimp only
    rw [ite_eq_left h]
  have hgenSucc : ∀ (inp : H) (p : Bool) (d : D) (m : I →₀ ℕ) (k : ℕ), ¬(d = 0 ∧ m = 0) →
      genusZeroFundamentalSolution pairing insertion odd correlator inp p d m (k + 1) =
        ((-1 : A) ^ (if p then m.toMultiset.toList.countP odd else 0)) •
          pairing.symm (descendantBulkCoefficient odd m fun word =>
            correlator d k (inp :: word.map insertion)) := by
    intro inp p d m k h
    rw [genusZeroFundamentalSolution.eq_def]
    dsimp only
    rw [ite_eq_right h]
  -- Package the correlator as an `A`-linear map in its first insertion.
  let C : D → ℕ → List H → (H →ₗ[A] Module.Dual A H) := fun d k xs =>
    { toFun := fun a => correlator d k (a :: xs)
      map_add' := fun a b => hAdd d k xs a b
      map_smul' := fun r a => by simp [hSmul d k xs r a] }
  -- Extract the bulk coefficient of the packaged family.
  let bulk : D → ℕ → (I →₀ ℕ) → (H →ₗ[A] Module.Dual A H) := fun d k m =>
    descendantBulkCoefficient odd m fun word => C d k (word.map insertion)
  have hbulk_eval : ∀ (d : D) (k : ℕ) (m : I →₀ ℕ) (x : H),
      bulk d k m x =
        descendantBulkCoefficient odd m fun word => correlator d k (x :: word.map insertion) := by
    intro d k m x
    have h := descendantBulkCoefficient_map
      ((LinearMap.applyₗ (R := A) (M₂ := Module.Dual A H) x).restrictScalars ℚ)
      odd m (fun word => C d k (word.map insertion))
    exact h
  -- The coefficient family for one parity projection.
  let Tf : Bool → (H →ₗ[A] H) → D × (I →₀ ℕ) × ℕ → (H →ₗ[A] H) := fun p proj x =>
    match x with
    | (d, m, 0) => if d = 0 ∧ m = 0 then proj else 0
    | (d, m, k + 1) =>
      if d = 0 ∧ m = 0 then 0
      else (((-1 : A) ^ (if p then m.toMultiset.toList.countP odd else 0)) •
        (pairing.symm.toLinearMap.comp (bulk d k m))).comp proj
  have hTf0_true : ∀ (p : Bool) (proj : H →ₗ[A] H) (d : D) (m : I →₀ ℕ), d = 0 ∧ m = 0 →
      Tf p proj (d, m, 0) = proj := by
    intro p proj d m h
    show (if d = 0 ∧ m = 0 then proj else (0 : H →ₗ[A] H)) = proj
    rw [ite_eq_left h]
  have hTf0_false : ∀ (p : Bool) (proj : H →ₗ[A] H) (d : D) (m : I →₀ ℕ), ¬(d = 0 ∧ m = 0) →
      Tf p proj (d, m, 0) = 0 := by
    intro p proj d m h
    show (if d = 0 ∧ m = 0 then proj else (0 : H →ₗ[A] H)) = 0
    rw [ite_eq_right h]
  have hTfSucc_zero : ∀ (p : Bool) (proj : H →ₗ[A] H) (d : D) (m : I →₀ ℕ) (k : ℕ),
      d = 0 ∧ m = 0 → Tf p proj (d, m, k + 1) = 0 := by
    intro p proj d m k h
    show (if d = 0 ∧ m = 0 then (0 : H →ₗ[A] H)
      else (((-1 : A) ^ (if p then m.toMultiset.toList.countP odd else 0)) •
        (pairing.symm.toLinearMap.comp (bulk d k m))).comp proj) = 0
    rw [ite_eq_left h]
  have hTfSucc_apply : ∀ (p : Bool) (proj : H →ₗ[A] H) (d : D) (m : I →₀ ℕ) (k : ℕ) (a : H),
      ¬(d = 0 ∧ m = 0) →
      Tf p proj (d, m, k + 1) a =
        ((-1 : A) ^ (if p then m.toMultiset.toList.countP odd else 0)) •
          pairing.symm (bulk d k m (proj a)) := by
    intro p proj d m k a h
    show (if d = 0 ∧ m = 0 then (0 : H →ₗ[A] H)
      else (((-1 : A) ^ (if p then m.toMultiset.toList.countP odd else 0)) •
        (pairing.symm.toLinearMap.comp (bulk d k m))).comp proj) a = _
    rw [ite_eq_right h]
    split_ifs <;> simp [LinearMap.comp_apply]
  -- The total coefficient family.
  let T : D × (I →₀ ℕ) × ℕ → Module.End A H := fun x =>
    Tf false evenPart x + Tf true oddPart x
  have hT_apply : ∀ (a : H) (d : D) (m : I →₀ ℕ) (j : ℕ),
      T (d, m, j) a =
        genusZeroFundamentalSolution pairing insertion odd correlator (evenPart a) false d m j +
        genusZeroFundamentalSolution pairing insertion odd correlator (oddPart a) true d m j := by
    intro a d m j
    by_cases hcond : d = 0 ∧ m = 0
    · cases j with
      | zero =>
        show (Tf false evenPart (d, m, 0) + Tf true oddPart (d, m, 0)) a = _
        rw [hTf0_true false evenPart d m hcond, hTf0_true true oddPart d m hcond,
          hgen0_true (evenPart a) false d m hcond, hgen0_true (oddPart a) true d m hcond]
        rfl
      | succ k =>
        show (Tf false evenPart (d, m, k + 1) + Tf true oddPart (d, m, k + 1)) a = _
        rw [hTfSucc_zero false evenPart d m k hcond, hTfSucc_zero true oddPart d m k hcond,
          hgenSucc_zero (evenPart a) false d m k hcond, hgenSucc_zero (oddPart a) true d m k hcond]
        simp
    · cases j with
      | zero =>
        show (Tf false evenPart (d, m, 0) + Tf true oddPart (d, m, 0)) a = _
        rw [hTf0_false false evenPart d m hcond, hTf0_false true oddPart d m hcond,
          hgen0_false (evenPart a) false d m hcond, hgen0_false (oddPart a) true d m hcond]
        simp
      | succ k =>
        show (Tf false evenPart (d, m, k + 1) + Tf true oddPart (d, m, k + 1)) a = _
        rw [LinearMap.add_apply, hTfSucc_apply false evenPart d m k a hcond,
          hTfSucc_apply true oddPart d m k a hcond,
          hgenSucc (evenPart a) false d m k hcond, hgenSucc (oddPart a) true d m k hcond,
          hbulk_eval d k m (evenPart a), hbulk_eval d k m (oddPart a)]
  have hT000 : T (0, 0, 0) = 1 := by
    apply LinearMap.ext
    intro a
    rw [hT_apply a 0 0 0, hgen0_true (evenPart a) false 0 0 ⟨rfl, rfl⟩,
      hgen0_true (oddPart a) true 0 0 ⟨rfl, rfl⟩]
    have h := LinearMap.congr_fun hDecomp a
    simp only [LinearMap.add_apply, LinearMap.id_apply] at h
    rw [h]
    simp [Module.End.one_eq_id]
  have hT0succ : ∀ j : ℕ, T (0, 0, j + 1) = 0 := by
    intro j
    apply LinearMap.ext
    intro a
    rw [hT_apply a 0 0 (j + 1), hgenSucc_zero (evenPart a) false 0 0 j ⟨rfl, rfl⟩,
      hgenSucc_zero (oddPart a) true 0 0 j ⟨rfl, rfl⟩]
    simp
  have hTfin : ∀ (d : D) (m : I →₀ ℕ), ∃ J : ℕ, ∀ j : ℕ, J < j → T (d, m, j) = 0 := by
    intro d m
    by_cases hcond : d = 0 ∧ m = 0
    · refine ⟨0, fun j hj => ?_⟩
      cases j with
      | zero => exact absurd hj (Nat.lt_irrefl 0)
      | succ k =>
        obtain ⟨rfl, rfl⟩ := hcond
        exact hT0succ k
    · obtain ⟨K, hK⟩ := hBound d (m.toMultiset.toList.length + 1)
      refine ⟨K + 1, fun j hj => ?_⟩
      cases j with
      | zero => omega
      | succ k =>
        have hk : K < k := by omega
        apply LinearMap.ext
        intro a
        rw [hT_apply a d m (k + 1), hgenSucc (evenPart a) false d m k hcond,
          hgenSucc (oddPart a) true d m k hcond]
        have hbulk0 : ∀ (x : H),
            descendantBulkCoefficient odd m (fun word =>
              correlator d k (x :: word.map insertion)) = 0 := by
          intro x
          by_contra hne
          obtain ⟨word, hword, hne2⟩ :=
            exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero odd m
              (fun word => correlator d k (x :: word.map insertion)) hne
          have hlen : word.length = m.toMultiset.toList.length :=
            (List.mem_permutations.mp (List.mem_toFinset.mp hword)).length_eq
          have hzero := hK k (x :: word.map insertion) (by simp [hlen]) hk
          exact hne2 hzero
        rw [hbulk0 (evenPart a), hbulk0 (oddPart a)]
        simp
  exact ⟨T, hT_apply, hT000, hT0succ, hTfin⟩

end HodgeAtoms
