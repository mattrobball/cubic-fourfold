module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_blocks
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.expand_shift
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis_change
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient_smul
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.quantum_product_constants_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.quantum_product_constants_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.two_insertion_word_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.finite_factorization
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Data.Finsupp.Order

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical BigOperators

namespace HodgeAtoms

/-- The scalar pairing of the coefficient of a star product with a class depends only on the
homogeneous basis, under the parity, support and sign hypotheses. -/
theorem bulkStarFamily_coeff_basis_change
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hfib : ∀ x : L, {d | exponent d = x}.Finite)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (c0 : J →₀ ℕ) (nshift : ℕ) (t : ℤ) (σ : (J →₀ ℕ) → ℂ)
    (hτA : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hζA : ∀ l m, (l, m + nshift • c0) ∉ A → ζ l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    {N N' : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (b' : Module.Basis (Fin N') ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg' : Fin N' → ℕ) (hb' : ∀ i, ∃ x, b' i = DirectSum.of _ (deg' i) x)
    (l : L) (m : J →₀ ℕ) (k : ℕ)
    (c : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hm : ∀ j, Odd (theta j) → m j ≤ 1)
    (hsign : ∀ (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) (P : Fin N →₀ ℕ),
      (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
      ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => b.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
      bulkStarFamilySign theta t deg ψ φ Λ P = bulkStarSignIn theta ψ φ Λ * σ ψ.2)
    (hsign' : ∀ (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) (P : Fin N' →₀ ℕ),
      (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
      ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => b'.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
      bulkStarFamilySign theta t deg' ψ φ Λ P = bulkStarSignIn theta ψ φ Λ * σ ψ.2)
    (T : Finset (effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
      (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ))))
    (hTle : ∀ q ∈ T, q.2.1.2 ≤ m)
    (hTv : ∀ q ∈ T, v q.2.1.1 q.2.1.2 ≠ 0)
    (hT : ∀ (d : effectiveNumericalCurveClasses Y.structureMap)
      (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))),
      v ψ.1 ψ.2 ≠ 0 → ζ φ.1 φ.2 ≠ 0 →
      (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) →
      (exponent d, 0) + ψ + φ + Λ.sum = (l, m) →
      (d, ψ, φ, Λ) ∈ T) :
    B ((bulkStarFamily (L := L) (J := J) Y theta exponent character b deg B cor τ t ζ v l m).coeff k) c =
    B ((bulkStarFamily (L := L) (J := J) Y theta exponent character b' deg' B cor τ t ζ v l m).coeff k) c := by
  classical
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let odd : Fin N → Bool := fun i => decide (deg i % 2 = 1)
  let odd' : Fin N' → Bool := fun i => decide (deg' i % 2 = 1)
  let ϑ : Fin N → ℤ := fun i => if decide (deg i % 2 = 1) then (1 : ℤ) else 0
  let ϑ' : Fin N' → ℤ := fun i => if decide (deg' i % 2 = 1) then (1 : ℤ) else 0
  have hodd : ∀ i, odd i = true ↔ Odd (ϑ i) := by
    intro i
    simp only [odd, ϑ]
    by_cases h : deg i % 2 = 1
    · simp [h]
    · simp [h, Nat.odd_iff, h]
  have hodd' : ∀ i, odd' i = true ↔ Odd (ϑ' i) := by
    intro i
    simp only [odd', ϑ']
    by_cases h : deg' i % 2 = 1
    · simp [h]
    · simp [h, Nat.odd_iff, h]
  -- every element straddling two homogeneous basis elements has the same degree
  have degree_eq_of_repr_ne_zero :
      ∀ (N₁ N₂ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H) (d₁ : Fin N₁ → ℕ)
        (hb₁ : ∀ i, ∃ x, b₁ i = DirectSum.of _ (d₁ i) x)
        (b₂ : Module.Basis (Fin N₂) ℂ H) (d₂ : Fin N₂ → ℕ)
        (hb₂ : ∀ i, ∃ x, b₂ i = DirectSum.of _ (d₂ i) x)
        (i : Fin N₁) (j : Fin N₂), b₂.repr (b₁ i) j ≠ 0 → d₁ i = d₂ j := by
    intro N₁ N₂ b₁ d₁ hb₁ b₂ d₂ hb₂ i j h
    have hcomp := bulkRepr_ne_zero_component_ne_zero Y b₂ d₂ hb₂ (b₁ i) j h
    obtain ⟨x, hx⟩ := hb₁ i
    by_contra hne
    rw [hx] at hcomp
    exact hcomp (DirectSum.of_eq_of_ne _ _ _ fun he => hne he.symm)
  let C : Fin N → Fin N' → ℂ := fun i q => b'.repr (b i) q
  have hC : ∀ i q, C i q ≠ 0 → odd i = odd' q := by
    intro i q h
    have hdeg := degree_eq_of_repr_ne_zero N N' b deg hb b' deg' hb' i q h
    simp only [odd, odd', hdeg]
  have hb_change : ∀ i, b i = ∑ q, C i q • b' q := by
    intro i
    exact (b'.sum_repr (b i)).symm
  -- coordinate families transform by C
  have repr_change_all :
      ∀ (u : H), ∀ q, b'.repr u q = ∑ i, C i q * b.repr u i := by
    intro u q
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  -- the normalized bulk coefficient is linear in a single list position
  have cor_set_smul : ∀ (d : effectiveNumericalCurveClasses Y.structureMap)
      (xs : List H) (i : Fin xs.length) (s : ℂ),
      (cor d 0 (xs.set i.val (s • xs.get i)) c) =
        s * (cor d 0 xs c) := by
    intro d xs i s
    let M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin xs.length => H) (Module.Dual ℂ H) :=
      Classical.choose (hIn.2.1 d 0 xs.length)
    have hM : ∀ v : Fin xs.length → H, M v = cor d 0 (List.ofFn v) :=
      Classical.choose_spec (hIn.2.1 d 0 xs.length)
    have hset : xs.set i.val (s • xs.get i) =
        List.ofFn (Function.update (List.get xs) i (s • xs.get i)) := by
      rw [list_ofFn_update_eq_set, List.ofFn_get]
    have hstep : M (Function.update (List.get xs) i (s • xs.get i)) =
        s • M (List.get xs) := by
      have h := M.map_update_smul (List.get xs) i s (xs.get i)
      have h' : (RingHom.id ℂ) s • M (Function.update (List.get xs) i (xs.get i)) =
          s • M (List.get xs) := by
        rw [Function.update_eq_self]
        rfl
      exact h.trans h'
    calc (cor d 0 (xs.set i.val (s • xs.get i)) c)
        = (cor d 0 (List.ofFn (Function.update (List.get xs) i (s • xs.get i))) c) := by
            rw [hset]
      _ = (M (Function.update (List.get xs) i (s • xs.get i))) c := by rw [hM]
      _ = (s • M (List.get xs)) c := by rw [hstep]
      _ = s * (cor d 0 xs c) := by
            rw [hM]
            simp [smul_eq_mul]
  -- the graded sign acts on a homogeneous basis element by a scalar sign
  have gradedSign_basis : ∀ (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H)
      (d₁ : Fin N₁ → ℕ) (hb₁ : ∀ i, ∃ x, b₁ i = DirectSum.of _ (d₁ i) x)
      (j : Fin N₁) (P : Fin N₁ →₀ ℕ),
      gradedSign (fun k : ℕ => Odd k ∧ Odd (TauCeti.oddDegree
        (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P)) (b₁ j) =
        (((-1 : ℂ) ^ (if decide (d₁ j % 2 = 1) then
          ((P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) : ℕ) else 0)) •
          b₁ j) := by
    intro N₁ b₁ d₁ hb₁ j P
    obtain ⟨x, hx⟩ := hb₁ j
    have hdeg := oddDegree_eq_countP (fun q => decide (d₁ q % 2 = 1)) P
    by_cases hP : Odd (d₁ j) ∧ Odd (TauCeti.oddDegree
        (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P)
    · have hdj : decide (d₁ j % 2 = 1) = true :=
        decide_eq_true (Nat.odd_iff.mp hP.1)
      have hcount : Odd (P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) := by
        rw [← hdeg]; exact hP.2
      have hpow : ((-1 : ℂ) ^ (if decide (d₁ j % 2 = 1) then
          ((P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) : ℕ) else 0)) =
          (-1 : ℂ) := by
        rw [if_pos hdj]
        exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mpr hcount
      rw [hpow, hx]
      unfold gradedSign
      rw [DirectSum.map_of]
      rw [if_pos hP]
      simp [neg_one_smul]
    · have hnot : ¬ (Odd (d₁ j) ∧ Odd (TauCeti.oddDegree
          (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P)) := hP
      have hpow : ((-1 : ℂ) ^ (if decide (d₁ j % 2 = 1) then
          ((P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) : ℕ) else 0)) =
          (1 : ℂ) := by
        by_cases hdj : decide (d₁ j % 2 = 1) = true
        · have hoddj : Odd (d₁ j) := Nat.odd_iff.mpr (of_decide_eq_true hdj)
          have hnotcount : ¬ Odd (P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) := by
            intro hc
            exact hnot ⟨hoddj, by rw [hdeg]; exact hc⟩
          rw [if_pos hdj]
          exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mpr
            (Nat.not_odd_iff_even.mp hnotcount)
        · have hdj' : ¬ decide (d₁ j % 2 = 1) = true := hdj
          rw [if_neg hdj', pow_zero]
      rw [hpow, hx]
      unfold gradedSign
      rw [DirectSum.map_of]
      rw [if_neg hnot]
      simp
  -- pairing the quantum product coefficient with a class
  have bulkProdOrd_pairing : ∀ (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H)
      (d₁ : Fin N₁ → ℕ) (hb₁ : ∀ i, ∃ x, b₁ i = DirectSum.of _ (d₁ i) x)
      (i j : Fin N₁) (dd : effectiveNumericalCurveClasses Y.structureMap)
      (P : Fin N₁ →₀ ℕ),
      (B (bulkProdOrd Y b₁ (fun q => decide (d₁ q % 2 = 1)) B cor
        (b₁ i) (decide (d₁ i % 2 = 1)) (b₁ j) dd P)) c =
        (((-1 : ℂ) ^ (if decide (d₁ i % 2 = 1) then
            ((P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) : ℕ) else 0)) *
          ((-1 : ℂ) ^ (if decide (d₁ j % 2 = 1) then
            ((P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) : ℕ) else 0)) *
          (descendantBulkCoefficient
            (fun q => decide (d₁ q % 2 = 1)) P
            (fun w => cor dd 0 (b₁ i :: b₁ j :: w.map b₁) c))) := by
    intro N₁ b₁ d₁ hb₁ i j dd P
    let odd₁ : Fin N₁ → Bool := fun q => decide (d₁ q % 2 = 1)
    let qP : ℕ := P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))
    have hoddP : TauCeti.oddDegree (fun q => if odd₁ q then (1 : ZMod 2) else 0) P = qP := by
      simpa only [odd₁, qP] using oddDegree_eq_countP odd₁ P
    have hdegExplicit : TauCeti.oddDegree
        (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P = qP := by
      simpa only [odd₁, qP] using hoddP
    have cor_second_smul : ∀ (x y : H) (rest : List H) (s : ℂ),
        (cor dd 0 (x :: (s • y) :: rest)) c = s * (cor dd 0 (x :: y :: rest)) c := by
      intro x y rest s
      let xs : List H := x :: y :: rest
      have hi : 1 < xs.length := by simp [xs]
      have h := cor_set_smul dd xs ⟨1, hi⟩ s
      simpa [xs] using h
    have hgrad := gradedSign_basis N₁ b₁ d₁ hb₁ j P
    rw [bulkProdOrd_def]
    have hB : ∀ (q : Module.Dual ℂ H), (B (B.symm q)) c = q c := by
      intro q
      rw [LinearEquiv.apply_symm_apply]
    have houter : ∀ (n : ℕ) (y : H),
        B (((-1 : ℤ) ^ n) • y) c = ((-1 : ℂ) ^ n) * (B y c) := by
      intro n y
      have hcast : (((-1 : ℤ) ^ n : ℤ) : ℂ) = (-1 : ℂ) ^ n := by
        simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
      calc B (((-1 : ℤ) ^ n) • y) c
          = B (((((-1 : ℤ) ^ n : ℤ) : ℂ) • y)) c := by
              rw [Int.cast_smul_eq_zsmul]
        _ = B (((-1 : ℂ) ^ n) • y) c := by rw [hcast]
        _ = ((-1 : ℂ) ^ n) * (B y c) := by
              rw [map_smul]
              rfl
    let f : Module.Dual ℂ H →ₗ[ℚ] ℂ := (Module.Dual.eval ℂ H c).restrictScalars ℚ
    have hf : ∀ φ : Module.Dual ℂ H, f φ = φ c := fun φ => by
      simp [f, Module.Dual.eval_apply]
    have desc_eval :
        (descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
          (fun w => cor dd 0 (b₁ i ::
            gradedSign (fun k : ℕ => Odd k ∧ Odd (TauCeti.oddDegree
              (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P)) (b₁ j)
              :: w.map b₁))) c =
        descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
          (fun w => (cor dd 0 (b₁ i ::
            gradedSign (fun k : ℕ => Odd k ∧ Odd (TauCeti.oddDegree
              (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P)) (b₁ j)
              :: w.map b₁)) c) := by
      rw [← hf (descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
        (fun w => cor dd 0 (b₁ i :: gradedSign (fun k : ℕ => Odd k ∧ Odd (TauCeti.oddDegree
          (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P)) (b₁ j)
          :: w.map b₁)))]
      rw [descendantBulkCoefficient_map (f := f)]
      refine congrArg (fun e => descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P e) ?_
      funext w
      exact hf _
    rw [houter, hB, desc_eval]
    let s : ℂ := (-1 : ℂ) ^ (if decide (d₁ j % 2 = 1) then qP else 0)
    have hgrad' : gradedSign (fun k : ℕ => Odd k ∧ Odd (TauCeti.oddDegree
        (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P)) (b₁ j) =
        s • b₁ j := by
      simpa only [s, odd₁] using hgrad
    have hinner :
        descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
          (fun w => (cor dd 0 (b₁ i ::
            gradedSign (fun k : ℕ => Odd k ∧ Odd (TauCeti.oddDegree
              (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P)) (b₁ j)
              :: w.map b₁)) c) =
        s * descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
          (fun w => (cor dd 0 (b₁ i :: b₁ j :: w.map b₁)) c) := by
      rw [hgrad']
      have hsmul : ∀ w : List (Fin N₁),
          (cor dd 0 (b₁ i :: (s • b₁ j) :: w.map b₁)) c =
            s * (cor dd 0 (b₁ i :: b₁ j :: w.map b₁)) c := by
        intro w
        exact cor_second_smul (b₁ i) (b₁ j) (w.map b₁) s
      simp_rw [hsmul]
      have hcompat : ∀ (q : ℚ) (x : ℂ), q • x = (algebraMap ℚ ℂ q) • x := by
        intro q x
        simp [Algebra.smul_def]
      exact descendantBulkCoefficient_smul_of_commute
        (A := ℂ) (R := ℂ) hcompat
        (fun q => decide (d₁ q % 2 = 1)) P s
        (fun w => (cor dd 0 (b₁ i :: b₁ j :: w.map b₁)) c)
    let si : ℂ := (-1 : ℂ) ^ (if decide (d₁ i % 2 = 1) then qP else 0)
    have hsi : ((-1 : ℂ) ^ (if decide (d₁ i % 2 = 1) then
        TauCeti.oddDegree (fun q => if decide (d₁ q % 2 = 1) then (1 : ZMod 2) else 0) P else 0)) = si := by
      simp only [si, hdegExplicit]
    have hR : s = (-1 : ℂ) ^ (if decide (d₁ j % 2 = 1) then
        ((P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) : ℕ) else 0) := by
      simp [s, odd₁, qP]
    rw [hsi, ← hR]
    rw [show ((-1 : ℂ) ^ (if decide (d₁ i % 2 = 1) then
        ((P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) : ℕ) else 0)) = si by
      simp [si, qP]]
    rw [mul_assoc]
    exact congrArg (fun z => si * z) hinner
  let R := TwistSeries (bulkTwist theta A hA c0)
  let X := L × (J →₀ ℕ)
  let Cc := effectiveNumericalCurveClasses Y.structureMap
  let eps : Bool → Bool → ℕ → ℂ := fun bi bj q =>
    ((-1 : ℂ) ^ (if bi then q else 0)) * ((-1 : ℂ) ^ (if bj then q else 0))
  let crossSign : X → ℂ := fun ψ =>
    if ψ.2 ≤ m then (-1 : ℂ) ^ bulkCrossExp theta ψ.2 (m - ψ.2) else 1
  let ψfun : Cc → X → (R →ₗ[ℂ] ℂ) := fun d ψ =>
    if ψ.2 ≤ m then
      crossSign ψ • TwistSeries.coeffHom (bulkTwist theta A hA c0)
        (((l - exponent d - ψ.1, nshift)), m - ψ.2)
    else 0
  have hzero_cross : ∀ q : J →₀ ℕ, bulkCrossExp theta (0 : J →₀ ℕ) q = 0 := by
    intro q
    rw [bulkCrossExp_def]
    simp [Finsupp.sum]
  have pairs_single_even : ∀ x : X, ((bulkPairsExp theta [x] : ℕ) : ZMod 2) = 0 := by
    intro x
    have h := bulkKoszulSign_blocks_eq theta [x]
    have h1 : ((bulkKoszulSign theta ((([x]).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) :
        ℤ) : ℂ) = 1 := by
      rw [List.flatMap_singleton, bulkKoszulSign_sort_get theta x.2]
      norm_num
    rw [h1] at h
    have heven : Even (bulkPairsExp theta [x]) :=
      (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp h.symm
    exact (ZMod.natCast_eq_zero_iff_even).mpr heven
  have sign_factor : ∀ (d : Cc) (ψ φ : X) (Λ : List X), ψ.2 ≤ m →
      φ + Λ.sum = (l - exponent d - ψ.1, m - ψ.2) →
      bulkStarSignIn theta ψ φ Λ = crossSign ψ * bulkStarSignIn theta 0 φ Λ := by
    intro d ψ φ Λ hle hsum
    have hsum2 : (φ :: Λ).sum.2 = m - ψ.2 := by
      have h' : (φ :: Λ).sum = φ + Λ.sum := rfl
      rw [h', hsum]
    rw [bulkStarSignIn_def, bulkStarSignIn_def, bulkKoszulSign_blocks_eq,
      bulkKoszulSign_blocks_eq]
    unfold crossSign
    rw [if_pos hle]
    have hpw : ((bulkPairsExp theta (ψ :: φ :: Λ) : ℕ) : ZMod 2) =
        ((bulkCrossExp theta ψ.2 (m - ψ.2) + bulkPairsExp theta (φ :: Λ) : ℕ) : ZMod 2) := by
      rw [show ψ :: φ :: Λ = [ψ] ++ (φ :: Λ) by rfl, bulkPairsExp_append]
      rw [hsum2]
      simp [Nat.cast_add, pairs_single_even ψ]
      ring
    have hp0 : ((bulkPairsExp theta ((0 : X) :: φ :: Λ) : ℕ) : ZMod 2) =
        ((bulkPairsExp theta (φ :: Λ) : ℕ) : ZMod 2) := by
      have hsum0 : (([(0 : X)] : List X).sum).2 = (0 : J →₀ ℕ) := by simp
      have h1 : bulkPairsExp theta ((0 : X) :: φ :: Λ) =
          bulkPairsExp theta [(0 : X)] + bulkPairsExp theta (φ :: Λ) := by
        rw [show (0 : X) :: φ :: Λ = [(0 : X)] ++ (φ :: Λ) by rfl, bulkPairsExp_append, hsum0,
          hzero_cross, add_zero]
      rw [h1, Nat.cast_add, pairs_single_even (0 : X), zero_add]
    rw [← pow_add]
    refine bulkNegOnePow_eq_of_cast_eq ?_
    have hcast : ((bulkPairsExp theta (ψ :: φ :: Λ) : ℕ) : ZMod 2) =
        ((bulkCrossExp theta ψ.2 (m - ψ.2) +
          bulkPairsExp theta ((0 : X) :: φ :: Λ) : ℕ) : ZMod 2) := by
      rw [hpw, Nat.cast_add, Nat.cast_add, ← hp0]
    exact hcast
  have hK_of : ∀ (d : Cc) (r : ℕ),
      ∃ M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => H) ℂ,
        ∀ w : Fin r → H, M w = cor d 0 (List.ofFn w) c := by
    intro d r
    obtain ⟨Bm, hBm⟩ := hIn.2.1 d 0 r
    refine ⟨(Module.Dual.eval ℂ H c).compMultilinearMap Bm, fun w => ?_⟩
    simp [hBm w]
  -- coordinate families of `τ` and `ζ` in both bases, and their lifts
  let xb : Fin N → X → ℂ := fun i s => b.repr (τ s.1 s.2) i
  let xb' : Fin N' → X → ℂ := fun q s => b'.repr (τ s.1 s.2) q
  let ub : Fin N → X → ℂ := fun i s => b.repr (ζ s.1 s.2) i
  let ub' : Fin N' → X → ℂ := fun q s => b'.repr (ζ s.1 s.2) q
  let Xb : Fin N → R := fun i => bulkLift theta A hA c0 0 (xb i)
  let Xb' : Fin N' → R := fun q => bulkLift theta A hA c0 0 (xb' q)
  let Ub : Fin N → R := fun i => bulkLift theta A hA c0 nshift (ub i)
  let Ub' : Fin N' → R := fun q => bulkLift theta A hA c0 nshift (ub' q)
  have hpar_b : ∀ i s, xb i s ≠ 0 → (Odd (bulkOddExp theta s.2) ↔ Odd (ϑ i)) := by
    intro i s h
    exact repr_parity Y theta τ hparity b deg hb i s h
  have hpar_b' : ∀ q s, xb' q s ≠ 0 → (Odd (bulkOddExp theta s.2) ↔ Odd (ϑ' q)) := by
    intro q s h
    exact repr_parity Y theta τ hparity b' deg' hb' q s h
  have hx : ∀ i j, Xb i * Xb j = superSwapSign ϑ i j • (Xb j * Xb i) := by
    intro i j
    exact bulkLift_letters_comm theta A hA c0 ϑ xb hpar_b i j
  have hx' : ∀ i j, Xb' i * Xb' j = superSwapSign ϑ' i j • (Xb' j * Xb' i) := by
    intro i j
    exact bulkLift_letters_comm theta A hA c0 ϑ' xb' hpar_b' i j
  have hyx : ∀ q : Fin N', Xb' q = ∑ i : Fin N, C i q • Xb i := by
    intro q
    have h := bulkLift_repr_change theta A hA c0 b b' 0 (fun s : X => τ s.1 s.2) q
    simpa [Xb, Xb', xb, xb', C] using h
  have hyu : ∀ q : Fin N', Ub' q = ∑ i : Fin N, C i q • Ub i := by
    intro q
    have h := bulkLift_repr_change theta A hA c0 b b' nshift (fun s : X => ζ s.1 s.2) q
    simpa [Ub, Ub', ub, ub', C] using h
  have inner_change : ∀ (d : Cc) (ψ : X) (r : ℕ),
      (∑ i : Fin N, ∑ j : Fin N, ∑ P ∈ bulkMonomials (Fin N) r,
        eps (odd i) (odd j) (P.toMultiset.toList.countP odd) *
          (ψfun d ψ (Ub i * ((b.repr ((v ψ.1 ψ.2).coeff k) j) • (1 : R)) *
              superMonomial Xb P) *
            (descendantBulkCoefficient odd P
              (fun w => cor d 0 (b i :: b j :: w.map b) c) : ℂ))) =
      (∑ i : Fin N', ∑ j : Fin N', ∑ P ∈ bulkMonomials (Fin N') r,
        eps (odd' i) (odd' j) (P.toMultiset.toList.countP odd') *
          (ψfun d ψ (Ub' i * ((b'.repr ((v ψ.1 ψ.2).coeff k) j) • (1 : R)) *
              superMonomial Xb' P) *
            (descendantBulkCoefficient odd' P
              (fun w => cor d 0 (b' i :: b' j :: w.map b') c) : ℂ))) := by
    intro d ψ r
    have hK : ∃ M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (r + 2) => H) ℂ,
        ∀ w : Fin (r + 2) → H, M w = (fun w : List H => cor d 0 w c) (List.ofFn w) := by
      obtain ⟨M, hM⟩ := hK_of d (r + 2)
      exact ⟨M, fun w => by simpa using hM w⟩
    have hyv : ∀ q : Fin N',
        (fun j : Fin N' => (b'.repr ((v ψ.1 ψ.2).coeff k) j) • (1 : R)) q =
        ∑ i : Fin N, C i q •
          (fun j : Fin N => (b.repr ((v ψ.1 ψ.2).coeff k) j) • (1 : R)) i := by
      intro q
      change (b'.repr ((v ψ.1 ψ.2).coeff k) q) • (1 : R) =
        ∑ i : Fin N, C i q • ((b.repr ((v ψ.1 ψ.2).coeff k) i) • (1 : R))
      rw [repr_change_all ((v ψ.1 ψ.2).coeff k) q, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    exact twoInsertion_scalar_change ϑ ϑ' Xb Ub
      (fun j : Fin N => (b.repr ((v ψ.1 ψ.2).coeff k) j) • (1 : R))
      Xb' Ub'
      (fun q : Fin N' => (b'.repr ((v ψ.1 ψ.2).coeff k) q) • (1 : R))
      odd odd' hodd hodd' hx hx' C hyx hyu hyv (fun i => b i) (fun q => b' q)
      hb_change hC (ψfun d ψ) r (fun w => cor d 0 w c) hK eps
  -- support of a shifted-convolution product
  have bulkFamilyProd_shift_support : ∀ (F G : X → ℂ) (cF cG : J →₀ ℕ),
      (∀ x, (x.1, x.2 + cF) ∉ A → F x = 0) →
      (∀ x, (x.1, x.2 + cG) ∉ A → G x = 0) →
      ∀ x, (x.1, x.2 + cF + cG) ∉ A → bulkFamilyProd theta F G x = 0 := by
    intro F G cF cG hF hG x hx
    rw [bulkFamilyProd_def]
    refine (finsum_congr fun p => ?_).trans finsum_zero
    by_cases h0 : p.1 + p.2 = x
    swap
    · exact if_neg h0
    rw [if_pos h0]
    by_cases h1 : (p.1.1, p.1.2 + cF) ∈ A
    swap
    · rw [hF _ h1, mul_zero, zero_mul]
    by_cases h2 : (p.2.1, p.2.2 + cG) ∈ A
    swap
    · rw [hG _ h2, mul_zero]
    refine absurd ?_ hx
    have h3 := A.add_mem h1 h2
    have h4 : (p.1.1, p.1.2 + cF) + (p.2.1, p.2.2 + cG) = (x.1, x.2 + cF + cG) := by
      rw [← h0]
      refine Prod.ext rfl ?_
      show p.1.2 + cF + (p.2.2 + cG) = p.1.2 + p.2.2 + cF + cG
      ac_rfl
    rwa [h4] at h3
  have prodList_shift_support : ∀ (F : X → ℂ) (Fs : List (X → ℂ)) (c : J →₀ ℕ),
      (∀ x, (x.1, x.2 + c) ∉ A → F x = 0) →
      (∀ G ∈ Fs, ∀ x, x ∉ A → G x = 0) →
      ∀ s, (s.1, s.2 + c) ∉ A → bulkFamilyProdList theta (F :: Fs) s = 0 := by
    intro F Fs c hF hFs
    induction Fs with
    | nil =>
      intro s hs
      have hδ : ∀ x : X, (x.1, x.2 + (0 : J →₀ ℕ)) ∉ A →
          (fun z : X => if z = 0 then (1 : ℂ) else 0) x = 0 := by
        intro x hx
        have hx0 : x ≠ 0 := fun h0 => hx (by
          rw [h0]
          convert A.zero_mem using 1
          ext <;> simp)
        simp [hx0]
      have h := bulkFamilyProd_shift_support F (fun z : X => if z = 0 then (1 : ℂ) else 0)
        c 0 hF hδ s (by simpa using hs)
      have hnil : bulkFamilyProdList theta [F] =
          bulkFamilyProd theta F (fun z : X => if z = 0 then (1 : ℂ) else 0) := by
        rw [bulkFamilyProdList_cons, bulkFamilyProdList_nil]
      rw [hnil]
      exact h
    | cons G Gs ih =>
      intro s hs
      rw [bulkFamilyProdList_cons]
      have htail : ∀ x : X, (x.1, x.2 + (0 : J →₀ ℕ)) ∉ A →
          bulkFamilyProdList theta (G :: Gs) x = 0 := by
        intro x hx
        have hx' : x ∉ A := by simpa using hx
        exact bulkFamilyProdList_support theta A (G :: Gs)
          (fun Jfun hJ => by
            simp only [List.mem_cons] at hJ
            rcases hJ with hEq | hMem
            · rw [hEq]; exact hFs G (by simp)
            · exact hFs Jfun (List.mem_cons_of_mem G hMem)) x hx'
      have h := bulkFamilyProd_shift_support F (bulkFamilyProdList theta (G :: Gs))
        c 0 hF htail s (by simpa using hs)
      exact h
  -- expansion of the coefficient of `u * superMonomial x P`
  have coeff_lift_expand : ∀ (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H)
      (d : Cc) (ψ : X) (P : Fin N₁ →₀ ℕ) (i : Fin N₁),
      (bulkLift theta A hA c0 nshift (fun s => b₁.repr (ζ s.1 s.2) i) *
        superMonomial (fun p => bulkLift theta A hA c0 0
          (fun s => b₁.repr (τ s.1 s.2) p)) P).coeff
        ((l - exponent d - ψ.1, nshift), m - ψ.2) =
      ∑ᶠ q : X × List X,
        if q.1 + q.2.sum = (l - exponent d - ψ.1, m - ψ.2) ∧
            q.2.length = (P.toMultiset.sort (· ≤ ·)).length then
          bulkStarSignIn theta 0 q.1 q.2 * (b₁.repr (ζ q.1.1 q.1.2) i) *
            ((q.2.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
              b₁.repr (τ p.1.1 p.1.2) p.2).prod
        else 0 := by
    intro N₁ b₁ d ψ P i
    let xb₁ : Fin N₁ → X → ℂ := fun p s => b₁.repr (τ s.1 s.2) p
    let ub₁ : X → ℂ := fun s => b₁.repr (ζ s.1 s.2) i
    let sortedP := P.toMultiset.sort (· ≤ ·)
    have hxsupp : ∀ G ∈ sortedP.map xb₁, ∀ s : X, s ∉ A → G s = 0 := by
      intro G hG s hs
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hG
      show b₁.repr (τ s.1 s.2) p = 0
      rw [hτA s.1 s.2 hs, map_zero, Finsupp.zero_apply]
    have hsuppG : ∀ s : X, s ∉ A →
        bulkFamilyProdList theta (sortedP.map xb₁) s = 0 :=
      bulkFamilyProdList_support theta A (sortedP.map xb₁) hxsupp
    have husupp : ∀ s : X, (s.1, s.2 + nshift • c0) ∉ A → ub₁ s = 0 := by
      intro s hs
      show b₁.repr (ζ s.1 s.2) i = 0
      rw [hζA s.1 s.2 hs, map_zero, Finsupp.zero_apply]
    have hgood : ∀ j, Odd (theta j) → (m - ψ.2) j ≤ 1 := by
      intro j hj
      rw [Finsupp.tsub_apply]
      exact le_trans (Nat.sub_le _ _) (hm j hj)
    have hsuper : superMonomial (fun p => bulkLift theta A hA c0 0 (xb₁ p)) P =
        bulkLift theta A hA c0 0 (bulkFamilyProdList theta (sortedP.map xb₁)) := by
      rw [superMonomial_def]
      change (List.map ((fun F => bulkLift theta A hA c0 0 F) ∘ xb₁) sortedP).prod =
        bulkLift theta A hA c0 0 (bulkFamilyProdList theta (sortedP.map xb₁))
      rw [← List.map_map]
      exact bulkLift_prodList theta A hA c0 (sortedP.map xb₁) hxsupp
    have hG0 : ∀ x : X, (x.1, x.2 + 0 • c0) ∉ A →
        bulkFamilyProdList theta (sortedP.map xb₁) x = 0 := by
      intro x hx
      exact hsuppG x (by simpa using hx)
    have hprod : bulkLift theta A hA c0 nshift ub₁ *
        superMonomial (fun p => bulkLift theta A hA c0 0 (xb₁ p)) P =
        bulkLift theta A hA c0 nshift
          (bulkFamilyProdList theta (ub₁ :: sortedP.map xb₁)) := by
      rw [hsuper]
      rw [bulkLift_mul theta A hA c0 nshift 0 ub₁
        (bulkFamilyProdList theta (sortedP.map xb₁)) husupp hG0]
      rw [add_zero, bulkFamilyProdList_cons]
    have hlist_supp : ∀ s : X, (s.1, s.2 + nshift • c0) ∉ A →
        bulkFamilyProdList theta (ub₁ :: sortedP.map xb₁) s = 0 :=
      prodList_shift_support ub₁ (sortedP.map xb₁) (nshift • c0) husupp hxsupp
    have hzip_eval : ∀ (ps : List (Fin N₁)) (ys : List X),
        ((ps.map xb₁).zipWith (fun G x => G x) ys) =
          ((ys.zip ps).map fun p => xb₁ p.2 p.1) := by
      intro ps
      induction ps with
      | nil =>
        intro ys
        cases ys <;> simp
      | cons p ps ih =>
        intro ys
        cases ys with
        | nil => simp
        | cons y yr => simp [List.zipWith_cons_cons, List.zip_cons_cons, ih]
    have hexpand_q :
        bulkFamilyProdList theta (ub₁ :: sortedP.map xb₁)
          (l - exponent d - ψ.1, m - ψ.2) =
        ∑ᶠ q : X × List X,
          if q.1 + q.2.sum = (l - exponent d - ψ.1, m - ψ.2) ∧
              q.2.length = (P.toMultiset.sort (· ≤ ·)).length then
            bulkStarSignIn theta 0 q.1 q.2 * (b₁.repr (ζ q.1.1 q.1.2) i) *
              ((q.2.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
                b₁.repr (τ p.1.1 p.1.2) p.2).prod
          else 0 := by
      rw [bulkFamilyProdList_expand_head_shifted theta A hA (nshift • c0) ub₁ husupp
        (sortedP.map xb₁) hxsupp (l - exponent d - ψ.1, m - ψ.2)]
      have hreindex := finsum_eq_finsum_comp_of_support
        (φ := fun q : X × List X => q.1 :: q.2)
        (fun q1 q2 h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)
        (fun blocks : List X =>
          if blocks.length = (ub₁ :: sortedP.map xb₁).length ∧
              blocks.sum = (l - exponent d - ψ.1, m - ψ.2) then
            ((bulkKoszulSign theta ((blocks.flatMap fun x =>
              x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
              ((ub₁ :: sortedP.map xb₁).zipWith (fun G x => G x) blocks).prod
          else 0)
        (fun blocks hne => by
          by_cases hb : blocks.length = (ub₁ :: sortedP.map xb₁).length ∧
              blocks.sum = (l - exponent d - ψ.1, m - ψ.2)
          · have hlen : blocks.length = sortedP.length + 1 := by simpa using hb.1
            cases blocks with
            | nil => exfalso; exact Nat.succ_ne_zero sortedP.length hlen.symm
            | cons b0 brest => exact ⟨(b0, brest), rfl⟩
          · exact absurd (if_neg hb) hne)
      rw [hreindex]
      refine finsum_congr fun q => ?_
      by_cases hc : q.1 + q.2.sum = (l - exponent d - ψ.1, m - ψ.2) ∧
          q.2.length = sortedP.length
      · have hc' : (q.1 :: q.2).length = (ub₁ :: sortedP.map xb₁).length ∧
            (q.1 :: q.2).sum = (l - exponent d - ψ.1, m - ψ.2) := by
          constructor
          · simp only [List.length_cons, List.length_map]
            rw [hc.2]
          · simpa [List.sum_cons] using hc.1
        rw [if_pos hc', if_pos hc]
        have hsign_eq :
            ((bulkKoszulSign theta (((q.1 :: q.2).flatMap fun x =>
              x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) =
              bulkStarSignIn theta 0 q.1 q.2 := by
          rw [bulkStarSignIn_def, bulkKoszulSign_blocks_eq theta (q.1 :: q.2),
            bulkKoszulSign_blocks_eq theta ((0 : X) :: q.1 :: q.2)]
          refine bulkNegOnePow_eq_of_cast_eq ?_
          have hsum0 : (([(0 : X)] : List X).sum).2 = (0 : J →₀ ℕ) := by simp
          have hcastB : ((bulkPairsExp theta ((0 : X) :: q.1 :: q.2) : ℕ) : ZMod 2) =
              ((bulkPairsExp theta [(0 : X)] : ℕ) : ZMod 2) +
                ((bulkPairsExp theta (q.1 :: q.2) : ℕ) : ZMod 2) +
                ((bulkCrossExp theta (0 : J →₀ ℕ) (q.1 :: q.2).sum.2 : ℕ) : ZMod 2) := by
            rw [show (0 : X) :: q.1 :: q.2 = [(0 : X)] ++ (q.1 :: q.2) by rfl,
              bulkPairsExp_append, hsum0]
            push_cast
            ring
          rw [hcastB, pairs_single_even (0 : X), hzero_cross]
          simp
        rw [hsign_eq]
        simp only [List.zipWith_cons_cons, List.prod_cons, hzip_eval]
        ring
      · have hc' : ¬ ((q.1 :: q.2).length = (ub₁ :: sortedP.map xb₁).length ∧
            (q.1 :: q.2).sum = (l - exponent d - ψ.1, m - ψ.2)) := by
          intro h
          apply hc
          constructor
          · simpa [List.sum_cons] using h.2
          · have h1 := h.1
            simp only [List.length_cons, List.length_map] at h1
            omega
        rw [if_neg hc', if_neg hc]
    rw [hprod, bulkLift_coeff]
    by_cases hmem : (l - exponent d - ψ.1, (m - ψ.2) + nshift • c0) ∈ A
    · rw [if_pos ⟨rfl, by
        simpa [bulkTwist_mem_K] using hmem,
        (bulkTwist_good theta A hA c0 _).mpr hgood⟩]
      exact hexpand_q
    · rw [if_neg (fun h => hmem (by
        simpa [bulkTwist_mem_K] using h.2.1))]
      rw [← hexpand_q]
      exact (hlist_supp (l - exponent d - ψ.1, m - ψ.2) hmem).symm
  let Tdψ : Finset (Cc × X) := T.image (fun q => (q.1, q.2.1))
  let Rmax : ℕ := T.sup (fun q => q.2.2.2.length)
  let Φ : Polynomial H →+ ℂ :=
    { toFun := fun p => B (p.coeff k) c
      map_zero' := by simp
      map_add' := by
        intro p q
        simp [Polynomial.coeff_add, map_add] }
  have hΦ : ∀ p : Polynomial H, Φ p = B (p.coeff k) c := fun _ => rfl
  have hB_smul : ∀ (a : ℂ) (x : H), B (a • x) c = a * (B x c) := by
    intro a x
    rw [map_smul]
    simp [smul_eq_mul]
  have hB_sum : ∀ {M : ℕ} (a : Fin M → ℂ) (x : Fin M → H),
      B (∑ j, a j • x j) c = ∑ j, a j * (B (x j) c) := by
    let ev : Module.Dual ℂ H →ₗ[ℂ] ℂ := Module.Dual.eval ℂ H c
    have hev : ∀ φ : Module.Dual ℂ H, ev φ = φ c := fun φ => rfl
    intro M a x
    have h1 : B (∑ j, a j • x j) = ∑ j, a j • B (x j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
    rw [show B (∑ j, a j • x j) c = ev (B (∑ j, a j • x j)) from (hev _).symm, h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← hev]
  have lhs_eq_aux : ∀ (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H)
      (d₁ : Fin N₁ → ℕ) (hb₁ : ∀ i, ∃ z, b₁ i = DirectSum.of _ (d₁ i) z),
      (∀ (ψ φ : X) (Λ : List X) (P : Fin N₁ →₀ ℕ),
        (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
        ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
          b₁.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
        bulkStarFamilySign theta t d₁ ψ φ Λ P = bulkStarSignIn theta ψ φ Λ * σ ψ.2) →
      B ((bulkStarFamily (L := L) (J := J) Y theta exponent character
          b₁ d₁ B cor τ t ζ v l m).coeff k) c =
      ∑ p ∈ Tdψ, ∑ r ∈ Finset.range (Rmax + 1),
        character p.1 * σ p.2.2 *
          ∑ i : Fin N₁, ∑ j : Fin N₁, ∑ P ∈ bulkMonomials (Fin N₁) r,
            (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
                (P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1)))) *
              ((ψfun p.1 p.2
                  (bulkLift theta A hA c0 nshift (fun s => b₁.repr (ζ s.1 s.2) i) *
                    ((b₁.repr ((v p.2.1 p.2.2).coeff k) j) • (1 : R)) *
                    superMonomial (fun q => bulkLift theta A hA c0 0
                      (fun s => b₁.repr (τ s.1 s.2) q)) P)) *
                (descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
                  (fun w => cor p.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ)) := by
    intro N₁ b₁ d₁ hb₁ hsign₁
    let odd₁ : Fin N₁ → Bool := fun i => decide (d₁ i % 2 = 1)
    let ϑ₁ : Fin N₁ → ℤ := fun i => if decide (d₁ i % 2 = 1) then (1 : ℤ) else 0
    have hodd₁ : ∀ i, odd₁ i = true ↔ Odd (ϑ₁ i) := by
      intro i
      simp only [odd₁, ϑ₁]
      by_cases h : d₁ i % 2 = 1 <;> simp [h, Nat.odd_iff]
    have hpar₁ : ∀ i (s : X), b₁.repr (τ s.1 s.2) i ≠ 0 →
        (Odd (bulkOddExp theta s.2) ↔ Odd (ϑ₁ i)) := by
      intro i s h
      simpa [ϑ₁] using repr_parity Y theta τ hparity b₁ d₁ hb₁ i s h
    let xb₁ : Fin N₁ → X → ℂ := fun p s => b₁.repr (τ s.1 s.2) p
    let ub₁ : Fin N₁ → X → ℂ := fun i s => b₁.repr (ζ s.1 s.2) i
    let Xb₁ : Fin N₁ → R := fun p => bulkLift theta A hA c0 0 (xb₁ p)
    let Ub₁ : Fin N₁ → R := fun i => bulkLift theta A hA c0 nshift (ub₁ i)
    let Sfun₁ : Cc × X × X × List X × (Fin N₁ →₀ ℕ) × Fin N₁ × ℕ → Polynomial H :=
      fun s =>
        if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
            (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
          (character s.1 * bulkStarFamilySign theta t d₁ s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
            ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map fun p =>
              (b₁.repr (τ p.1.1 p.1.2)) p.2).prod *
            (b₁.repr (ζ s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
            Polynomial.monomial s.2.2.2.2.2.2
              (bulkProdOrd Y b₁ (fun t => decide (d₁ t % 2 = 1)) B cor
                (b₁ s.2.2.2.2.2.1) (decide (d₁ s.2.2.2.2.2.1 % 2 = 1))
                ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
        else 0
    have hSfun_def : bulkStarFamily (L := L) (J := J) Y theta exponent character
        b₁ d₁ B cor τ t ζ v l m = ∑ᶠ s, Sfun₁ s := by
      rw [bulkStarFamily_def]
    let Kmax : ℕ := T.sup (fun q => (v q.2.1.1 q.2.1.2).natDegree)
    let Pfin : Finset (Fin N₁ →₀ ℕ) :=
      (Finset.range (Rmax + 1)).biUnion fun r => bulkMonomials (Fin N₁) r
    let encode₁ : (Cc × X × X × List X) × ((Fin N₁ →₀ ℕ) × (Fin N₁ × ℕ)) →
        Cc × X × X × List X × (Fin N₁ →₀ ℕ) × Fin N₁ × ℕ :=
      fun r => (r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, r.2.1, r.2.2.1, r.2.2.2)
    let Sfin₁ : Finset (Cc × X × X × List X × (Fin N₁ →₀ ℕ) × Fin N₁ × ℕ) :=
      (T ×ˢ (Pfin ×ˢ (Finset.univ ×ˢ Finset.range (Kmax + 1)))).image encode₁
    have hsupp₁ : ∀ s, Sfun₁ s ≠ 0 → s ∈ Sfin₁ := by
      rintro ⟨d, ψ, φ, Λ, P, i, n⟩ hne
      have hc : (exponent d, 0) + ψ + φ + Λ.sum = (l, m) ∧
          (P.toMultiset.sort (· ≤ ·)).length = Λ.length := by
        by_contra hc
        exact hne (by dsimp only [Sfun₁]; rw [if_neg hc])
      have hterm : (character d * bulkStarFamilySign theta t d₁ ψ φ Λ P *
          ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
            (b₁.repr (τ p.1.1 p.1.2)) p.2).prod *
          (b₁.repr (ζ φ.1 φ.2)) i) •
          Polynomial.monomial n
            (bulkProdOrd Y b₁ (fun t => decide (d₁ t % 2 = 1)) B cor
              (b₁ i) (decide (d₁ i % 2 = 1))
              ((v ψ.1 ψ.2).coeff n) d P) ≠ 0 := by
        intro h0
        exact hne (by dsimp only [Sfun₁]; rw [if_pos hc]; exact h0)
      have hord : bulkProdOrd Y b₁ (fun t => decide (d₁ t % 2 = 1)) B cor
          (b₁ i) (decide (d₁ i % 2 = 1)) ((v ψ.1 ψ.2).coeff n) d P ≠ 0 := by
        intro h0
        exact hterm (by simp [h0])
      have hvψ : v ψ.1 ψ.2 ≠ 0 := by
        intro h0
        exact hord (by
          rw [h0, Polynomial.coeff_zero]
          exact bulkProdOrd_eq_zero_of_right_zero Y b₁ d₁ B cor hIn (b₁ i)
            (decide (d₁ i % 2 = 1)) d P)
      have hζφ : ζ φ.1 φ.2 ≠ 0 := by
        intro h0
        apply hterm
        simp [h0]
      have hτΛ : ∀ y ∈ Λ, τ y.1 y.2 ≠ 0 := by
        intro y hy h0
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        have hj' : j < (P.toMultiset.sort (· ≤ ·)).length := hc.2 ▸ hj
        have hmemz : (Λ[j], (P.toMultiset.sort (· ≤ ·))[j]) ∈
            Λ.zip (P.toMultiset.sort (· ≤ ·)) := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by rw [List.length_zip]; exact lt_min hj hj', List.getElem_zip⟩
        have hzero : b₁.repr (τ (Λ[j]).1 (Λ[j]).2) ((P.toMultiset.sort (· ≤ ·))[j]) = 0 := by
          rw [h0, map_zero, Finsupp.zero_apply]
        have hprod0 : ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
            (b₁.repr (τ p.1.1 p.1.2)) p.2).prod = 0 :=
          List.prod_eq_zero (List.mem_map.mpr ⟨_, hmemz, hzero⟩)
        apply hterm
        simp [hprod0]
      have hTq : (d, ψ, φ, Λ) ∈ T := hT d ψ φ Λ hvψ hζφ hτΛ hc.1
      have hPlen : P.toMultiset.toList.length = Λ.length := by
        simpa [Multiset.length_toList, Multiset.length_sort] using hc.2
      have hLlen : Λ.length ≤ Rmax := by
        exact Finset.le_sup (s := T)
          (f := fun q : Cc × X × X × List X => q.2.2.2.length) hTq
      have hPfin : P ∈ Pfin := by
        refine Finset.mem_biUnion.mpr ⟨Λ.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hLlen), ?_⟩
        exact (mem_bulkMonomials (I := Fin N₁) Λ.length P).mpr hPlen
      have hncoeff : (v ψ.1 ψ.2).coeff n ≠ 0 := by
        intro h0
        exact hord (by
          rw [h0]
          exact bulkProdOrd_eq_zero_of_right_zero Y b₁ d₁ B cor hIn (b₁ i)
            (decide (d₁ i % 2 = 1)) d P)
      have hnle : n ≤ Kmax := by
        have h1 : n ≤ (v ψ.1 ψ.2).natDegree := Polynomial.le_natDegree_of_ne_zero hncoeff
        have h2 : (v ψ.1 ψ.2).natDegree ≤ Kmax :=
          Finset.le_sup (s := T)
            (f := fun q : Cc × X × X × List X =>
              (v q.2.1.1 q.2.1.2).natDegree) hTq
        omega
      refine Finset.mem_image.mpr ⟨((d, ψ, φ, Λ), (P, (i, n))), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨hTq, Finset.mem_product.mpr ⟨hPfin,
          Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_range.mpr (Nat.lt_succ_of_le hnle)⟩⟩⟩
      · rfl
    have hfin₁ : (Function.support Sfun₁).Finite :=
      Sfin₁.finite_toSet.subset fun s hs => hsupp₁ s hs
    have henc₁ : Function.Injective encode₁ := by
      rintro ⟨⟨d, ψ, φ, Λ⟩, ⟨P, i, n⟩⟩ ⟨⟨d', ψ', φ', Λ'⟩, ⟨P', i', n'⟩⟩ hh
      simp only [encode₁, Prod.mk.injEq] at hh
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hh
      subst h1 h2 h3 h4 h5 h6 h7
      rfl
    have hsum_fin : B ((bulkStarFamily (L := L) (J := J) Y theta exponent character
          b₁ d₁ B cor τ t ζ v l m).coeff k) c =
        ∑ s ∈ Sfin₁, Φ (Sfun₁ s) := by
      rw [← hΦ (bulkStarFamily (L := L) (J := J) Y theta exponent character
        b₁ d₁ B cor τ t ζ v l m), hSfun_def, Φ.map_finsum hfin₁]
      exact finsum_eq_sum_of_support_subset (fun s => Φ (Sfun₁ s))
        (fun s hs => Finset.mem_coe.mpr (hsupp₁ s fun h0 => hs (by
          change Φ (Sfun₁ s) = 0
          rw [h0]
          exact map_zero Φ)))
    have hsum_encoded :
        ∑ s ∈ Sfin₁, Φ (Sfun₁ s) =
        ∑ q ∈ T, ∑ P ∈ Pfin, ∑ i : Fin N₁, ∑ n ∈ Finset.range (Kmax + 1),
          Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, n)) := by
      dsimp only [Sfin₁]
      rw [Finset.sum_image (s := T ×ˢ (Pfin ×ˢ (Finset.univ ×ˢ Finset.range (Kmax + 1))))
        (g := encode₁) (f := fun s => Φ (Sfun₁ s)) (fun x _ y _ hh => henc₁ hh)]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_product]
    have hn_term_zero : ∀ (q : Cc × X × X × List X) (P : Fin N₁ →₀ ℕ)
        (i : Fin N₁) (n : ℕ), n ≠ k →
        Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, n)) = 0 := by
      intro q P i n hnk
      rw [hΦ]
      dsimp only [Sfun₁]
      by_cases hc : (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
          (P.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length
      · rw [if_pos hc]
        simp [Polynomial.coeff_smul, Polynomial.coeff_monomial, hnk]
      · rw [if_neg hc]
        simp
    have h_nsum : ∀ (q : Cc × X × X × List X), q ∈ T →
        ∀ (P : Fin N₁ →₀ ℕ) (i : Fin N₁),
        ∑ n ∈ Finset.range (Kmax + 1),
            Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, n)) =
          Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, k)) := by
      intro q hq P i
      by_cases hk : k < Kmax + 1
      · have hkrange : k ∈ Finset.range (Kmax + 1) := Finset.mem_range.mpr hk
        rw [Finset.sum_eq_single k]
        · intro n hn hnk
          exact hn_term_zero q P i n hnk
        · intro hnot
          exact absurd hkrange hnot
      · have hkgt : Kmax < k := by omega
        have hk0 : ∀ n ∈ Finset.range (Kmax + 1),
            Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, n)) = 0 := by
          intro n hn
          have hnk : n ≠ k := by
            have := Finset.mem_range.mp hn
            omega
          exact hn_term_zero q P i n hnk
        rw [Finset.sum_eq_zero hk0]
        symm
        rw [hΦ]
        dsimp only [Sfun₁]
        by_cases hc : (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
            (P.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length
        · rw [if_pos hc]
          have hcoeff0 : (v q.2.1.1 q.2.1.2).coeff k = 0 := by
            by_contra hne
            have h1 : k ≤ (v q.2.1.1 q.2.1.2).natDegree :=
              Polynomial.le_natDegree_of_ne_zero hne
            have h2 : (v q.2.1.1 q.2.1.2).natDegree ≤ Kmax :=
              Finset.le_sup (s := T)
                (f := fun q : Cc × X × X × List X =>
                  (v q.2.1.1 q.2.1.2).natDegree) hq
            omega
          have hord0 : bulkProdOrd Y b₁ (fun t => decide (d₁ t % 2 = 1)) B cor
              (b₁ i) (decide (d₁ i % 2 = 1))
              ((v q.2.1.1 q.2.1.2).coeff k) q.1 P = 0 := by
            rw [hcoeff0]
            exact bulkProdOrd_eq_zero_of_right_zero Y b₁ d₁ B cor hIn
              (b₁ i) (decide (d₁ i % 2 = 1)) q.1 P
          simp [hord0]
        · rw [if_neg hc]
          simp
    have hsum_n :
        ∑ q ∈ T, ∑ P ∈ Pfin, ∑ i : Fin N₁, ∑ n ∈ Finset.range (Kmax + 1),
            Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, n)) =
        ∑ q ∈ T, ∑ P ∈ Pfin, ∑ i : Fin N₁,
            Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, k)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      refine Finset.sum_congr rfl fun P _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact h_nsum q hq P i
    have hdisj : (↑(Finset.range (Rmax + 1)) : Set ℕ).PairwiseDisjoint
        (fun r => bulkMonomials (Fin N₁) r) := by
      intro r hr r' hr' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro P hP hP'
      have h1 := (mem_bulkMonomials (I := Fin N₁) r P).mp hP
      have h2 := (mem_bulkMonomials (I := Fin N₁) r' P).mp hP'
      exact hne (h1.symm.trans h2)
    have hsum_P :
        ∑ q ∈ T, ∑ P ∈ Pfin, ∑ i : Fin N₁,
            Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, k)) =
        ∑ q ∈ T, ∑ r ∈ Finset.range (Rmax + 1),
          ∑ P ∈ bulkMonomials (Fin N₁) r, ∑ i : Fin N₁,
            Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, k)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [Pfin]
      rw [Finset.sum_biUnion hdisj]
    have hsum_r :
        ∑ q ∈ T, ∑ r ∈ Finset.range (Rmax + 1),
          ∑ P ∈ bulkMonomials (Fin N₁) r, ∑ i : Fin N₁,
            Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, k)) =
        ∑ q ∈ T, ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length, ∑ i : Fin N₁,
            Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, k)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hLlen : q.2.2.2.length ≤ Rmax :=
        Finset.le_sup (s := T)
          (f := fun q : Cc × X × X × List X => q.2.2.2.length) hq
      have hmem_r : q.2.2.2.length ∈ Finset.range (Rmax + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single q.2.2.2.length]
      · intro r hr hne
        refine Finset.sum_eq_zero fun P hP => ?_
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hΦ]
        dsimp only [Sfun₁]
        have hc' : ¬ ((exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
            (P.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length) := by
          rintro ⟨-, hlen⟩
          have hP_len : P.toMultiset.toList.length = r :=
            (mem_bulkMonomials (I := Fin N₁) r P).mp hP
          have hsort_len : (P.toMultiset.sort (· ≤ ·)).length = P.toMultiset.toList.length := by
            rw [Multiset.length_sort, Multiset.length_toList]
          omega
        rw [if_neg hc']
        simp
      · intro hnot
        exact absurd hmem_r hnot
    let Tstar : (Cc × X × X × List X) → (Fin N₁ →₀ ℕ) → Fin N₁ → Fin N₁ → ℂ :=
      fun q P i j =>
        character q.1 * bulkStarSignIn theta q.2.1 q.2.2.1 q.2.2.2 * σ q.2.1.2 *
          ((q.2.2.2.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
            (b₁.repr (τ p.1.1 p.1.2)) p.2).prod *
          (b₁.repr (ζ q.2.2.1.1 q.2.2.1.2)) i *
          (b₁.repr ((v q.2.1.1 q.2.1.2).coeff k) j) *
          (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
            (P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1))) *
            (descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
              (fun w => cor q.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))
    have hΦ_term : ∀ (q : Cc × X × X × List X), q ∈ T →
        ∀ (P : Fin N₁ →₀ ℕ), P ∈ bulkMonomials (Fin N₁) q.2.2.2.length →
        ∀ i : Fin N₁,
        Φ (Sfun₁ (q.1, q.2.1, q.2.2.1, q.2.2.2, P, i, k)) =
        if (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) then
          ∑ j : Fin N₁, Tstar q P i j
        else 0 := by
      intro q hq P hP i
      have hlenP : (P.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length := by
        have h := (mem_bulkMonomials (I := Fin N₁) q.2.2.2.length P).mp hP
        rw [show (P.toMultiset.sort (· ≤ ·)).length = P.toMultiset.toList.length by
          rw [Multiset.length_sort, Multiset.length_toList], h]
      rw [hΦ]
      dsimp only [Sfun₁]
      by_cases heq : (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m)
      · have hc : (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
            (P.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length := ⟨heq, hlenP⟩
        rw [if_pos hc, if_pos heq]
        rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_eq_same]
        rw [hB_smul]
        rw [bulkProdOrd_right_sum Y B cor hIn b₁ (fun t => decide (d₁ t % 2 = 1))
          (b₁ i) (decide (d₁ i % 2 = 1))
          ((v q.2.1.1 q.2.1.2).coeff k) q.1 P, hB_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hscalar_eq :
            character q.1 * bulkStarFamilySign theta t d₁ q.2.1 q.2.2.1 q.2.2.2 P *
              ((q.2.2.2.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
                (b₁.repr (τ p.1.1 p.1.2)) p.2).prod *
              (b₁.repr (ζ q.2.2.1.1 q.2.2.1.2)) i =
            character q.1 * (bulkStarSignIn theta q.2.1 q.2.2.1 q.2.2.2 * σ q.2.1.2) *
              ((q.2.2.2.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
                (b₁.repr (τ p.1.1 p.1.2)) p.2).prod *
              (b₁.repr (ζ q.2.2.1.1 q.2.2.1.2)) i := by
          by_cases hp : ((q.2.2.2.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
              (b₁.repr (τ p.1.1 p.1.2)) p.2).prod = 0
          · simp [hp]
          · rw [hsign₁ q.2.1 q.2.2.1 q.2.2.2 P hlenP hp]
        rw [bulkProdOrd_pairing N₁ b₁ d₁ hb₁ i j q.1 P, hscalar_eq]
        dsimp only [Tstar, eps]
        ring
      · have hc : ¬ ((exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
            (P.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length) := fun h => heq h.1
        rw [if_neg hc, if_neg heq]
        simp
    have hLHS :
        B ((bulkStarFamily (L := L) (J := J) Y theta exponent character
          b₁ d₁ B cor τ t ζ v l m).coeff k) c =
        ∑ q ∈ T, ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length, ∑ i : Fin N₁,
          if (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) then
            ∑ j : Fin N₁, Tstar q P i j
          else 0 := by
      rw [hsum_fin, hsum_encoded, hsum_n, hsum_P, hsum_r]
      refine Finset.sum_congr rfl fun q hq => ?_
      refine Finset.sum_congr rfl fun P hP => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hΦ_term q hq P hP i
    have hψfun_eval : ∀ (d : Cc) (ψ : X) (P : Fin N₁ →₀ ℕ) (i j : Fin N₁),
        ψfun d ψ (Ub₁ i * ((b₁.repr ((v ψ.1 ψ.2).coeff k) j) • (1 : R)) *
          superMonomial Xb₁ P) =
        if ψ.2 ≤ m then
          crossSign ψ * (b₁.repr ((v ψ.1 ψ.2).coeff k) j) *
            (∑ᶠ q : X × List X,
              if q.1 + q.2.sum = (l - exponent d - ψ.1, m - ψ.2) ∧
                  q.2.length = (P.toMultiset.sort (· ≤ ·)).length then
                bulkStarSignIn theta 0 q.1 q.2 * (b₁.repr (ζ q.1.1 q.1.2) i) *
                  ((q.2.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
                    b₁.repr (τ p.1.1 p.1.2) p.2).prod
              else 0)
        else 0 := by
      intro d ψ P i j
      by_cases hle : ψ.2 ≤ m
      · rw [if_pos hle]
        have hsmul_mul : ∀ (c : ℂ) (x y : R),
            x * (c • (1 : R)) * y = c • (x * y) := by
          intro c x y
          calc x * (c • (1 : R)) * y
              = (x * (c • (1 : R))) * y := rfl
            _ = (c • (x * 1)) * y := by rw [Algebra.mul_smul_comm c x 1]
            _ = (c • x) * y := by rw [mul_one]
            _ = c • (x * y) := Algebra.smul_mul_assoc c x y
        have harg : Ub₁ i * ((b₁.repr ((v ψ.1 ψ.2).coeff k) j) • (1 : R)) *
            superMonomial Xb₁ P =
            (b₁.repr ((v ψ.1 ψ.2).coeff k) j) • (Ub₁ i * superMonomial Xb₁ P) :=
          hsmul_mul _ _ _
        rw [harg, map_smul]
        dsimp only [ψfun]
        rw [if_pos hle]
        simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        have hcoeff :
            (TwistSeries.coeffHom (bulkTwist theta A hA c0)
              ((l - exponent d - ψ.1, nshift), m - ψ.2))
              (Ub₁ i * superMonomial Xb₁ P) =
            (Ub₁ i * superMonomial Xb₁ P).coeff
              ((l - exponent d - ψ.1, nshift), m - ψ.2) :=
          TwistSeries.coeffHom_apply _ _
        rw [hcoeff]
        dsimp only [Ub₁, Xb₁, ub₁, xb₁]
        rw [coeff_lift_expand N₁ b₁ d ψ P i]
        ring
      · rw [if_neg hle]
        dsimp only [ψfun]
        rw [if_neg hle]
        simp
    let coeffTerm : (Cc × X) → (X × List X) → (Fin N₁ →₀ ℕ) → Fin N₁ → ℂ :=
      fun p q P i =>
        if q.1 + q.2.sum = (l - exponent p.1 - p.2.1, m - p.2.2) ∧
            q.2.length = (P.toMultiset.sort (· ≤ ·)).length then
          bulkStarSignIn theta 0 q.1 q.2 * (b₁.repr (ζ q.1.1 q.1.2) i) *
            ((q.2.zip (P.toMultiset.sort (· ≤ ·))).map fun z =>
              b₁.repr (τ z.1.1 z.1.2) z.2).prod
        else 0
    have hle_of_mem : ∀ p ∈ Tdψ, p.2.2 ≤ m := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      simpa using hTle q hq
    have hv_of_mem : ∀ p ∈ Tdψ, v p.2.1 p.2.2 ≠ 0 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      simpa using hTv q hq
    have hback : ∀ (p : Cc × X), p.2.2 ≤ m →
        (exponent p.1, 0) + p.2 + (l - exponent p.1 - p.2.1, m - p.2.2) = (l, m) := by
      intro p hle
      refine Prod.ext ?_ ?_
      · show exponent p.1 + p.2.1 + (l - exponent p.1 - p.2.1) = l
        abel
      · change ((exponent p.1, 0) + p.2 +
            (l - exponent p.1 - p.2.1, m - p.2.2)).2 = m
        rw [Prod.snd_add, Prod.snd_add]
        dsimp only
        rw [zero_add]
        ext j
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        have hlej : p.2.2 j ≤ m j := by
          by_cases hj : j ∈ p.2.2.support
          · exact (Finsupp.le_iff p.2.2 m).mp hle j hj
          · have h0 : p.2.2 j = 0 := by
              by_contra h
              exact hj (Finsupp.mem_support_iff.mpr h)
            omega
        omega
    let qpairMap : (Cc × X × X × List X) → X × List X := fun q => (q.2.2.1, q.2.2.2)
    let Qfin : (Cc × X) → ℕ → Finset (X × List X) := fun p r =>
      (T.filter fun q => q.1 = p.1 ∧ q.2.1 = p.2 ∧ q.2.2.2.length = r).image qpairMap
    have hQfin_support : ∀ (p : Cc × X), p ∈ Tdψ →
        ∀ (r : ℕ) (P : Fin N₁ →₀ ℕ) (i : Fin N₁),
        P ∈ bulkMonomials (Fin N₁) r →
        (∑ᶠ q : X × List X, coeffTerm p q P i) =
        ∑ q ∈ Qfin p r, coeffTerm p q P i := by
      intro p hp r P i hP
      refine finsum_eq_sum_of_support_subset (coeffTerm p · P i) ?_
      rintro q hq
      have hcnd : q.1 + q.2.sum = (l - exponent p.1 - p.2.1, m - p.2.2) ∧
          q.2.length = (P.toMultiset.sort (· ≤ ·)).length := by
        by_contra hc
        exact hq (by dsimp only [coeffTerm]; rw [if_neg hc])
      have hval : bulkStarSignIn theta 0 q.1 q.2 * (b₁.repr (ζ q.1.1 q.1.2) i) *
          ((q.2.zip (P.toMultiset.sort (· ≤ ·))).map fun z =>
            b₁.repr (τ z.1.1 z.1.2) z.2).prod ≠ 0 := by
        intro h0
        exact hq (by dsimp only [coeffTerm]; rw [if_pos hcnd]; exact h0)
      have hreprζ : b₁.repr (ζ q.1.1 q.1.2) i ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hval)
      have hζ : ζ q.1.1 q.1.2 ≠ 0 := fun h0 =>
        hreprζ (by rw [h0, map_zero, Finsupp.zero_apply])
      have hprod : ((q.2.zip (P.toMultiset.sort (· ≤ ·))).map fun z =>
          b₁.repr (τ z.1.1 z.1.2) z.2).prod ≠ 0 := right_ne_zero_of_mul hval
      have hτ : ∀ y ∈ q.2, τ y.1 y.2 ≠ 0 := by
        intro y hy h0
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        have hj' : j < (P.toMultiset.sort (· ≤ ·)).length := hcnd.2 ▸ hj
        have hmemz : (q.2[j], (P.toMultiset.sort (· ≤ ·))[j]) ∈
            q.2.zip (P.toMultiset.sort (· ≤ ·)) := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by rw [List.length_zip]; exact lt_min hj hj', List.getElem_zip⟩
        have hzero : b₁.repr (τ (q.2[j]).1 (q.2[j]).2) ((P.toMultiset.sort (· ≤ ·))[j]) = 0 := by
          rw [h0, map_zero, Finsupp.zero_apply]
        exact hprod (List.prod_eq_zero (List.mem_map.mpr ⟨_, hmemz, hzero⟩))
      have hle := hle_of_mem p hp
      have hv := hv_of_mem p hp
      have heq : (exponent p.1, 0) + p.2 + q.1 + q.2.sum = (l, m) := by
        have h := hback p hle
        rw [← hcnd.1] at h
        simpa [add_assoc] using h
      have hqT : (p.1, p.2, q.1, q.2) ∈ T := hT p.1 p.2 q.1 q.2 hv hζ hτ heq
      have hlenP : (P.toMultiset.sort (· ≤ ·)).length = r := by
        have h := (mem_bulkMonomials (I := Fin N₁) r P).mp hP
        rw [show (P.toMultiset.sort (· ≤ ·)).length = P.toMultiset.toList.length by
          rw [Multiset.length_sort, Multiset.length_toList], h]
      have hΛlen : q.2.length = r := hcnd.2.trans hlenP
      refine Finset.mem_image.mpr ⟨(p.1, p.2, q.1, q.2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hqT, ?_⟩
        exact ⟨rfl, rfl, hΛlen⟩
      · rfl
    let Common : ℂ :=
      ∑ q ∈ T, ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length, ∑ i : Fin N₁,
        if (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) then
          ∑ j : Fin N₁, Tstar q P i j
        else 0
    have hLHS_common :
        B ((bulkStarFamily (L := L) (J := J) Y theta exponent character
          b₁ d₁ B cor τ t ζ v l m).coeff k) c = Common := by
      simpa only [Common] using hLHS
    let RHS0 : ℂ :=
      ∑ p ∈ Tdψ, ∑ r ∈ Finset.range (Rmax + 1),
        character p.1 * σ p.2.2 *
          ∑ i : Fin N₁, ∑ j : Fin N₁, ∑ P ∈ bulkMonomials (Fin N₁) r,
            (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
                (P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1)))) *
              ((ψfun p.1 p.2
                  (bulkLift theta A hA c0 nshift (fun s => b₁.repr (ζ s.1 s.2) i) *
                    ((b₁.repr ((v p.2.1 p.2.2).coeff k) j) • (1 : R)) *
                    superMonomial (fun q => bulkLift theta A hA c0 0
                      (fun s => b₁.repr (τ s.1 s.2) q)) P)) *
                (descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
                  (fun w => cor p.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))
    let RHS_triple : ℂ :=
      ∑ p ∈ Tdψ, ∑ r ∈ Finset.range (Rmax + 1),
        character p.1 * σ p.2.2 *
          ∑ i : Fin N₁, ∑ j : Fin N₁, ∑ P ∈ bulkMonomials (Fin N₁) r,
            (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
                (P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1)))) *
              ((crossSign p.2 *
                  (b₁.repr ((v p.2.1 p.2.2).coeff k) j) *
                  (∑ q ∈ Qfin p r, coeffTerm p q P i)) *
                (descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
                  (fun w => cor p.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))
    have hRHS0_triple : RHS0 = RHS_triple := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
      refine congrArg (fun z => character p.1 * σ p.2.2 * z) ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun P hP => ?_
      rw [hψfun_eval p.1 p.2 P i j, if_pos (hle_of_mem p hp),
        hQfin_support p hp r P i hP]
    let RHS_Q : ℂ :=
      ∑ p ∈ Tdψ, ∑ r ∈ Finset.range (Rmax + 1),
        character p.1 * σ p.2.2 *
          ∑ q ∈ Qfin p r, ∑ i : Fin N₁, ∑ j : Fin N₁,
            ∑ P ∈ bulkMonomials (Fin N₁) r,
              (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
                  (P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1)))) *
                ((crossSign p.2 * (b₁.repr ((v p.2.1 p.2.2).coeff k) j) *
                    coeffTerm p q P i) *
                  (descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
                    (fun w => cor p.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))
    have hRHS_triple_Q : RHS_triple = RHS_Q := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
      refine congrArg (fun z => character p.1 * σ p.2.2 * z) ?_
      let G : Fin N₁ → Fin N₁ → (Fin N₁ →₀ ℕ) → (X × List X) → ℂ := fun i j P q =>
        (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
            (P.toMultiset.toList.countP (fun z => decide (d₁ z % 2 = 1)))) *
          ((crossSign p.2 * (b₁.repr ((v p.2.1 p.2.2).coeff k) j) *
              coeffTerm p q P i) *
            (descendantBulkCoefficient (fun z => decide (d₁ z % 2 = 1)) P
              (fun w => cor p.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))
      have hdist : ∀ (a b d : ℂ) (S : Finset (X × List X)) (f : X × List X → ℂ),
          a * ((b * (∑ q ∈ S, f q)) * d) = ∑ q ∈ S, a * ((b * f q) * d) := by
        intro a b d S f
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      have hstep :
          (∑ i : Fin N₁, ∑ j : Fin N₁, ∑ P ∈ bulkMonomials (Fin N₁) r,
            (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
                (P.toMultiset.toList.countP (fun q => decide (d₁ q % 2 = 1)))) *
              ((crossSign p.2 * (b₁.repr ((v p.2.1 p.2.2).coeff k) j) *
                  (∑ q ∈ Qfin p r, coeffTerm p q P i)) *
                (descendantBulkCoefficient (fun q => decide (d₁ q % 2 = 1)) P
                  (fun w => cor p.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))) =
          ∑ i : Fin N₁, ∑ j : Fin N₁, ∑ P ∈ bulkMonomials (Fin N₁) r,
            ∑ q ∈ Qfin p r, G i j P q := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun P _ => ?_
        exact hdist _ _ _ (Qfin p r) (fun q => coeffTerm p q P i)
      have hswap :
          (∑ i : Fin N₁, ∑ j : Fin N₁, ∑ P ∈ bulkMonomials (Fin N₁) r,
            ∑ q ∈ Qfin p r, G i j P q) =
          ∑ q ∈ Qfin p r, ∑ i : Fin N₁, ∑ j : Fin N₁,
            ∑ P ∈ bulkMonomials (Fin N₁) r, G i j P q := by
        calc
          (∑ i, ∑ j, ∑ P ∈ bulkMonomials (Fin N₁) r, ∑ q ∈ Qfin p r, G i j P q)
              = ∑ i, ∑ j, ∑ q ∈ Qfin p r,
                  ∑ P ∈ bulkMonomials (Fin N₁) r, G i j P q := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
          _ = ∑ i, ∑ q ∈ Qfin p r, ∑ j : Fin N₁,
                ∑ P ∈ bulkMonomials (Fin N₁) r, G i j P q := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
          _ = ∑ q ∈ Qfin p r, ∑ i : Fin N₁, ∑ j : Fin N₁,
                ∑ P ∈ bulkMonomials (Fin N₁) r, G i j P q := by
                rw [Finset.sum_comm]
      exact hstep.trans hswap
    let Gpair : (Cc × X) → ℕ → (X × List X) → ℂ := fun p r q =>
      ∑ i : Fin N₁, ∑ j : Fin N₁, ∑ P ∈ bulkMonomials (Fin N₁) r,
        (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
            (P.toMultiset.toList.countP (fun z => decide (d₁ z % 2 = 1)))) *
          ((crossSign p.2 * (b₁.repr ((v p.2.1 p.2.2).coeff k) j) *
              coeffTerm p q P i) *
            (descendantBulkCoefficient (fun z => decide (d₁ z % 2 = 1)) P
              (fun w => cor p.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))
    let InnerG : (Cc × X × X × List X) → ℂ := fun q =>
      Gpair (q.1, q.2.1) q.2.2.2.length (q.2.2.1, q.2.2.2)
    let RHS_T : ℂ := ∑ q ∈ T, character q.1 * σ q.2.1.2 * InnerG q
    have hRHS_Q_T : RHS_Q = RHS_T := by
      have hproj : ∀ q ∈ T, (q.1, q.2.1) ∈ Tdψ := by
        intro q hq
        exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
      have hQfin_image : ∀ (p : Cc × X), p ∈ Tdψ → ∀ r : ℕ,
          (∑ q ∈ Qfin p r, Gpair p r q) =
          ∑ q ∈ T.filter (fun q => q.1 = p.1 ∧ q.2.1 = p.2 ∧ q.2.2.2.length = r),
            InnerG q := by
        intro p hp r
        let s := T.filter (fun q => q.1 = p.1 ∧ q.2.1 = p.2 ∧ q.2.2.2.length = r)
        have hinj : Set.InjOn qpairMap ↑s := by
          intro q1 h1 q2 h2 hh
          have h1c := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
          have h2c := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
          simp only [qpairMap, Prod.mk.injEq] at hh
          exact Prod.ext (h1c.1.trans h2c.1.symm)
            (Prod.ext (h1c.2.1.trans h2c.2.1.symm) (Prod.ext hh.1 hh.2))
        have himg : Qfin p r = s.image qpairMap := rfl
        rw [himg, Finset.sum_image (f := Gpair p r) (g := qpairMap) hinj]
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_filter.mp hq with ⟨-, h1, h2, hlen⟩
        dsimp only [InnerG, Gpair]
        rw [h1, h2, hlen]
      have hinner : ∀ (p : Cc × X), p ∈ Tdψ →
          (∑ r ∈ Finset.range (Rmax + 1), ∑ q ∈ Qfin p r, Gpair p r q) =
          ∑ q ∈ T.filter (fun q => (q.1, q.2.1) = p), InnerG q := by
        intro p hp
        have hmap : ∀ q ∈ T.filter (fun q => (q.1, q.2.1) = p),
            q.2.2.2.length ∈ Finset.range (Rmax + 1) := by
          intro q hq
          have hqT := (Finset.mem_filter.mp hq).1
          refine Finset.mem_range.mpr ?_
          have hle := Finset.le_sup (s := T)
            (f := fun q : Cc × X × X × List X => q.2.2.2.length) hqT
          dsimp only [Rmax]
          exact Nat.lt_succ_of_le hle
        have hfib := Finset.sum_fiberwise_of_maps_to hmap
          (fun q => InnerG q)
        rw [← hfib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hfilter_eq :
            (T.filter (fun q => (q.1, q.2.1) = p)).filter (fun q => q.2.2.2.length = r) =
            T.filter (fun q => q.1 = p.1 ∧ q.2.1 = p.2 ∧ q.2.2.2.length = r) := by
          ext q
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hq, hpair⟩, hlen⟩
            exact ⟨hq, congrArg Prod.fst hpair, congrArg Prod.snd hpair, hlen⟩
          · rintro ⟨hq, h1, h2, hlen⟩
            exact ⟨⟨hq, Prod.ext h1 h2⟩, hlen⟩
        rw [hfilter_eq]
        exact hQfin_image p hp r
      calc RHS_Q
          = ∑ p ∈ Tdψ, character p.1 * σ p.2.2 *
              ∑ q ∈ T.filter (fun q => (q.1, q.2.1) = p), InnerG q := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [← Finset.mul_sum]
            exact congrArg (fun z => character p.1 * σ p.2.2 * z) (hinner p hp)
        _ = ∑ p ∈ Tdψ, ∑ q ∈ T.filter (fun q => (q.1, q.2.1) = p),
              character q.1 * σ q.2.1.2 * InnerG q := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqp : (q.1, q.2.1) = p := (Finset.mem_filter.mp hq).2
            rw [← hqp]
        _ = RHS_T := by
            simpa only [RHS_T] using Finset.sum_fiberwise_of_maps_to hproj
              (fun q => character q.1 * σ q.2.1.2 * InnerG q)
    have hRHS_T_common : RHS_T = Common := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hle := hTle q hq
      have hcond_iff :
          (q.2.2.1 + q.2.2.2.sum = (l - exponent q.1 - q.2.1.1, m - q.2.1.2)) ↔
          ((exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m)) := by
        constructor
        · intro h
          have hb := hback (q.1, q.2.1) hle
          rw [← h] at hb
          simpa [add_assoc] using hb
        · intro h
          refine Prod.ext ?_ ?_
          · have h1 := congrArg (fun z : X => z.1) h
            simp only [Prod.fst_add, Prod.fst_zero, zero_add] at h1
            simp only [Prod.fst_add]
            rw [← h1]
            abel
          · ext j
            have h2 := congrArg (fun z : X => z.2 j) h
            simp only [Prod.fst_zero, Prod.snd_zero, Finsupp.add_apply, Finsupp.zero_apply,
              zero_add, Prod.snd_add] at h2
            simp only [Prod.snd_add, Finsupp.add_apply, Finsupp.tsub_apply]
            have hlej : q.2.1.2 j ≤ m j := by
              by_cases hj : j ∈ q.2.1.2.support
              · exact (Finsupp.le_iff q.2.1.2 m).mp hle j hj
              · have h0 : q.2.1.2 j = 0 := by
                  by_contra hh
                  exact hj (Finsupp.mem_support_iff.mpr hh)
                omega
            omega
      have hterm : ∀ (P : Fin N₁ →₀ ℕ), P ∈ bulkMonomials (Fin N₁) q.2.2.2.length →
          ∀ i j : Fin N₁,
          character q.1 * σ q.2.1.2 *
            ((eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
                (P.toMultiset.toList.countP (fun z => decide (d₁ z % 2 = 1)))) *
              ((crossSign q.2.1 * (b₁.repr ((v q.2.1.1 q.2.1.2).coeff k) j) *
                  coeffTerm (q.1, q.2.1) (q.2.2.1, q.2.2.2) P i) *
                (descendantBulkCoefficient (fun z => decide (d₁ z % 2 = 1)) P
                  (fun w => cor q.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))) =
          if (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) then
            Tstar q P i j else 0 := by
        intro P hP i j
        have hP_len : P.toMultiset.toList.length = q.2.2.2.length :=
          (mem_bulkMonomials (I := Fin N₁) q.2.2.2.length P).mp hP
        have hlenP : (P.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length := by
          rw [show (P.toMultiset.sort (· ≤ ·)).length = P.toMultiset.toList.length by
            rw [Multiset.length_sort, Multiset.length_toList], hP_len]
        by_cases hsum : q.2.2.1 + q.2.2.2.sum = (l - exponent q.1 - q.2.1.1, m - q.2.1.2)
        · rw [if_pos (hcond_iff.mp hsum)]
          have hcoeff : coeffTerm (q.1, q.2.1) (q.2.2.1, q.2.2.2) P i =
              bulkStarSignIn theta 0 q.2.2.1 q.2.2.2 *
                (b₁.repr (ζ q.2.2.1.1 q.2.2.1.2) i) *
                ((q.2.2.2.zip (P.toMultiset.sort (· ≤ ·))).map fun z =>
                  b₁.repr (τ z.1.1 z.1.2) z.2).prod := by
            dsimp only [coeffTerm]
            rw [if_pos ⟨hsum, hlenP.symm⟩]
          rw [hcoeff]
          have hsign := sign_factor q.1 q.2.1 q.2.2.1 q.2.2.2 hle hsum
          dsimp only [Tstar, eps]
          rw [hsign]
          ring
        · rw [if_neg (fun h => hsum (hcond_iff.mpr h))]
          have hcoeff : coeffTerm (q.1, q.2.1) (q.2.2.1, q.2.2.2) P i = 0 := by
            dsimp only [coeffTerm]
            exact if_neg (fun h => hsum h.1)
          rw [hcoeff]
          ring
      have hInner_comm : InnerG q =
          ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length, ∑ i : Fin N₁, ∑ j : Fin N₁,
            (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
                (P.toMultiset.toList.countP (fun z => decide (d₁ z % 2 = 1)))) *
              ((crossSign q.2.1 * (b₁.repr ((v q.2.1.1 q.2.1.2).coeff k) j) *
                  coeffTerm (q.1, q.2.1) (q.2.2.1, q.2.2.2) P i) *
                (descendantBulkCoefficient (fun z => decide (d₁ z % 2 = 1)) P
                  (fun w => cor q.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ)) := by
        dsimp only [InnerG, Gpair]
        let term : Fin N₁ → Fin N₁ → (Fin N₁ →₀ ℕ) → ℂ := fun i j P =>
          (eps (decide (d₁ i % 2 = 1)) (decide (d₁ j % 2 = 1))
              (P.toMultiset.toList.countP (fun z => decide (d₁ z % 2 = 1)))) *
            ((crossSign q.2.1 * (b₁.repr ((v q.2.1.1 q.2.1.2).coeff k) j) *
                coeffTerm (q.1, q.2.1) (q.2.2.1, q.2.2.2) P i) *
              (descendantBulkCoefficient (fun z => decide (d₁ z % 2 = 1)) P
                (fun w => cor q.1 0 (b₁ i :: b₁ j :: w.map b₁) c) : ℂ))
        change (∑ i : Fin N₁, ∑ j : Fin N₁,
          ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length, term i j P) =
          ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length,
            ∑ i : Fin N₁, ∑ j : Fin N₁, term i j P
        calc
          (∑ i, ∑ j, ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length, term i j P) =
              ∑ i, ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length, ∑ j, term i j P := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
          _ = ∑ P ∈ bulkMonomials (Fin N₁) q.2.2.2.length, ∑ i, ∑ j, term i j P := by
                rw [Finset.sum_comm]
      rw [hInner_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      by_cases heq : (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m)
      · rw [if_pos heq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hterm P hP i j, if_pos heq]
      · rw [if_neg heq]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hterm P hP i j, if_neg heq]
    simpa only [RHS0] using hLHS_common.trans (hRHS_T_common.symm.trans (hRHS_Q_T.symm.trans
      (hRHS_triple_Q.symm.trans hRHS0_triple.symm)))
  have hb_eq := lhs_eq_aux N b deg hb hsign
  have hb'_eq := lhs_eq_aux N' b' deg' hb' hsign'
  rw [hb_eq, hb'_eq]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  congr 1
  simpa only [Ub, Xb, Ub', Xb', odd, odd'] using inner_change p.1 p.2 r

end HodgeAtoms
