module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_basis_independent

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- Group a finite star expansion by the input block and then expand that
input in any basis, retaining its crossing and letter signs. -/
theorem slice_star_group
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (t : ℤ) (σ : (J →₀ ℕ) → ℂ) (hσ : σ 0 = 1)
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (l : L) (m : J →₀ ℕ) (k : ℕ)
    (hsign : ∀ (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) (P : Fin N →₀ ℕ),
      (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
      ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => b.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
      bulkStarFamilySign theta t deg ψ φ Λ P = bulkStarSignIn theta ψ φ Λ * σ ψ.2)
    (T : Finset (effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
      (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ))))
    (hTle : ∀ q ∈ T, q.2.1.2 ≤ m)
    (hTv : ∀ q ∈ T, v q.2.1.1 q.2.1.2 ≠ 0)
    (hT : ∀ (d : effectiveNumericalCurveClasses Y.structureMap)
      (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))),
      v ψ.1 ψ.2 ≠ 0 → ζ φ.1 φ.2 ≠ 0 →
      (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) →
      (exponent d, 0) + ψ + φ + Λ.sum = (l, m) →
      (d, ψ, φ, Λ) ∈ T)
    {I : Type} [Fintype I]
    (β : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    let unit (i : I) (x : L) (u : J →₀ ℕ) :=
      if x = 0 ∧ u = 0 then Polynomial.C (β i) else 0
    let term (s : L × (J →₀ ℕ)) := if s.2 ≤ m then
      ((-1 : ℂ) ^ bulkCrossExp theta s.2 (m - s.2) * σ s.2) •
        ∑ i, β.repr ((v s.1 s.2).coeff k) i •
          (bulkStarFamily Y theta exponent character b deg B cor τ t ζ (unit i)
            (l - s.1) (m - s.2)).coeff 0 else 0
    Function.HasFiniteSupport term ∧
      (bulkStarFamily Y theta exponent character b deg B cor τ t ζ v l m).coeff k =
        ∑ᶠ s, term s := by
  intro unit term
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let X := L × (J →₀ ℕ)
  let Cc := effectiveNumericalCurveClasses Y.structureMap
  let Q := Cc × X × X × List X
  let Rmax : ℕ := T.sup (fun q => q.2.2.2.length)
  let Pfin : Finset (Fin N →₀ ℕ) :=
    (Finset.range (Rmax + 1)).biUnion fun r => bulkMonomials (Fin N) r
  let odd := fun i => decide (deg i % 2 = 1)
  let prod (d : Cc) (P : Fin N →₀ ℕ) (i : Fin N) (y : H) :=
    bulkProdOrd Y b odd B cor (b i) (odd i) y d P
  let bg (Λ : List X) (P : Fin N →₀ ℕ) :=
    ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => b.repr (τ p.1.1 p.1.2) p.2).prod
  let summand (l : L) (m : J →₀ ℕ) (q : Q) (P : Fin N →₀ ℕ) (i : Fin N) (y : H) :=
    if (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
        (P.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length then
      (character q.1 * bulkStarFamilySign theta t deg q.2.1 q.2.2.1 q.2.2.2 P *
        bg q.2.2.2 P * b.repr (ζ q.2.2.1.1 q.2.2.1.2) i) • prod q.1 P i y else 0
  let row (l : L) (m : J →₀ ℕ) (q : Q) (y : H) :=
    ∑ P ∈ Pfin, ∑ i, summand l m q P i y
  have expand (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (k : ℕ)
      (T : Finset Q) (hlen : ∀ q ∈ T, q.2.2.2.length ≤ Rmax)
      (hT : ∀ d (ψ φ : X) (Λ : List X), v ψ.1 ψ.2 ≠ 0 → ζ φ.1 φ.2 ≠ 0 →
        (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) → (exponent d, 0) + ψ + φ + Λ.sum = (l, m) →
        (d, ψ, φ, Λ) ∈ T) :
      (bulkStarFamily Y theta exponent character b deg B cor τ t ζ v l m).coeff k =
        ∑ q ∈ T, row l m q ((v q.2.1.1 q.2.1.2).coeff k) := by
    let Sfun₁ : Cc × X × X × List X × (Fin N →₀ ℕ) × Fin N × ℕ → Polynomial H :=
      fun s =>
        if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
            (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
          (character s.1 * bulkStarFamilySign theta t deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
            ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map fun p =>
              (b.repr (τ p.1.1 p.1.2)) p.2).prod *
            (b.repr (ζ s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
            Polynomial.monomial s.2.2.2.2.2.2
              (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
                (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
                ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
        else 0
    have hSfun_def : bulkStarFamily (L := L) (J := J) Y theta exponent character
        b deg B cor τ t ζ v l m = ∑ᶠ s, Sfun₁ s := by
      rw [bulkStarFamily_def]
    let Kmax : ℕ := T.sup (fun q => (v q.2.1.1 q.2.1.2).natDegree)
    let encode₁ : (Cc × X × X × List X) × ((Fin N →₀ ℕ) × (Fin N × ℕ)) →
        Cc × X × X × List X × (Fin N →₀ ℕ) × Fin N × ℕ :=
      fun r => (r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, r.2.1, r.2.2.1, r.2.2.2)
    let Sfin₁ : Finset (Cc × X × X × List X × (Fin N →₀ ℕ) × Fin N × ℕ) :=
      (T ×ˢ (Pfin ×ˢ (Finset.univ ×ˢ Finset.range (Kmax + 1)))).image encode₁
    have hsupp₁ : ∀ s, Sfun₁ s ≠ 0 → s ∈ Sfin₁ := by
      rintro ⟨d, ψ, φ, Λ, P, i, n⟩ hne
      have hc : (exponent d, 0) + ψ + φ + Λ.sum = (l, m) ∧
          (P.toMultiset.sort (· ≤ ·)).length = Λ.length := by
        by_contra hc
        exact hne (by dsimp only [Sfun₁]; rw [ite_eq_right hc])
      have hterm : (character d * bulkStarFamilySign theta t deg ψ φ Λ P *
          ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
            (b.repr (τ p.1.1 p.1.2)) p.2).prod *
          (b.repr (ζ φ.1 φ.2)) i) •
          Polynomial.monomial n
            (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b i) (decide (deg i % 2 = 1))
              ((v ψ.1 ψ.2).coeff n) d P) ≠ 0 := by
        intro h0
        exact hne (by dsimp only [Sfun₁]; rw [ite_eq_left hc]; exact h0)
      have hord : bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
          (b i) (decide (deg i % 2 = 1)) ((v ψ.1 ψ.2).coeff n) d P ≠ 0 := by
        intro h0
        exact hterm (by simp [h0])
      have hvψ : v ψ.1 ψ.2 ≠ 0 := by
        intro h0
        exact hord (by
          rw [h0, Polynomial.coeff_zero]
          exact bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn (b i)
            (decide (deg i % 2 = 1)) d P)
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
        have hzero : b.repr (τ (Λ[j]).1 (Λ[j]).2) ((P.toMultiset.sort (· ≤ ·))[j]) = 0 := by
          rw [h0, map_zero, Finsupp.zero_apply]
        have hprod0 : ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
            (b.repr (τ p.1.1 p.1.2)) p.2).prod = 0 :=
          List.prod_eq_zero (List.mem_map.mpr ⟨_, hmemz, hzero⟩)
        apply hterm
        simp [hprod0]
      have hTq : (d, ψ, φ, Λ) ∈ T := hT d ψ φ Λ hvψ hζφ hτΛ hc.1
      have hPlen : P.toMultiset.toList.length = Λ.length := by
        simpa [Multiset.length_toList, Multiset.length_sort] using hc.2
      have hLlen : Λ.length ≤ Rmax := hlen _ hTq
      have hPfin : P ∈ Pfin := by
        refine Finset.mem_biUnion.mpr ⟨Λ.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hLlen), ?_⟩
        exact (mem_bulkMonomials (I := Fin N) Λ.length P).mpr hPlen
      have hncoeff : (v ψ.1 ψ.2).coeff n ≠ 0 := by
        intro h0
        exact hord (by
          rw [h0]
          exact bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn (b i)
            (decide (deg i % 2 = 1)) d P)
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
    rw [hSfun_def, finsum_eq_sum_of_support_subset _ (s := Sfin₁)
      (fun s hs => hsupp₁ s hs)]
    unfold Sfin₁
    rw [Finset.sum_image (fun x _ y _ hh => henc₁ hh), Finset.sum_product]
    simp only [Polynomial.finsetSum_coeff, Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq => ?_
    unfold row
    refine Finset.sum_congr rfl fun P _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [encode₁, Sfun₁, summand, prod, bg, odd]
      split <;> simp [Polynomial.coeff_monomial]
    · intro n _ hn
      simp only [encode₁, Sfun₁]
      split <;> simp [Polynomial.coeff_monomial, Ne.symm hn]
    · intro hn
      have hgt : (v q.2.1.1 q.2.1.2).natDegree < k := by
        have h := Finset.le_sup (s := T) (f := fun q : Q =>
          (v q.2.1.1 q.2.1.2).natDegree) hq
        exact lt_of_le_of_lt h (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)
      simp only [encode₁, Sfun₁]
      split
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
          bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn]
        simp
      · simp
  let crossSign (ψ : X) : ℂ := if ψ.2 ≤ m then
    (-1 : ℂ) ^ bulkCrossExp theta ψ.2 (m - ψ.2) else 1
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
    rw [ite_eq_left hle]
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
  have hlin (d : Cc) (P : Fin N →₀ ℕ) (i : Fin N) (y : H) :
      prod d P i y = ∑ r, β.repr y r • prod d P i (β r) := by
    have hcoord (u : Fin N) : b.repr y u = ∑ r, β.repr y r * b.repr (β r) u := by
      conv_lhs => rw [← β.sum_repr y]
      simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hh (x : H) : prod d P i x = ∑ u, b.repr x u • prod d P i (b u) :=
      bulkProdOrd_right_sum Y B cor hIn b odd (b i) (odd i) x d P
    rw [hh y]
    conv_rhs => enter [2,r]; rw [hh (β r), Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := I))]
    exact Finset.sum_congr rfl fun u _ => by
      rw [hcoord, Finset.sum_smul]
      simp only [mul_smul]
  let zeroBlock (q : Q) : Q := (q.1, 0, q.2.2)
  let fiber (ψ : X) := T.filter fun q => q.2.1 = ψ
  let val (q : Q) := row l m q ((v q.2.1.1 q.2.1.2).coeff k)
  have hlen : ∀ q ∈ T, q.2.2.2.length ≤ Rmax :=
    fun q hq => Finset.le_sup (f := fun r : Q => r.2.2.2.length) hq
  have fiber_eq (ψ : X) : term ψ = ∑ q ∈ fiber ψ, val q := by
    by_cases hle : ψ.2 ≤ m
    case neg =>
      rw [show fiber ψ = ∅ from Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by
        obtain ⟨ht, rfl⟩ := Finset.mem_filter.mp hq
        exact hle (hTle _ ht))]
      simp [term, hle]
    by_cases hv : v ψ.1 ψ.2 = 0
    · rw [show fiber ψ = ∅ from Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by
        obtain ⟨ht, rfl⟩ := Finset.mem_filter.mp hq
        exact hTv _ ht hv)]
      simp [term, hv]
    let l' := l - ψ.1
    let m' := m - ψ.2
    have hsum (d : Cc) (φ : X) (Λ : List X) :
        (exponent d, 0) + ψ + φ + Λ.sum = (l, m) ↔
        (exponent d, 0) + (0 : X) + φ + Λ.sum = (l', m') := by
      have hcancel : ψ + (l', m') = (l, m) :=
        Prod.ext (add_sub_cancel _ _) (add_tsub_cancel_of_le hle)
      rw [← hcancel, ← add_left_cancel_iff (a := ψ) (b := (exponent d, 0) + (0 : X) + φ + Λ.sum)]
      simp only [add_zero]
      simp only [add_comm, add_left_comm]
    have hunit (r : I) :
        (bulkStarFamily Y theta exponent character b deg B cor τ t ζ (unit r) l' m').coeff 0 =
          ∑ q ∈ fiber ψ, row l' m' (zeroBlock q) (β r) := by
      rw [expand (unit r) l' m' 0 ((fiber ψ).image zeroBlock)]
      · rw [Finset.sum_image]
        · exact Finset.sum_congr rfl fun q _ => by simp [zeroBlock, unit]
        · intro q hq q' hq' he
          have hh := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hq').2.symm
          have hf := congrArg Prod.fst he
          have hs := congrArg (fun z : Q => z.2.2) he
          exact Prod.ext hf (Prod.ext hh hs)
      · intro q hq
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
        exact hlen r (Finset.mem_filter.mp hr).1
      · intro d u φ Λ hu hζ hτ heq
        have hu0 : u = 0 := by
          by_contra hn
          exact hu (ite_eq_right fun h => hn (Prod.ext h.1 h.2))
        subst u
        exact Finset.mem_image.mpr ⟨(d, ψ, φ, Λ), Finset.mem_filter.mpr
          ⟨hT d ψ φ Λ hv hζ hτ ((hsum d φ Λ).mpr heq), rfl⟩, rfl⟩
    dsimp only [l', m'] at hunit
    unfold term
    rw [ite_eq_left hle]
    simp_rw [hunit, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨d,u,φ,Λ⟩ := q
    have hu : u = ψ := (Finset.mem_filter.mp hq).2
    subst u
    dsimp only [val, zeroBlock, row]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [summand]
    by_cases he : (exponent d, 0) + ψ + φ + Λ.sum = (l, m)
    case neg =>
      have he' := mt (hsum d φ Λ).mpr he
      dsimp only [l', m'] at he'
      simp only [he, he', false_and, ite_false, smul_zero, Finset.sum_const_zero]
    have he' := (hsum d φ Λ).mp he
    dsimp only [l', m'] at he'
    by_cases hp : (P.toMultiset.sort (· ≤ ·)).length = Λ.length
    case neg => simp only [hp, and_false, ite_false, smul_zero, Finset.sum_const_zero]
    simp only [ite_eq_left (And.intro he hp), ite_eq_left (And.intro he' hp)]
    by_cases hbg : bg Λ P = 0
    · simp [hbg]
    have hf := sign_factor d ψ φ Λ hle (by
      rw [add_zero, add_assoc] at he'
      have h1 := congrArg Prod.fst he'
      have h2 := congrArg Prod.snd he'
      change exponent d + (φ + Λ.sum).1 = l - ψ.1 at h1
      change (0 : J →₀ ℕ) + (φ + Λ.sum).2 = m - ψ.2 at h2
      rw [zero_add] at h2
      refine Prod.ext ?_ h2
      change (φ + Λ.sum).1 = l - exponent d - ψ.1
      rw [eq_sub_iff_add_eq'.mpr h1]
      abel)
    rw [hsign ψ φ Λ P hp hbg, hf, hlin d P i ((v ψ.1 ψ.2).coeff k), Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hsign 0 φ Λ P hp hbg, show (0 : X).2 = 0 from rfl, hσ]
    simp only [crossSign, ite_eq_left hle, ← mul_smul]
    congr 1
    ring
  let S := T.image fun q => q.2.1
  have hsupp : Function.support term ⊆ ↑S := by
    intro ψ hψ
    by_contra hn
    apply hψ
    rw [fiber_eq, Finset.sum_eq_zero]
    exact fun q hq => False.elim (hn (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mp hq⟩))
  refine ⟨S.finite_toSet.subset hsupp, ?_⟩
  rw [expand v l m k T hlen hT, finsum_eq_sum_of_support_subset term hsupp]
  simp_rw [fiber_eq]
  exact (Finset.sum_fiberwise_of_maps_to (s := T) (t := S) (g := fun q => q.2.1)
    (fun q hq => Finset.mem_image_of_mem _ hq) val).symm
end HodgeAtoms
