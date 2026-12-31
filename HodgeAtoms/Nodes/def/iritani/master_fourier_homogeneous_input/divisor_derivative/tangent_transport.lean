module

public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient.linear
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.genuszero
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.hat_surjective.monomial_weight
public import Mathlib.Data.Finsupp.Antidiagonal

public section

namespace HodgeAtoms

/-- Transport of the fundamental-solution polynomial coefficient along an equivalence of bulk
coordinate types and of the labelled basis directions. -/
theorem fundamentalSolutionPolynomialCoefficient_transport
    {A H D J I K L : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D]
    [LinearOrder J] [LinearOrder I] [DecidableEq J] [DecidableEq I]
    (e : J ≃ I) (eb : K ≃ L)
    (pairing : H ≃ₗ[A] Module.Dual A H)
    (bulkJ : J → H) (bulkI : I → H) (hbulk : ∀ j, bulkI (e j) = bulkJ j)
    (oddJ : J → Bool) (oddI : I → Bool) (hodd : ∀ j, oddI (e j) = oddJ j)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basisJ : K → H) (basisI : L → H)
    (basisOddJ : K → Bool) (basisOddI : L → Bool)
    (hbasis : ∀ k, basisI (eb k) = basisJ k)
    (hbasisOdd : ∀ k, basisOddI (eb k) = basisOddJ k)
    (q : (K × ℕ) →₀ A) (d : D) (v : J →₀ ℕ) (i : ℤ)
    (hm : ∀ j, oddI (e j) = true → v j ≤ 1) :
    fundamentalSolutionPolynomialCoefficient pairing bulkI oddI correlator basisI basisOddI
        (Finsupp.equivMapDomain (eb.prodCongr (Equiv.refl ℕ)) q) d (v.mapDomain e) i =
      ((monomialEpsilonSign e oddI v : ℤ) : A) •
        fundamentalSolutionPolynomialCoefficient pairing bulkJ oddJ correlator basisJ basisOddJ
          q d v i := by
  classical
  unfold fundamentalSolutionPolynomialCoefficient
  rw [Finsupp.sum_equivMapDomain]
  have hsmul : ∀ (c : A) (y : H),
      c • (((monomialEpsilonSign e oddI v : ℤ) : A) • y) =
        ((monomialEpsilonSign e oddI v : ℤ) : A) • (c • y) := by
    intro c y
    rw [smul_smul, smul_smul, mul_comm]
  have hterm : ∀ (a : K × ℕ) (c : A),
      (if i ≤ ((eb.prodCongr (Equiv.refl ℕ)) a).2 then
          c • genusZeroFundamentalSolution pairing bulkI oddI correlator
            (basisI ((eb.prodCongr (Equiv.refl ℕ)) a).1)
            (basisOddI ((eb.prodCongr (Equiv.refl ℕ)) a).1) d (v.mapDomain e)
            ((((eb.prodCongr (Equiv.refl ℕ)) a).2 : ℤ) - i).toNat
        else 0) =
      (if i ≤ a.2 then
          ((monomialEpsilonSign e oddI v : ℤ) : A) •
            (c • genusZeroFundamentalSolution pairing bulkJ oddJ correlator
              (basisJ a.1) (basisOddJ a.1) d v ((a.2 : ℤ) - i).toNat)
        else 0) := by
    intro a c
    have h1 : ((eb.prodCongr (Equiv.refl ℕ)) a).2 = a.2 := rfl
    have h2 : ((eb.prodCongr (Equiv.refl ℕ)) a).1 = eb a.1 := rfl
    rw [h1, h2, hbasis, hbasisOdd]
    by_cases hi : i ≤ a.2
    · rw [if_pos hi, if_pos hi]
      have hg := genusZeroFundamentalSolution_transport (A := A) (H := H) (D := D)
        e pairing bulkJ bulkI oddJ oddI correlator hbulk hodd
        (basisJ a.1) (basisOddJ a.1) d v ((a.2 : ℤ) - i).toNat hm
      rw [hg, ← Int.cast_smul_eq_zsmul A]
      exact hsmul c (genusZeroFundamentalSolution pairing bulkJ oddJ correlator
        (basisJ a.1) (basisOddJ a.1) d v ((a.2 : ℤ) - i).toNat)
    · rw [if_neg hi, if_neg hi]
  have hsum_smul : ∀ (b : A) (φ : (K × ℕ) → A → H),
      b • q.sum φ = q.sum fun a c => b • φ a c := by
    intro b φ
    rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  trans q.sum (fun a c => if i ≤ a.2 then
    ((monomialEpsilonSign e oddI v : ℤ) : A) •
      (c • genusZeroFundamentalSolution pairing bulkJ oddJ correlator
        (basisJ a.1) (basisOddJ a.1) d v ((a.2 : ℤ) - i).toNat) else 0)
  · apply Finsupp.sum_congr
    intro a _
    exact hterm a (q a)
  · rw [hsum_smul ((monomialEpsilonSign e oddI v : ℤ) : A)
      (fun a c => if i ≤ a.2 then
        c • genusZeroFundamentalSolution pairing bulkJ oddJ correlator
          (basisJ a.1) (basisOddJ a.1) d v ((a.2 : ℤ) - i).toNat else 0)]
    apply Finsupp.sum_congr
    intro a _
    by_cases hi : i ≤ a.2 <;> simp [hi]

/-- Transport of the tangent coefficient along an equivalence of bulk coordinate types: the
transported tangent coefficient is the epsilon sign of the total monomial times the tangent
coefficient of the input whose monomial coefficients are twisted by their epsilon signs. -/
theorem fundamentalSolutionTangentCoefficient_transport
    {A H D J I K L : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D]
    [LinearOrder J] [LinearOrder I]
    (e : J ≃ I) (eb : K ≃ L)
    (pairing : H ≃ₗ[A] Module.Dual A H)
    (bulkJ : J → H) (bulkI : I → H) (hbulk : ∀ j, bulkI (e j) = bulkJ j)
    (oddJ : J → Bool) (oddI : I → Bool) (hodd : ∀ j, oddI (e j) = oddJ j)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basisJ : K → H) (basisI : L → H)
    (basisOddJ : K → Bool) (basisOddI : L → Bool)
    (hbasis : ∀ k, basisI (eb k) = basisJ k)
    (hbasisOdd : ∀ k, basisOddI (eb k) = basisOddJ k)
    (pJ : D → (J →₀ ℕ) → ((K × ℕ) →₀ A))
    (pI : D → (I →₀ ℕ) → ((L × ℕ) →₀ A))
    (hp : ∀ d mJ, pI d (mJ.mapDomain e) =
      Finsupp.equivMapDomain (eb.prodCongr (Equiv.refl ℕ)) (pJ d mJ))
    (d : D) (mJ : J →₀ ℕ) (i : ℤ)
    (hm : ∀ j, oddJ j = true → mJ j ≤ 1) :
    fundamentalSolutionTangentCoefficient pairing bulkI oddI correlator basisI basisOddI
        pI d (mJ.mapDomain e) i =
      ((monomialEpsilonSign e oddI mJ : ℤ) : A) •
        fundamentalSolutionTangentCoefficient pairing bulkJ oddJ correlator basisJ basisOddJ
          (fun d u => ((monomialEpsilonSign e oddI u : ℤ) : A) • pJ d u) d mJ i := by
  have hmI : ∀ a, oddI a = true → (mJ.mapDomain e) a ≤ 1 := by
    intro a ha
    obtain ⟨j, rfl⟩ := e.surjective a
    rw [Finsupp.mapDomain_apply_of_injective e.injective]
    exact hm j (by rw [← hodd j]; exact ha)
  rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulkI oddI correlator basisI
      basisOddI pI d (mJ.mapDomain e) i hmI,
    fundamentalSolutionTangentCoefficient_eq_sum pairing bulkJ oddJ correlator basisJ
      basisOddJ (fun d u => ((monomialEpsilonSign e oddI u : ℤ) : A) • pJ d u) d mJ i hm]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun degs _ => ?_
  rw [Finset.smul_sum]
  have hanti : ∀ (F : (I →₀ ℕ) → (I →₀ ℕ) → H),
      ∑ q ∈ Finset.antidiagonal (mJ.mapDomain e), F q.1 q.2 =
        ∑ uv ∈ Finset.antidiagonal mJ, F (uv.1.mapDomain e) (uv.2.mapDomain e) := by
    intro F
    symm
    refine Finset.sum_bij
      (fun uv _ => (uv.1.mapDomain e, uv.2.mapDomain e)) ?_ ?_ ?_ ?_
    · intro uv huv
      rw [Finset.mem_antidiagonal] at huv ⊢
      rw [← Finsupp.mapDomain_add, huv]
    · intro uv₁ _ uv₂ _ h
      have hmap_inj : Function.Injective
          (fun a : J →₀ ℕ => Finsupp.mapDomain (e : J → I) a) := by
        intro a b hab
        ext j
        have h1 := congrFun (congrArg DFunLike.coe hab) (e j)
        rw [Finsupp.mapDomain_apply_of_injective e.injective,
          Finsupp.mapDomain_apply_of_injective e.injective] at h1
        exact h1
      rw [Prod.mk.injEq] at h
      exact Prod.ext (hmap_inj h.1) (hmap_inj h.2)
    · intro q hq
      refine ⟨(Finsupp.equivMapDomain e.symm q.1,
        Finsupp.equivMapDomain e.symm q.2), ?_, ?_⟩
      · rw [Finset.mem_antidiagonal] at hq ⊢
        ext j
        rw [Finsupp.add_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
        have hqj := congrArg (fun f : I →₀ ℕ => f (e j)) hq
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective e.injective] at hqj
        exact hqj
      · apply Prod.ext
        · ext a
          have h1 : a = e (e.symm a) := (e.apply_symm_apply a).symm
          conv_lhs => rw [h1]
          rw [Finsupp.mapDomain_apply_of_injective e.injective]
          simp [Finsupp.equivMapDomain_apply]
        · ext a
          have h1 : a = e (e.symm a) := (e.apply_symm_apply a).symm
          conv_lhs => rw [h1]
          rw [Finsupp.mapDomain_apply_of_injective e.injective]
          simp [Finsupp.equivMapDomain_apply]
    · intro uv _
      rfl
  -- Apply the antidiagonal reindexing to the left inner sum.
  let Fsum : (I →₀ ℕ) → (I →₀ ℕ) → H := fun a b =>
    let word := a.toMultiset.sort ++ b.toMultiset.sort
    let sign := bulkKoszulSign (fun a : I => if oddI a then 1 else 0) word.get
    sign • fundamentalSolutionPolynomialCoefficient pairing bulkI oddI correlator
      basisI basisOddI (pI degs.1 a) degs.2 b i
  change (∑ q ∈ Finset.antidiagonal (mJ.mapDomain e), Fsum q.1 q.2) = _
  rw [hanti Fsum]
  refine Finset.sum_congr rfl fun uv huv => ?_
  have huv' : uv.1 + uv.2 = mJ := Finset.mem_antidiagonal.mp huv
  -- Rewrite the transported polynomial coefficient using the transport lemma.
  set signI : ℤ := bulkKoszulSign (fun a : I => if oddI a then (1 : ℤ) else 0)
    ((uv.1.mapDomain e).toMultiset.sort ++ (uv.2.mapDomain e).toMultiset.sort).get with hsignI
  set signJ : ℤ := bulkKoszulSign (fun j : J => if oddJ j then (1 : ℤ) else 0)
    (uv.1.toMultiset.sort ++ uv.2.toMultiset.sort).get with hsignJ
  have hFSP := fundamentalSolutionPolynomialCoefficient_transport (A := A) (H := H) (D := D)
    e eb pairing bulkJ bulkI hbulk oddJ oddI hodd correlator basisJ basisI basisOddJ basisOddI
    hbasis hbasisOdd (pJ degs.1 uv.1) degs.2 uv.2 i
    (by
      intro j hj
      have hsum : (uv.1 + uv.2) j = mJ j := by rw [huv']
      rw [Finsupp.add_apply] at hsum
      have hj' : oddJ j = true := by rw [← hodd j]; exact hj
      have hle := hm j hj'
      omega)
  rw [← hp degs.1 uv.1] at hFSP
  -- Substitute the transported input and the scalar sign identity.
  have hSsmul : ∀ (c : A) (x : H),
      ((monomialEpsilonSign e oddI uv.1 : ℤ) : A) • (c • x) =
        c • (((monomialEpsilonSign e oddI uv.1 : ℤ) : A) • x) := by
    intro c x
    rw [smul_smul, smul_smul, mul_comm]
  -- Rewrite the left summand and the right summand.
  have hleft :
      signI • fundamentalSolutionPolynomialCoefficient pairing bulkI oddI correlator
          basisI basisOddI (pI degs.1 (uv.1.mapDomain e)) degs.2 (uv.2.mapDomain e) i =
        ((signI : A) * ((monomialEpsilonSign e oddI uv.2 : ℤ) : A)) •
          fundamentalSolutionPolynomialCoefficient pairing bulkJ oddJ correlator
            basisJ basisOddJ (pJ degs.1 uv.1) degs.2 uv.2 i := by
    rw [hFSP]
    rw [← Int.cast_smul_eq_zsmul A signI, ← smul_smul]
  have hright :
      ((monomialEpsilonSign e oddI mJ : ℤ) : A) •
        (signJ • fundamentalSolutionPolynomialCoefficient pairing bulkJ oddJ correlator
          basisJ basisOddJ
          (((fun d u => ((monomialEpsilonSign e oddI u : ℤ) : A) • pJ d u) degs.1 uv.1))
          degs.2 uv.2 i) =
        (((monomialEpsilonSign e oddI mJ : ℤ) : A) * (signJ : A) *
          ((monomialEpsilonSign e oddI uv.1 : ℤ) : A)) •
          fundamentalSolutionPolynomialCoefficient pairing bulkJ oddJ correlator
            basisJ basisOddJ (pJ degs.1 uv.1) degs.2 uv.2 i := by
    have hlin : fundamentalSolutionPolynomialCoefficient pairing bulkJ oddJ correlator
        basisJ basisOddJ (((monomialEpsilonSign e oddI uv.1 : ℤ) : A) • pJ degs.1 uv.1)
          degs.2 uv.2 i =
        ((monomialEpsilonSign e oddI uv.1 : ℤ) : A) •
          fundamentalSolutionPolynomialCoefficient pairing bulkJ oddJ correlator
            basisJ basisOddJ (pJ degs.1 uv.1) degs.2 uv.2 i := by
      have hsmul_map : (((monomialEpsilonSign e oddI uv.1 : ℤ) : A) • pJ degs.1 uv.1) =
          (pJ degs.1 uv.1).mapRange
            ((((monomialEpsilonSign e oddI uv.1 : ℤ) : A)) * ·) (mul_zero _) := by
        ext a
        simp [Finsupp.smul_apply, smul_eq_mul]
      rw [hsmul_map]
      exact fundamentalSolutionPolynomialCoefficient_smul pairing bulkJ oddJ correlator
        basisJ basisOddJ (((monomialEpsilonSign e oddI uv.1 : ℤ) : A))
        (pJ degs.1 uv.1) degs.2 uv.2 i
    rw [hlin, ← Int.cast_smul_eq_zsmul A signJ]
    rw [smul_smul, smul_smul]
  dsimp only [Fsum]
  rw [← hsignI, ← hsignJ]
  rw [hleft, hright]
  congr 1
  -- The sign identity: `signI * eps(v) = eps(m) * signJ * eps(u)`.
  have hsignZ := monomialEpsilonSign_mul_bulkKoszulSign_append e oddI uv.1 uv.2
    (by
      intro j hj
      have hj' : oddJ j = true := by rw [← hodd j]; exact hj
      have hsum : uv.1 j + uv.2 j = mJ j := by
        have h := congrArg (fun f : J →₀ ℕ => f j) huv'
        rwa [Finsupp.add_apply] at h
      rw [Finsupp.add_apply, hsum]
      exact hm j hj')
  rw [huv'] at hsignZ
  have hsignJ_eq : signJ =
      bulkKoszulSign (fun j : J => if oddI (e j) then (1 : ℤ) else 0)
        (uv.1.toMultiset.sort ++ uv.2.toMultiset.sort).get := by
    rw [hsignJ]
    congr 2
    funext j
    rw [hodd j]
  have hsignZ' :
      monomialEpsilonSign e oddI mJ *
        bulkKoszulSign (fun j : J => if oddI (e j) then (1 : ℤ) else 0)
          (uv.1.toMultiset.sort ++ uv.2.toMultiset.sort).get =
        monomialEpsilonSign e oddI uv.1 * monomialEpsilonSign e oddI uv.2 * signI := by
    rw [hsignI]
    exact hsignZ
  have hsignZ'' :
      monomialEpsilonSign e oddI mJ * signJ =
        monomialEpsilonSign e oddI uv.1 * monomialEpsilonSign e oddI uv.2 * signI := by
    rw [hsignJ_eq]
    exact hsignZ'
  have hεu2 := monomialEpsilonSign_mul_self e oddI uv.1
  have hgoalZ : signI * monomialEpsilonSign e oddI uv.2 =
      monomialEpsilonSign e oddI mJ * signJ * monomialEpsilonSign e oddI uv.1 := by
    calc signI * monomialEpsilonSign e oddI uv.2
        = (monomialEpsilonSign e oddI uv.1 * monomialEpsilonSign e oddI uv.1) *
            (signI * monomialEpsilonSign e oddI uv.2) := by rw [hεu2, one_mul]
      _ = (monomialEpsilonSign e oddI uv.1 * monomialEpsilonSign e oddI uv.2 * signI) *
            monomialEpsilonSign e oddI uv.1 := by ring
      _ = (monomialEpsilonSign e oddI mJ * signJ) *
            monomialEpsilonSign e oddI uv.1 := by rw [← hsignZ'']
  norm_cast
  exact congrArg (fun z : ℤ => (z : A)) hgoalZ

end HodgeAtoms
