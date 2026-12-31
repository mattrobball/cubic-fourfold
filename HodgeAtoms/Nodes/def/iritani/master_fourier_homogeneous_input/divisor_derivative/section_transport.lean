module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.tangent_transport

public section

namespace HodgeAtoms

/-- The differential equation for constant basis sections is independent of the numbering of the
bulk coordinates and of the basis: if families `qI` solve it for coordinates in `I` and a basis
indexed by `L`, then there are families that solve it for coordinates in `J` and a basis indexed
by `K`, for bijections `e : J ≃ I` and `eb : K ≃ L` that match all the data. -/
theorem constantSections_qde_transport
    {H D J I K L : Type} [AddCommGroup H] [Module (Polynomial ℂ) H]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J] [LinearOrder I]
    (e : J ≃ I) (eb : K ≃ L)
    (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (bulkJ : J → H) (bulkI : I → H) (hbulk : ∀ j, bulkI (e j) = bulkJ j)
    (thetaJ : J → ℤ) (thetaI : I → ℤ) (htheta : ∀ j, thetaI (e j) = thetaJ j)
    (oddJ : J → Bool) (oddI : I → Bool) (hoddJ : ∀ j, oddJ j = decide (Odd (thetaJ j)))
    (hoddI : ∀ j, oddI j = decide (Odd (thetaI j)))
    (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (basisJ : K → H) (basisI : L → H) (hbasis : ∀ k, basisI (eb k) = basisJ k)
    (degJ : K → ℕ) (degI : L → ℕ) (hdeg : ∀ k, degI (eb k) = degJ k)
    (curve : D → ℤ) (c : D → Polynomial ℂ) (X : H →ₗ[Polynomial ℂ] H)
    (qI : L → D → (I →₀ ℕ) → ((L × ℕ) →₀ Polynomial ℂ))
    (hloop : ∀ i d m u, qI i d m u ≠ 0 → u.2 = 0)
    (hweight : ∀ i, FourierPositiveInputWeight curve thetaI degI (degI i + 2) (qI i))
    (hqde : ∀ (i : L) (d : D) (m : I →₀ ℕ) (j : ℕ), (∀ k, oddI k = true → m k ≤ 1) →
      c d • genusZeroFundamentalSolution pairing bulkI oddI correlator (basisI i)
          (decide (Odd (degI i))) d m (j + 1) +
        X (genusZeroFundamentalSolution pairing bulkI oddI correlator (basisI i)
          (decide (Odd (degI i))) d m j) =
      fundamentalSolutionTangentCoefficient pairing bulkI oddI correlator basisI
        (fun i => decide (Odd (degI i))) (qI i) d m (-(j : ℤ))) :
    ∃ qJ : K → D → (J →₀ ℕ) → ((K × ℕ) →₀ Polynomial ℂ),
      (∀ i d m u, qJ i d m u ≠ 0 → u.2 = 0) ∧
      (∀ i, FourierPositiveInputWeight curve thetaJ degJ (degJ i + 2) (qJ i)) ∧
      ∀ (i : K) (d : D) (m : J →₀ ℕ) (j : ℕ), (∀ k, oddJ k = true → m k ≤ 1) →
        c d • genusZeroFundamentalSolution pairing bulkJ oddJ correlator (basisJ i)
            (decide (Odd (degJ i))) d m (j + 1) +
          X (genusZeroFundamentalSolution pairing bulkJ oddJ correlator (basisJ i)
            (decide (Odd (degJ i))) d m j) =
        fundamentalSolutionTangentCoefficient pairing bulkJ oddJ correlator basisJ
          (fun i => decide (Odd (degJ i))) (qJ i) d m (-(j : ℤ)) := by
  classical
  have hweight' : ∀ i,
      (∀ d m, (∃ j, Odd (thetaI j) ∧ 1 < m j) → qI i d m = 0) ∧
        ∀ d m a z k, ((qI i d m (a, z)).coeff k) ≠ 0 →
          curve d + m.sum (fun j e => (e : ℤ) * thetaI j) +
            degI a + 2 * (z : ℤ) + 2 * (k : ℤ) = degI i + 2 :=
    fun i => (fourierPositiveInputWeight_iff curve thetaI degI (degI i + 2)
      (qI i)).mp (hweight i)
  have hodd : ∀ j, oddI (e j) = oddJ j := by
    intro j
    rw [hoddI, htheta, hoddJ]
  -- The transported family: push the monomial forward by `e`, move the loop index
  -- back by `eb.symm`, and twist by the epsilon sign.
  have heps : ∀ m : J →₀ ℕ,
      monomialEpsilonSign e oddI m * monomialEpsilonSign e oddI m = 1 := by
    intro m
    rw [monomialEpsilonSign_eq, ← pow_add]
    exact Even.neg_one_pow ⟨_, rfl⟩
  -- The monomial pushforward preserves allowedness (no repeated odd coordinate).
  have allowed_iff : ∀ m : J →₀ ℕ,
      (∀ a : I, oddI a = true → (m.mapDomain e) a ≤ 1) ↔
        (∀ j : J, oddJ j = true → m j ≤ 1) := by
    intro m
    constructor
    · intro h j hj
      have h1 := h (e j) (by rw [hodd j]; exact hj)
      rwa [Finsupp.mapDomain_apply_of_injective e.injective] at h1
    · intro h a ha
      obtain ⟨j, rfl⟩ := e.surjective a
      rw [Finsupp.mapDomain_apply_of_injective e.injective]
      exact h j (by rw [← hodd j]; exact ha)
  -- The two movement equivs cancel.
  have hmove : ∀ q : (L × ℕ) →₀ Polynomial ℂ,
      Finsupp.equivMapDomain (eb.prodCongr (Equiv.refl ℕ))
        (Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ)) q) = q := by
    intro q
    rw [← Finsupp.equivMapDomain_trans]
    have hcomp : (eb.symm.prodCongr (Equiv.refl ℕ)).trans
        (eb.prodCongr (Equiv.refl ℕ)) = Equiv.refl (L × ℕ) := by
      ext ⟨l, z⟩ <;>
        simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_def,
          Equiv.apply_symm_apply]
    rw [hcomp, Finsupp.equivMapDomain_refl]
  -- Point-evaluation of the moved family.
  have hcapply : ∀ (i : K) (d : D) (m : J →₀ ℕ) (k : K) (z : ℕ),
      Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ))
        (qI (eb i) d (m.mapDomain e)) (k, z) =
        qI (eb i) d (m.mapDomain e) (eb k, z) := by
    intro i d m k z
    rw [Finsupp.equivMapDomain_apply]
    rfl
  set qJw : K → D → (J →₀ ℕ) → ((K × ℕ) →₀ Polynomial ℂ) := fun i d m =>
    ((monomialEpsilonSign e oddI m : ℤ) : Polynomial ℂ) •
      Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ))
        (qI (eb i) d (m.mapDomain e)) with hqJw
  refine ⟨qJw, ?_, ?_, ?_⟩
  · -- Loop power: nonzero values have zero loop exponent.
    intro i d m u hne
    obtain ⟨k, z⟩ := u
    rw [hqJw] at hne
    simp only [Finsupp.smul_apply, smul_eq_mul, hcapply] at hne
    have hqI : qI (eb i) d (m.mapDomain e) (eb k, z) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hne
      exact hne rfl
    exact hloop (eb i) d (m.mapDomain e) (eb k, z) hqI
  · -- Weight: the pushforward has the same weight data.
    intro i
    rw [fourierPositiveInputWeight_iff]
    refine And.intro ?_ ?_
    · intro d m hbad
      obtain ⟨j, hoddj, hgt⟩ := hbad
      have h0 : qI (eb i) d (m.mapDomain e) = 0 :=
        (hweight' (eb i)).1 d (m.mapDomain e)
          ⟨e j, by rw [htheta]; exact hoddj, by
            rw [Finsupp.mapDomain_apply_of_injective e.injective]; exact hgt⟩
      rw [hqJw]
      ext ⟨k, z⟩
      simp [h0]
    · intro d m a z k h
      have hq : qJw i d m (a, z) =
          ((monomialEpsilonSign e oddI m : ℤ) : Polynomial ℂ) *
            qI (eb i) d (m.mapDomain e) (eb a, z) := by
        rw [hqJw]
        simp only []
        simp [Finsupp.smul_apply, smul_eq_mul, hcapply]
      rw [hq] at h
      rw [Polynomial.coeff_intCast_mul] at h
      have heps0 : ((monomialEpsilonSign e oddI m : ℤ) : ℂ) ≠ 0 := by
        have h1 : (monomialEpsilonSign e oddI m : ℤ) ≠ 0 := by
          intro h0
          have hs := heps m
          rw [h0, mul_zero] at hs
          exact absurd hs (by norm_num)
        exact_mod_cast h1
      have h2 : (qI (eb i) d (m.mapDomain e) (eb a, z)).coeff k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h
        exact h rfl
      have h3 := (hweight' (eb i)).2 d (m.mapDomain e) (eb a) z k h2
      have hsum : (m.mapDomain e).sum (fun a' e' => (e' : ℤ) * thetaI a') =
          m.sum (fun j e' => (e' : ℤ) * thetaJ j) := by
        rw [Finsupp.sum_mapDomain_index (fun b => by simp) (fun b m₁ m₂ => by
          push_cast; ring)]
        exact Finset.sum_congr rfl fun j _ => by simp only []; rw [htheta]
      rw [hsum, hdeg, hdeg] at h3
      exact h3
  · -- The equation: transport the fundamental solution and the tangent coefficient.
    intro i d m j hm
    have hmI : ∀ k : I, oddI k = true → (m.mapDomain e) k ≤ 1 := (allowed_iff m).mpr hm
    have hm' : ∀ j, oddI (e j) = true → m j ≤ 1 :=
      fun j hj => hm j (by rw [← hodd j]; exact hj)
    -- The equation for `qI (eb i)` at the pushed monomial.
    have h1 := hqde (eb i) d (m.mapDomain e) j hmI
    have hbasisI : basisI (eb i) = basisJ i := hbasis i
    have hdogI : decide (Odd (degI (eb i))) = decide (Odd (degJ i)) :=
      congrArg (fun x => decide (Odd x)) (hdeg i)
    rw [hbasisI, hdogI] at h1
    -- The two fundamental-solution terms are epsilon multiples of the `J`-side ones.
    have hS : ∀ t, genusZeroFundamentalSolution pairing bulkI oddI correlator (basisJ i)
        (decide (Odd (degJ i))) d (m.mapDomain e) t =
        monomialEpsilonSign e oddI m •
          genusZeroFundamentalSolution pairing bulkJ oddJ correlator (basisJ i)
            (decide (Odd (degJ i))) d m t :=
      fun t => genusZeroFundamentalSolution_transport e pairing bulkJ bulkI oddJ oddI
        correlator hbulk hodd (basisJ i) (decide (Odd (degJ i))) d m t hm'
    rw [hS (j + 1), hS j] at h1
    rw [← Int.cast_smul_eq_zsmul (Polynomial ℂ) (monomialEpsilonSign e oddI m)
      (genusZeroFundamentalSolution pairing bulkJ oddJ correlator (basisJ i)
        (decide (Odd (degJ i))) d m (j + 1))] at h1
    rw [← Int.cast_smul_eq_zsmul (Polynomial ℂ) (monomialEpsilonSign e oddI m)
      (genusZeroFundamentalSolution pairing bulkJ oddJ correlator (basisJ i)
        (decide (Odd (degJ i))) d m j)] at h1
    rw [map_smul] at h1
    -- The tangent coefficient transports with the twisted family.
    have hbasisOdd : ∀ k, (fun l => decide (Odd (degI l))) (eb k) =
        (fun k => decide (Odd (degJ k))) k :=
      fun k => congrArg (fun x => decide (Odd x)) (hdeg k)
    have hcc : ∀ (u : J →₀ ℕ),
        (((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) *
          ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ)) = 1 := by
      intro u
      rw [← Int.cast_mul, monomialEpsilonSign_mul_self, Int.cast_one]
    -- `pJ d u = eps u • qJ i d u`, whose twist is `qJ i` itself.
    have hM := fundamentalSolutionTangentCoefficient_transport
      (A := Polynomial ℂ) e eb pairing bulkJ bulkI hbulk oddJ oddI hodd correlator
      basisJ basisI (fun k => decide (Odd (degJ k))) (fun l => decide (Odd (degI l)))
      hbasis hbasisOdd
      (fun d' u => ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u)
      (qI (eb i))
      (by
        intro d' u
        have hpJ : ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u =
            Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ))
              (qI (eb i) d' (u.mapDomain e)) := by
          rw [hqJw]
          simp only []
          ext x
          simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.equivMapDomain_apply]
          rw [← mul_assoc, hcc u, one_mul]
        show qI (eb i) d' (u.mapDomain e) =
          Finsupp.equivMapDomain (eb.prodCongr (Equiv.refl ℕ))
            (((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u)
        rw [hpJ, hmove])
      d m (-(j : ℤ)) hm
    -- Rewrite the twisted family argument of the transported tangent coefficient.
    have hfun : (fun d' u => ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) •
        ((fun d'' u' => ((monomialEpsilonSign e oddI u' : ℤ) : Polynomial ℂ) •
          qJw i d'' u') d' u)) = qJw i := by
      funext d' u
      simp only []
      rw [smul_smul, hcc u, one_smul]
    rw [hfun] at hM
    -- Match the scalar actions and cancel the epsilon sign.
    rw [smul_comm (c d)] at h1
    rw [← smul_add] at h1
    rw [hM] at h1
    have hcancel := congrArg
      (fun x => ((monomialEpsilonSign e oddI m : ℤ) : Polynomial ℂ) • x) h1
    rw [smul_smul, smul_smul, hcc m, one_smul, one_smul] at hcancel
    exact hcancel

end HodgeAtoms
