module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.energy_cutoff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.arity_cutoff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.psi_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.correlator_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.term_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.finite_ample_energy_sublevel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses
    smoothProjectiveComplexVariety_isGrothendieckProjective)

/-- Abstract finite support at stage `n`: a nonzero `eulerJTerm` has arity at most `2n`
(arity cutoff), embedded energy below `n + 1` (energy cutoff, finitely many such classes by
hypothesis `hDfin`), and total psi power at most the bound `B m d` (hypothesis `hpsi`), hence
at most a uniform bound over the finitely many pairs `(m, d)`; the support is finite. -/
theorem eulerJTerm_finite_support {Γ Γ' J : Type} [AddCommMonoid Γ] [AddCommMonoid Γ']
    [LinearOrder J] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (emb : Γ →+ Γ') {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (novikovWeight : Γ → LaurentPolynomial ℂ)
    (t : ∀ n, EulerLoopStage ω' degx pos H n)
    (ht_compat : ∀ n, eulerLoopTransition ω' degx pos H n (t (n + 1)) = t n)
    (ht_zero : t 0 = 0)
    (hωadd : ∀ d e : Γ', ω' (d + e) = ω' d + ω' e)
    (hDfin : ∀ n, {d : Γ | ω' (emb d) < ((n + 1 : ℕ) : ℝ)}.Finite)
    (n : ℕ) (B : ℕ → Γ → ℕ)
    (hpsi : ∀ (m : ℕ) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ),
      ((B m d : ℤ) < (∑ j, (k j : ℤ)) + (k₀ : ℤ)) →
      eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n (t n)
        ⟨m, d, k, i, k₀⟩ = 0) :
    {a ∈ JIndex Γ I | eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight
      n (t n) a ≠ 0}.Finite := by
  classical
  set Dfin := (hDfin n).toFinset with hDfin'
  set Bstar := ∑ m ∈ Finset.range (2 * n + 1), ∑ d ∈ Dfin, B m d with hBstar
  have hmemB : ∀ {m d}, m ≤ 2 * n → d ∈ Dfin → B m d ≤ Bstar := by
    intro m d hm hd
    refine le_trans (Finset.single_le_sum (f := B m) (fun d' _ => Nat.zero_le _) hd) ?_
    exact Finset.single_le_sum (fun m' _ => Finset.sum_nonneg fun d' _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hsubset : {a ∈ JIndex Γ I | eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass
        novikovWeight n (t n) a ≠ 0} ⊆
      ⋃ m ∈ (Finset.range (2 * n + 1) : Set ℕ),
        ⋃ d ∈ {d : Γ | ω' (emb d) < ((n + 1 : ℕ) : ℝ)},
          {a | a.1 = m ∧ a.2.1 = d ∧ (∀ j, a.2.2.1 j ≤ Bstar) ∧ a.2.2.2.2 ≤ Bstar} := by
    rintro ⟨m, d, k, i, k₀⟩ ⟨-, hne⟩
    have hm : m ≤ 2 * n := by
      by_contra hgt
      push_neg at hgt
      exact hne (eulerJTerm_eq_zero_of_arity_ge degΓ' ω' degx pos emb corr φ deg dualClass
        novikovWeight t ht_compat ht_zero hωadd n ⟨m, d, k, i, k₀⟩ (show 2 * n + 1 ≤ m by omega))
    have hdlt : ω' (emb d) < ((n + 1 : ℕ) : ℝ) := by
      by_contra hge
      push_neg at hge
      exact hne (eulerJTerm_eq_zero_of_energy_ge degΓ' ω' degx pos emb corr φ deg dualClass
        novikovWeight n (t n) ⟨m, d, k, i, k₀⟩ hge)
    have hdD : d ∈ Dfin := by
      rw [hDfin', Set.Finite.mem_toFinset]
      exact hdlt
    have hle : (∑ j, (k j : ℤ)) + (k₀ : ℤ) ≤ (Bstar : ℤ) := by
      by_contra hgt
      push_neg at hgt
      have hBm : B m d ≤ Bstar := hmemB hm hdD
      have hlt : (B m d : ℤ) < (∑ j, (k j : ℤ)) + (k₀ : ℤ) :=
        lt_of_le_of_lt (by exact_mod_cast hBm) hgt
      exact hne (hpsi m d k i k₀ hlt)
    have hkbound : ∀ j, k j ≤ Bstar := by
      intro j
      have hsingle : (k j : ℤ) ≤ ∑ j', (k j' : ℤ) :=
        Finset.single_le_sum (f := fun j' => (k j' : ℤ))
          (fun j' _ => Int.ofNat_nonneg _) (Finset.mem_univ j)
      have h1 : (k j : ℤ) ≤ (Bstar : ℤ) := by
        have hk0nn : (0 : ℤ) ≤ (k₀ : ℤ) := Int.ofNat_nonneg _
        linarith [hsingle, hle, hk0nn]
      exact_mod_cast h1
    have hk0bound : k₀ ≤ Bstar := by
      have hsum : (0 : ℤ) ≤ ∑ j, (k j : ℤ) :=
        Finset.sum_nonneg fun j _ => Int.ofNat_nonneg _
      have h1 : (k₀ : ℤ) ≤ (Bstar : ℤ) := by linarith [hle, hsum]
      exact_mod_cast h1
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
      (Set.mem_biUnion hdlt ⟨rfl, rfl, hkbound, hk0bound⟩)
  refine Set.Finite.subset ?_ hsubset
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => ?_
  refine Set.Finite.biUnion (hDfin n) fun d _ => ?_
  refine Set.Finite.subset (Set.finite_range
    (fun p : (Fin m → Fin (Bstar + 1)) × I × Fin (Bstar + 1) =>
      (⟨m, d, fun j => (p.1 j).val, p.2.1, p.2.2.val⟩ :
        Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ))) ?_
  rintro ⟨m', d', k', i', k₀'⟩ ⟨rfl, rfl, hk', hk₀'⟩
  exact ⟨(fun j => ⟨k' j, Nat.lt_succ_of_le (hk' j)⟩, i', ⟨k₀', Nat.lt_succ_of_le hk₀'⟩), rfl⟩

/-- Clause 2 finite support for Euler normalization at stage `n`, for both the Euler-normalized
correlator and the normalized correlator: the Euler case is the abstract finite support with
the psi bound and the finiteness of classes of bounded ample energy; the normalized case has
the same support since the two terms agree by Euler scaling. -/
theorem eulerNormalization_finite_support (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ)
    (t : ∀ n, EulerLoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (CohomologyRing F) n)
    (ht_compat : ∀ n,
      eulerLoopTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (CohomologyRing F) n (t (n + 1)) = t n)
    (ht_zero : t 0 = 0) (n : ℕ) :
    let Γ := effectiveNumericalCurveClasses F.over.hom
    let ω := energyOnEffectiveNumericalClasses F.over.hom 𝒜
    let degΓ := novikovDegree F
    let corrEuler := eulerNormalizationTwistedCorrelator F hW V
    let corrNorm := fun m d a k => polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k)
    let dualEuler : I → LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F :=
      fun i => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)
    let dualNorm : I → LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F :=
      fun i => invTwistCohomologyClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)
    let w := eulerNormalizationWeight F hW V
    {a ∈ JIndex Γ I | eulerJTerm degΓ ω degx pos (AddMonoidHom.id Γ) corrEuler φ deg
      dualEuler (fun _ => 1) n (t n) a ≠ 0}.Finite ∧
    {a ∈ JIndex Γ I | eulerJTerm degΓ ω degx pos (AddMonoidHom.id Γ) corrNorm φ deg
      dualNorm (fun d => w (Multiplicative.ofAdd d)) n (t n) a ≠ 0}.Finite := by
  have hDfin : ∀ m : ℕ, {d : effectiveNumericalCurveClasses F.over.hom |
      energyOnEffectiveNumericalClasses F.over.hom 𝒜 ((AddMonoidHom.id _) d) <
        ((m + 1 : ℕ) : ℝ)}.Finite := by
    intro m
    refine (finite_ampleEnergy_sublevel F
      (smoothProjectiveComplexVariety_isGrothendieckProjective F) 𝒜 h𝒜
      ((m + 1 : ℕ) : ℝ)).subset ?_
    intro d hd
    have hd' : energyOnEffectiveNumericalClasses F.over.hom 𝒜 ((AddMonoidHom.id _) d) <
        ((m + 1 : ℕ) : ℝ) := hd
    exact le_of_lt hd'
  have hfin1 := eulerJTerm_finite_support (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (AddMonoidHom.id _)
    (eulerNormalizationTwistedCorrelator F hW V) φ deg
    (fun i => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)) (fun _ => 1)
    t ht_compat ht_zero (fun d e => map_add _ _ _) hDfin n
    (fun m d => ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
      (Stack.gwVirtualDimension F (m + 1) β).toNat)
    (fun m d k i k₀ h => eulerJTerm_eq_zero_of_sum_gt F 𝒜 pos degx W hW V φ deg _ _ n m d k i
      k₀ (t n) h)
  refine ⟨hfin1, ?_⟩
  have hfactor : ∀ (α : W) (j k : ℤ),
      equivariantEulerFactor (α : ℤ) (j + k) =
        equivariantEulerFactor (α : ℤ) j * equivariantEulerFactor (α : ℤ) k := by
    intro α j k
    have hα : ((α : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (α : ℤ) ≠ 0 from fun h => hW (h ▸ α.2))
    simp only [equivariantEulerFactor_def, zpow_add₀ hα, map_mul, LaurentPolynomial.T_add]
    ring
  have hfactor0 : ∀ α : W, equivariantEulerFactor (α : ℤ) 0 = 1 := by
    intro α
    simp [equivariantEulerFactor_def]
  have hcc : (∏ α : W, equivariantEulerFactor (α : ℤ) (-(bundleRank F (V α) : ℤ))) *
      (∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    have hterm : (∏ α : W, equivariantEulerFactor (α : ℤ) (-(bundleRank F (V α) : ℤ)) *
        equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) =
        ∏ _α : W, (1 : LaurentPolynomial ℂ) := by
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [← hfactor α (-(bundleRank F (V α) : ℤ)) ((bundleRank F (V α) : ℤ))]
      have hsum : (-(bundleRank F (V α) : ℤ)) + ((bundleRank F (V α) : ℤ)) = 0 := by ring
      rw [hsum, hfactor0]
    rw [hterm]
    simp
  have hcorr : ∀ (m : ℕ) (d : effectiveNumericalCurveClasses F.over.hom)
      (a : Fin m → CohomologyRing F) (k : Fin m → ℕ),
      eulerNormalizationTwistedCorrelator F hW V m d a k =
        (∏ α : W, equivariantEulerFactor (α : ℤ) (-(bundleRank F (V α) : ℤ))) *
          eulerNormalizationWeight F hW V (Multiplicative.ofAdd d) *
          polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k) :=
    fun m d a k => eulerNormalizationTwistedCorrelator_scaling F hW V m d a k
  have hsmul : ∀ X : LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F,
      (∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) • X =
        ((∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) ⊗ₜ[ℂ]
          (1 : CohomologyRing F)) * X := by
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul x y =>
        simp only [TensorProduct.smul_tmul', smul_eq_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add X Y hX hY => rw [smul_add, mul_add, hX, hY]
  have hdual : ∀ i : I, equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i) =
      ((∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) ⊗ₜ[ℂ]
        (1 : CohomologyRing F)) *
        (invTwistCohomologyClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)) := by
    intro i
    rw [equivariantEulerClass_def, hsmul, mul_assoc]
  have hterm : ∀ a : Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × I × ℕ,
      eulerJTerm (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
          (AddMonoidHom.id _) (eulerNormalizationTwistedCorrelator F hW V) φ deg
          (fun i => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)) (fun _ => 1)
          n (t n) a =
        eulerJTerm (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
          (AddMonoidHom.id _)
          (fun m d a k => polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k)) φ deg
          (fun i => invTwistCohomologyClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i))
          (fun d => eulerNormalizationWeight F hW V (Multiplicative.ofAdd d)) n (t n) a := by
    intro a
    exact eulerJTerm_scaling _ _ _ _ _ φ deg _ _ _ _ _
      (∏ α : W, equivariantEulerFactor (α : ℤ) (-(bundleRank F (V α) : ℤ)))
      (∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ)))
      hcc hcorr hdual n (t n) a
  have hsete : {a ∈ JIndex (effectiveNumericalCurveClasses F.over.hom) I |
      eulerJTerm (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (AddMonoidHom.id _)
        (fun m d a k => polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k)) φ deg
        (fun i => invTwistCohomologyClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i))
        (fun d => eulerNormalizationWeight F hW V (Multiplicative.ofAdd d)) n (t n) a ≠ 0} =
      {a ∈ JIndex (effectiveNumericalCurveClasses F.over.hom) I |
      eulerJTerm (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (AddMonoidHom.id _) (eulerNormalizationTwistedCorrelator F hW V) φ deg
        (fun i => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)) (fun _ => 1)
        n (t n) a ≠ 0} := by
    ext a
    simp only [Set.mem_setOf_eq, hterm a]
  rw [hsete]
  exact hfin1

end HodgeAtoms.QRR
