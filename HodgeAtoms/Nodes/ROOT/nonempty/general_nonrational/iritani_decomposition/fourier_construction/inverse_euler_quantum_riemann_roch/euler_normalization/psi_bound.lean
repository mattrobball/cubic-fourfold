module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

/-- Psi-power bound for the Euler-normalized twisted correlator: if the total psi power
`∑ i, k i` exceeds the sum over the represented classes of the positive parts of their virtual
dimensions, every fixed-class summand vanishes, so the correlator is zero. -/
theorem eulerNormalizationTwistedCorrelator_eq_zero_of_sum_gt
    (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (m : ℕ)
    (d : effectiveNumericalCurveClasses F.over.hom)
    (a : Fin m → CohomologyRing F) (k : Fin m → ℕ)
    (h : ((∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (Stack.gwVirtualDimension F m β).toNat : ℕ) : ℤ) < ∑ i, (k i : ℤ)) :
    eulerNormalizationTwistedCorrelator F hW V m d a k = 0 := by
  rw [eulerNormalizationTwistedCorrelator_def]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hle1 : Stack.gwVirtualDimension F m β ≤
      ((Stack.gwVirtualDimension F m β).toNat : ℤ) := by omega
  have hle2nat : (Stack.gwVirtualDimension F m β).toNat ≤
      ∑ β' ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (Stack.gwVirtualDimension F m β').toNat :=
    Finset.single_le_sum (f := fun β' => (Stack.gwVirtualDimension F m β').toNat)
      (fun β' _ => Nat.zero_le _) hβ
  have hle2 : ((Stack.gwVirtualDimension F m β).toNat : ℤ) ≤
      ((∑ β' ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (Stack.gwVirtualDimension F m β').toNat : ℕ) : ℤ) := by
    exact_mod_cast hle2nat
  have hlt : Stack.gwVirtualDimension F m β < ∑ i, (k i : ℤ) := by omega
  rw [eulerTwistedCorrelatorFixedClass_def,
    qrrTwistedCorrelator_fst_eq_zero_of_lt_sum F hW V m k β a hlt]
  simp

/-- Abstract form of the insertion vanishing used below, quantified over the energy function
so that it applies at whichever form of the energy the goal carries. -/
theorem insertLaurentClass_eq_zero_of_eq_zero {Γ' J H : Type} [AddCommMonoid Γ'] [LinearOrder J]
    [AddCommGroup H] [Module ℂ H] (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n k₀ : ℕ)
    (D : LaurentPolynomial ℂ ⊗[ℂ] H) :
    insertLaurentClass ω' degx pos n k₀ 0 D = 0 := by
  induction D using TensorProduct.inductionOn with
  | tmul u h =>
      rw [insertLaurentClass_tmul]
      simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- Psi-power cutoff for an `eulerJTerm` with the Euler-normalized twisted correlator: if the
total psi power of the insertions (the `k j` together with the final `k₀`) exceeds the bound
of the previous lemma at arity `m + 1` and class `d`, the stage correlator inside the term
is zero, hence the term vanishes. -/
theorem eulerJTerm_eq_zero_of_sum_gt (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F)
    (novikovWeight : effectiveNumericalCurveClasses F.over.hom → LaurentPolynomial ℂ)
    (n m : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin m → ℕ) (i : I) (k₀ : ℕ)
    (t : EulerLoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (CohomologyRing F) n)
    (h : ((∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (Stack.gwVirtualDimension F (m + 1) β).toNat : ℕ) : ℤ) <
      (∑ j, (k j : ℤ)) + (k₀ : ℤ)) :
    eulerJTerm (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (AddMonoidHom.id _) (eulerNormalizationTwistedCorrelator F hW V) φ deg dualClass
        novikovWeight n t ⟨m, d, k, i, k₀⟩ = 0 := by
  have hsum : ∑ j : Fin (m + 1), ((Fin.snoc (α := fun _ => ℕ) k k₀) j : ℤ) =
      (∑ j, (k j : ℤ)) + (k₀ : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hcorr0 : ∀ (a : Fin (m + 1) → CohomologyRing F),
      eulerNormalizationTwistedCorrelator F hW V (m + 1) d a (Fin.snoc k k₀) = 0 :=
    fun a => eulerNormalizationTwistedCorrelator_eq_zero_of_sum_gt F hW V (m + 1) d a
      (Fin.snoc k k₀) (by rw [hsum]; exact h)
  have hCorr : ∀ {Γ' : Type} [AddCommMonoid Γ'] (ω' : Γ' → ℝ) (degΓ' : Γ' →+ ℤ)
      (tins : Fin (m + 1) → EulerStage ω' degx pos n ⊗[ℂ] CohomologyRing F),
      eulerStageCorrelator ω' degx pos degΓ' (eulerNormalizationTwistedCorrelator F hW V) φ deg
        n d tins (Fin.snoc k k₀) = 0 := by
    intro Γ' _ ω' degΓ' tins
    rw [eulerStageCorrelator_def]
    refine Finset.sum_eq_zero fun idx _ => ?_
    simp [hcorr0]
  simp only [eulerJTerm_def]
  rw [hCorr]
  simp only [mul_zero, map_zero]
  exact insertLaurentClass_eq_zero_of_eq_zero _ _ _ _ _ _

end HodgeAtoms.QRR
