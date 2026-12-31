module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import Mathlib.Algebra.Polynomial.Coeff
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight

public section

open scoped DirectSum Classical
open CategoryTheory
namespace HodgeAtoms

/-- Restriction of a sum of completed projection values to the finite slice preserves
the total weight and excludes repeated odd variables. -/
theorem restrictedProjection_weight
    {F L J K : Type} [TopologicalSpace F] [LinearOrder J] [LinearOrder K] [Fintype K]
    {allowed : L × ℤ → Prop} {weight : L × ℤ → ℤ} {bulk : J → ℤ} {w : ℤ}
    (p : K → ZMod 2) (c : K → J →₀ ℂ) (b : K → ℤ)
    (hc : ∀ i j, c i j ≠ 0 → bulk j = b i)
    (s : Finset ℕ)
    (v : ℕ → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
    (hv : ∀ i ∈ s, v i ∈ fourierTargetPositivePiece F L J allowed weight bulk w)
    (l : L × ℤ) (m : K →₀ ℕ) (z q : ℕ)
    (hn : ((finiteSliceRestrictionCoefficient p c (fun μ => ∑ i ∈ s, v i l μ) m).coeff z) q ≠ 0) :
    TauCeti.OddSquarefree p m ∧
      weight l + m.sum (fun i a => (a : ℤ) * b i) + 2 * (z : ℤ) + q = w := by
  classical
  constructor
  · by_contra h
    rw [finiteSliceRestrictionCoefficient_eq_zero_of_not_oddSquarefree _ _ _ _ h,
      Polynomial.coeff_zero] at hn
    exact hn rfl
  let H (d : ℕ) : Type := (TopCat.of F).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d
  let coeff := (Polynomial.lcoeff (OrdinaryCohomologyRing F ℂ) z).restrictScalars ℂ
  let φ := (DirectSum.component ℂ ℕ H q).comp coeff
  obtain ⟨μ, hμ, he⟩ := finiteSliceRestrictionCoefficient_exists_term_weight φ p c
    (fun μ => ∑ i ∈ s, v i l μ) m bulk b hc hn
  rw [map_sum] at hμ
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [← he]
  exact (mem_fourierTargetPositivePiece_iff.mp (hv i hi)).2.2 l μ z q hne

end HodgeAtoms
