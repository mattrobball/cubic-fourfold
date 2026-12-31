module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import Mathlib.RingTheory.LaurentSeries

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.ruling
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.coordinate
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.vectors
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
namespace HodgeAtoms
open QRR

section

variable (Z : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom]
    (𝒜 : InvertibleSheaf Z.over.left) (h𝒜 : IsAmple Z.over.left 𝒜)
    {J : Type} [Fintype J] [LinearOrder J]
    (degree : J → ℕ)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))

local notation "D" => (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z))
local notation "H" => (CohomologyRing Z)
local notation "ω" => (energyOnEffectiveNumericalClasses (SmoothProjectiveComplexVariety.structureMap Z) 𝒜)
local notation "wt" => (bulkWeightOfFinset degree U)
local notation "pos" => (bulkPos (U := U))

local notation "Coeff" => (variableRing Z 𝒜 pos wt)

include h𝒜 in
/-- Read the homogeneous, normalized primary and regular coordinates at every
effective monomial of the finite alphabet. -/
theorem masterCenterGaussian_factors
    {M : ℕ} [NeZero M] (φ : Module.Basis (Fin M) ℂ H)
    (deg : Fin M → ℕ) (cls : ∀ i, cohomologyPart Z (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart Z) (deg i) (cls i))
    (u : Fin M) (hu : deg u = 0) (hone : φ u = 1) :
    letI := qrrRingSupercommutative Z 𝒜 pos wt
    letI := qrrRingUniformSpace Z 𝒜 pos wt
    letI := qrrRingIsUniformAddGroup Z 𝒜 pos wt
    letI := qrrRingIsTopologicalRing Z 𝒜 pos wt
    ∀ (x : Fin M → Coeff) (w : ℕ → Fin M → Coeff),
      (∀ a, x a ∈ SupercommutativeRing.grading (A := Coeff)
        (2 - (deg a : ℤ), -(deg a : ZMod 2))) ∧
      (∀ a, IsTopologicallyNilpotent (x a)) ∧
      (∀ (k : ℕ) a, w k a ∈ SupercommutativeRing.grading (A := Coeff)
        (-(deg a : ℤ) - 2 * (k : ℤ), -(deg a : ZMod 2))) ∧
      (∀ k a, IsTopologicallyNilpotent (w k a - (if k = 0 ∧ a = u then 1 else 0))) ∧
      (∀ V ∈ nhds (0 : Coeff), {j : ℕ × Fin M | w j.1 j.2 ∉ V}.Finite) →
        ∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (1 : H) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m,
          let total := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) *
              (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
          (∀ a : ℕ, (a : ℤ) + total ≠ 2 → (t x m) a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + total ≠ 0 → ((v x m).coeff n) a = 0)) ∧
        (∀ (d : D) (L : ℕ) (b : Fin M)
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ rep : Poly D wt,
            Ideal.Quotient.mk (filtration ω wt pos n) rep =
              stageProjection (novikovDegree Z) ω wt pos n (x b) →
            (polyBasis D wt).repr rep ((L,d),(a,s)) = φ.repr (t (d,L) m) b) ∧
        (∀ (d : D) (L : ℕ) (k : ℕ) (b : Fin M)
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ rep : Poly D wt,
            Ideal.Quotient.mk (filtration ω wt pos n) rep =
              stageProjection (novikovDegree Z) ω wt pos n (w k b) →
            (polyBasis D wt).repr rep ((L,d),(a,s)) = φ.repr ((v (d,L) m).coeff k) b) := by
  classical
  letI := qrrRingSupercommutative Z 𝒜 pos wt
  letI := qrrRingUniformSpace Z 𝒜 pos wt
  letI := qrrRingIsUniformAddGroup Z 𝒜 pos wt
  letI := qrrRingIsTopologicalRing Z 𝒜 pos wt
  intro x w h
  obtain ⟨hx, hx0, hw, hw0, _⟩ := h
  obtain ⟨A, ⟨h1,h0⟩, hbad, hd, hc⟩ := masterCenterGaussian_coordinate Z 𝒜 h𝒜 degree U
  let T (x : D × ℤ) (m : ↥U →₀ ℕ) := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) *
              (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
  have ex (d : D × ℤ) (m : ↥U →₀ ℕ) :=
    masterCenterGaussian_vectors Z φ deg cls hcls (T d m)
      (fun i => A d m (x i)) (fun k i => A d m (w k i))
      (fun i => hd d m _ _ _ (hx i)) (fun k i => hd d m _ _ _ (hw k i))
  choose t v ht hv htdeg hvdeg using ex
  have extH {a b : H} (e : ∀ i, φ.repr a i = φ.repr b i) : a = b :=
    φ.repr.injective (Finsupp.ext e)
  refine ⟨t, v, extH fun i => ?_, ?_, ?_, fun d m => ⟨htdeg d m, hvdeg d m⟩, ?_, ?_⟩
  · rw [ht, h0 _ (hx0 i), map_zero, Finsupp.zero_apply]
  · apply Polynomial.ext
    intro k
    refine extH fun i => ?_
    have eq := h0 _ (hw0 k i)
    rw [map_sub, sub_eq_zero] at eq
    rw [hv, eq, Polynomial.coeff_C]
    by_cases hk : k = 0
    · by_cases hi : i = u
      · subst i
        simp [hk, h1, ← hone, φ.repr_self]
      · simp [hk, hi, ← hone, φ.repr_self, Finsupp.single_apply, Ne.symm hi]
    · simp [hk]
  · intro d m h
    constructor
    · exact extH fun i => by rw [ht, hbad d m h, map_zero]; rfl
    · apply Polynomial.ext
      intro k
      exact extH fun i => by rw [hv, hbad d m h, Polynomial.coeff_zero, map_zero]; rfl
  · intro d L b m a s ha hs
    obtain ⟨N,hN⟩ := hc d L m a s ha hs
    exact ⟨N, fun n hn rep he => (hN n hn _ rep he).trans (ht _ _ b).symm⟩
  · intro d L k b m a s ha hs
    obtain ⟨N,hN⟩ := hc d L m a s ha hs
    exact ⟨N, fun n hn rep he => (hN n hn _ rep he).trans (hv _ _ k b).symm⟩

end
end HodgeAtoms
