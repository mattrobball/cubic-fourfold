module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.energy_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_germ_stage
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading.api
import Mathlib.Tactic

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Filter Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms.QRR

variable (Z : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf Z.over.left) (h𝒜 : IsAmple Z.over.left 𝒜)
    {J : Type} [Fintype J] [LinearOrder J] (w : J → ℤ) (pos : J → ℕ)
local notation "D" => (effectiveNumericalCurveClasses Z.over.hom)
local notation "ω" => (energyOnEffectiveNumericalClasses Z.over.hom 𝒜)
local notation "R" => (variableRing Z 𝒜 pos w)

include h𝒜 in
/-- At the zero monomial the completed coordinate is the augmentation,
so topological nilpotence forces a zero constant. -/
theorem coefficientRing_coordinate_constant
    (A : R →ₗ[ℂ] ℂ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∀ x f,
      Ideal.Quotient.mk (filtration ω w pos n) f = stageProjection (novikovDegree Z) ω w pos n x →
      A x = (polyBasis D w).repr f ((0,0),(0,∅))) :
    letI := qrrRingUniformSpace Z 𝒜 pos w
    A 1 = 1 ∧ ∀ x, IsTopologicallyNilpotent x → A x = 0 := by
  letI := qrrRingUniformSpace Z 𝒜 pos w
  let z : PolyIndex D w := ((0,0),(0,∅))
  let B := polyBasis D w
  let C := B.coord z
  have bz : B z = 1 := polyBasis_zero w
  have c1 : C 1 = 1 := by rw [← bz]; simp [C]
  have c0 (i : PolyIndex D w) (hi : i ≠ z) : C (B i) = 0 := by
    simp [C, Finsupp.single_apply, hi, Ne.symm hi]
  have bas (i j : PolyIndex D w) : C (B i * B j) = C (B i) * C (B j) := by
    by_cases hi : i = z
    · rw [hi, bz, c1, one_mul, one_mul]
    rw [c0 i hi, zero_mul]
    rcases i with ⟨⟨l,d⟩,m,s⟩
    rcases j with ⟨⟨q,e⟩,u,t⟩
    have hne : (((l,d) + (q,e), (m + u, s ∪ t)) : PolyIndex D w) ≠ z := by
      intro he
      have hl : l + q = 0 := congrArg (fun i : PolyIndex D w => i.1.1) he
      have hd : d + e = 0 := congrArg (fun i : PolyIndex D w => i.1.2) he
      have hm : m + u = 0 := congrArg (fun i : PolyIndex D w => i.2.1) he
      have hs : s ∪ t = ∅ := congrArg (fun i : PolyIndex D w => i.2.2) he
      have hd0 : d = 0 := by
        by_contra h
        have hp := ampleEnergy_pos Z.over.hom 𝒜 h𝒜 d h
        have hn : 0 ≤ ω e := by
          by_cases h' : e = 0
          · simp [h']
          exact (ampleEnergy_pos Z.over.hom 𝒜 h𝒜 e h').le
        have ht := congrArg (fun x => ω x) hd
        rw [map_add, map_zero] at ht
        exact (add_pos_of_pos_of_nonneg hp hn).ne' ht
      have hm0 : m = 0 := by
        ext a
        have h := DFunLike.congr_fun hm a
        simp only [Finsupp.add_apply, Finsupp.zero_apply] at h ⊢
        omega
      apply hi
      exact Prod.ext (Prod.ext (show l = 0 by omega) hd0)
        (Prod.ext hm0 (show s = ∅ from Finset.eq_empty_of_forall_notMem fun a ha => by
          have : a ∈ s ∪ t := Finset.mem_union_left _ ha
          simpa [hs] using this))
    have hh := c0 _ hne
    rcases polyBasis_mul w (l,d) (q,e) m u s t with ⟨_,h|h⟩|h
    · exact (congrArg C h).trans hh
    · exact (congrArg C h).trans (by rw [map_neg, hh, neg_zero])
    · exact (congrArg C h).trans (map_zero C)
  have mul (f g : Poly D w) : C (f * g) = C f * C g := by
    have left (i : PolyIndex D w) : C.comp (LinearMap.mul ℂ _ (B i)) = C (B i) • C := by
      apply B.ext
      exact bas i
    have right : C.comp ((LinearMap.mul ℂ _).flip g) = C g • C := by
      apply B.ext
      intro i
      change C (B i * g) = C g * C (B i)
      exact (LinearMap.congr_fun (left i) g).trans (mul_comm _ _)
    exact (LinearMap.congr_fun right f).trans (mul_comm _ _)
  obtain ⟨N,hN⟩ := hA
  let π := stageProjection (novikovDegree Z) ω w pos N
  have ha : A 1 = 1 := (hN N le_rfl 1 1 (by rw [map_one, map_one])).trans c1
  have hm (x y : R) : A (x*y) = A x * A y := by
    obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (π x)
    obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective (π y)
    rw [hN N le_rfl _ (f*g) (by rw [map_mul, hf, hg, map_mul]),
      hN N le_rfl x f hf, hN N le_rfl y g hg]
    exact mul _ _
  refine ⟨ha, fun x hx => ?_⟩
  have pow (k : ℕ) : A (x ^ k) = A x ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, ha]
    | succ k ih => rw [pow_succ, hm, ih, pow_succ]
  have hev : ∀ᶠ k : ℕ in Filter.atTop, x ^ k ∈ qrrRingFiltration Z 𝒜 pos w (N+1) :=
    hx (qrrRingFiltration_succ_mem_nhds_zero Z 𝒜 pos w N)
  obtain ⟨k,hk⟩ := hev.exists
  have he := (mem_qrrRingFiltration_succ Z 𝒜 pos w (n := N) (a := x^k)).mp hk
  apply eq_zero_of_pow_eq_zero (n := k)
  rw [← pow, hN N le_rfl _ 0 (by rw [map_zero, he]), map_zero]
  rfl

end HodgeAtoms.QRR
