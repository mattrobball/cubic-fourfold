module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.order
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.DirectSum.Module
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra

public section

namespace HodgeAtoms

/-- One non-leading convolution term is homogeneous: its coefficient of `z^k`
has zero component in every cohomological degree `n` other than the degree
dictated by the weight of the target, when the scalar factor is homogeneous
of the complementary weight and the input factor is homogeneous. -/
theorem fourierChamberScalarBasis_term_component_eq_zero
    {F : Type} [TopologicalSpace F]
    {L J : Type*} [AddCommGroup L] [LinearOrder J] {theta : J → ℤ} {deg : L → ℤ}
    {w di : ℤ} {l1 l2 l : L} {m1 m2 m : J →₀ ℕ}
    (hl : l1 + l2 = l) (hm : m1 + m2 = m) (hdeg : deg l1 + deg l2 = deg l)
    (p : Polynomial ℂ)
    (hp : ∀ k1, (p.coeff k1) ≠ 0 →
      deg l1 + m1.sum (fun j e => (e : ℤ) * theta j) + 2 * (k1 : ℤ) = w - di)
    (q : Polynomial (OrdinaryCohomologyRing F ℂ))
    (hq : ∀ k2 n, ((q.coeff k2) n) ≠ 0 →
      deg l2 + m2.sum (fun j e => (e : ℤ) * theta j) + 2 * (k2 : ℤ) + (n : ℤ) = di)
    {k n : ℕ}
    (hn : (n : ℤ) ≠ w - deg l - m.sum (fun j e => (e : ℤ) * theta j) - 2 * (k : ℤ)) :
    (((bulkKoszulSign theta
      (m1.toMultiset.sort ++ m2.toMultiset.sort).get) •
      (p.map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ)) * q)).coeff k) n = 0 := by
  classical
  have hbulk : m.sum (fun j e => (e : ℤ) * theta j) =
      m1.sum (fun j e => (e : ℤ) * theta j) +
        m2.sum (fun j e => (e : ℤ) * theta j) := by
    rw [← hm]
    refine Finsupp.sum_add_index' (fun j => by simp) (fun j a b => by simp [add_mul])
  have hsmul : ∀ (s : ℤ) (t : Polynomial (OrdinaryCohomologyRing F ℂ)),
      ((s • t).coeff k) n = s • ((t.coeff k) n) := by
    intro s t
    rw [Polynomial.coeff_smul, DFinsupp.zsmul_apply]
  have hscalar : ∀ (c : ℂ) (y : OrdinaryCohomologyRing F ℂ),
      (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c * y) n = c • (y n) := by
    intro c y
    have hmul : algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c * y = c • y := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hmul]
    exact DFinsupp.smul_apply c y n
  rw [hsmul]
  have h0 : (((p.map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ)) * q).coeff k) n) = 0 := by
    rw [Polynomial.coeff_mul]
    have hsumcomp : ((∑ x ∈ Finset.antidiagonal k,
        (p.map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ))).coeff x.1 *
          (q.coeff x.2)) n) =
        ∑ x ∈ Finset.antidiagonal k,
          (((p.map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ))).coeff x.1 *
            (q.coeff x.2)) n) := by
      simp [DirectSum.apply_eq_component, map_sum]
    rw [hsumcomp]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [Polynomial.coeff_map, hscalar]
    by_cases hp0 : (p.coeff x.1) = 0
    · simp [hp0]
    · by_cases hq0 : ((q.coeff x.2) n) = 0
      · simp [hq0]
      · exfalso
        apply hn
        have hpeq := hp x.1 hp0
        have hqeq := hq x.2 n hq0
        have hkcast : (k : ℤ) = (x.1 : ℤ) + (x.2 : ℤ) := by exact_mod_cast hx.symm
        linarith
  rw [h0, smul_zero]

end HodgeAtoms
