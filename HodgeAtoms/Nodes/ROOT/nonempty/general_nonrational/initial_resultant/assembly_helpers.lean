module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.resultant_monic_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.resultant_of_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

namespace HodgeAtoms

/-- If a ring map from a commutative ring to a field sends monic polynomials `g` and `f` of
degrees `a` and `b` to `T^a` and `(T - c)^b` with `c ≠ 0`, then the resultant of `g` and `f`
specializes to `(-c)^(a*b)` and is nonzero. -/
theorem resultant_specialized
    {S K : Type*} [CommRing S] [Field K] (ev : S →+* K)
    (g f : Polynomial S) (a b : ℕ) (c : K) (hc : c ≠ 0)
    (hg : Polynomial.Monic g) (hf : Polynomial.Monic f)
    (hgdeg : g.natDegree = a) (hfdeg : f.natDegree = b)
    (hpe : g.map ev = Polynomial.X ^ a) (hqe : f.map ev = (Polynomial.X - Polynomial.C c) ^ b) :
    (g.map ev = Polynomial.X ^ a) ∧ (f.map ev = (Polynomial.X - Polynomial.C c) ^ b) ∧
      c ≠ 0 ∧ ev (Polynomial.resultant g f) = (-c) ^ (a * b) ∧
      Polynomial.resultant g f ≠ 0 := by
  refine ⟨hpe, hqe, hc, ?_, ?_⟩
  · obtain ⟨hgdeg', hfdeg', hres⟩ := HodgeAtoms.resultant_monic_map ev hg hf
    rw [hpe, hqe, Polynomial.natDegree_X_pow] at hres
    rw [← hgdeg, ← hfdeg]
    rw [hres]
    have hc0 : (((Polynomial.X - Polynomial.C c) ^ b : Polynomial K)).coeff 0 = (-c) ^ b := by
      simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [Polynomial.resultant_X_pow_left _ _ _ le_rfl, hc0, ← hgdeg, ← hfdeg, ← pow_mul,
      Nat.mul_comm]
  · exact HodgeAtoms.resultant_ne_zero_of_specialization ev hg hf hc hpe hqe

/-- Package the composite constant-term ring homomorphism from a multivariable power series
ring over Novikov series to the Laurent series field. -/
theorem exists_constant_term_ring_hom {M K I : Type*} [AddCommMonoid M] [CommRing K] [Finite I]
    (e : M →+ ℝ) (positive : ∀ m : M, m ≠ 0 → 0 < e m) :
    ∃ qQ : MvPowerSeries I (TauCeti.NovikovSeries K M e) →+* K,
      ∀ s, qQ s = (MvPowerSeries.coeff 0 s).coeff 0 := by
  obtain ⟨q0, qT, qQ, hq0, hqT, hqQ, hqQeq⟩ :=
    constant_term_ring_hom (M := M) (K := K) (I := I) e positive
  exact ⟨qQ, hqQ⟩

end HodgeAtoms

