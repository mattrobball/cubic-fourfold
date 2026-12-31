module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.map_subst

public section
namespace HodgeAtoms
universe u

/-- Products of exponentials of series without constant terms agree coefficientwise
after mapping into a common algebra whenever their exponent coefficients agree there. -/
theorem coeff_prod_exp_subst_congr {ι : Type*} [Fintype ι] {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C]
    (f : A →ₐ[ℚ] C) (g : B →ₐ[ℚ] C) (a : ι → ℕ → A) (b : ι → ℕ → B)
    (ha : ∀ i, a i 0 = 0) (hb : ∀ i, b i 0 = 0)
    (h : ∀ i k, k ≠ 0 → f (a i k) = g (b i k)) (j : ℕ) :
    f (PowerSeries.coeff j (∏ i, (PowerSeries.exp ℚ).subst (PowerSeries.mk (a i)))) =
    g (PowerSeries.coeff j (∏ i, (PowerSeries.exp ℚ).subst (PowerSeries.mk (b i)))) := by
  change f.toRingHom _ = g.toRingHom _
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map,
    map_prod (PowerSeries.map f.toRingHom), map_prod (PowerSeries.map g.toRingHom)]
  refine congrArg (PowerSeries.coeff j) (Finset.prod_congr rfl fun i _ => ?_)
  have hmap : PowerSeries.map f.toRingHom (PowerSeries.mk (a i)) =
      PowerSeries.map g.toRingHom (PowerSeries.mk (b i)) := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · rw [hk, ha, hb, map_zero, map_zero]
    exact h i k hk
  have h1 := powerSeries_map_subst_genQ f.toRingHom (RingHom.id ℚ)
    (fun x => f.commutes x) (PowerSeries.mk (a i))
    (by rw [PowerSeries.constantCoeff_mk, ha]) (PowerSeries.exp ℚ)
  have h2 := powerSeries_map_subst_genQ g.toRingHom (RingHom.id ℚ)
    (fun x => g.commutes x) (PowerSeries.mk (b i))
    (by rw [PowerSeries.constantCoeff_mk, hb]) (PowerSeries.exp ℚ)
  rw [hmap] at h1
  exact h1.trans h2.symm

end HodgeAtoms
