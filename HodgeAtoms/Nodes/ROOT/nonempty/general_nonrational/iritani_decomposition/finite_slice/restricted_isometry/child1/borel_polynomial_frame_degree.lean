module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.AlgebraTower

public noncomputable section

open CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Restrict a homogeneous polynomial frame to a complex basis and test
its coordinates against projection to a single cohomological degree. -/
@[blueprint "borel_polynomial_frame_degree"]
theorem borelPolynomialFrameDegree (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {ι : Type} :
    let H := BorelCohomologyRing Y ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∀ (b : Module.Basis ι (Polynomial ℂ) H) (d : ι → ℕ),
      (∀ i k, k ≠ d i → (b i) k = 0) →
      ∀ q (x : borelCohomology (ModuleCat.of ℂ ℂ) Y q) i n,
        d i + 2 * n ≠ q → (b.repr (DirectSum.of _ q x) i).coeff n = 0 := by
  classical
  intro H
  let L := borelLambda Y ℂ
  let _ : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ) L).toRingHom
  intro b d hb q x i n hne
  let V : ℕ → Type := fun j => borelCohomology (ModuleCat.of ℂ ℂ) Y j
  have hL : ∃ a : V 2, L = DirectSum.of V 2 a := by
    dsimp only [L]
    rw [borelLambda.eq_def]
    exact ⟨_, rfl⟩
  have hsmul (p : Polynomial ℂ) (y : H) :
      p • y = Polynomial.aeval L p * y := rfl
  let _ : IsScalarTower ℂ (Polynomial ℂ) H := IsScalarTower.of_algebraMap_smul fun c y => by
    rw [hsmul, AlgHom.commutes, Algebra.smul_def]
  let B := (Polynomial.basisMonomials ℂ).smulTower b
  have hpow (j : ι) (m : ℕ) :
      ∃ a : V (d j + 2 * m), L ^ m * b j = DirectSum.of V _ a := by
    induction m with
    | zero =>
      rw [pow_zero, one_mul]
      change ∃ a : V (d j), b j = DirectSum.of V (d j) a
      refine ⟨b j (d j), ?_⟩
      ext k : 1
      by_cases hk : k = d j
      · subst k
        rw [DirectSum.of_eq_same]
      · rw [hb j k hk, DirectSum.of_eq_of_ne _ _ _ hk]
    | succ m ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨l, hl⟩ := hL
      rw [pow_succ', mul_assoc, ha, hl, DirectSum.of_mul_of,
        show d j + 2 * (m + 1) = 2 + (d j + 2 * m) by omega]
      exact ⟨_, rfl⟩
  have hB (t : ℕ × ι) : ∃ a : V (d t.2 + 2 * t.1), B t = DirectSum.of V _ a := by
    dsimp only [B]
    rw [Module.Basis.smulTower_apply, Polynomial.coe_basisMonomials]
    simp only [← Polynomial.X_pow_eq_monomial, hsmul, map_pow, Polynomial.aeval_X]
    exact hpow t.2 t.1
  let π := DirectSum.lof ℂ ℕ V q ∘ₗ DirectSum.component ℂ ℕ V q
  have he : B.coord (n, i) ∘ₗ π = 0 := by
    apply B.ext
    intro t
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    obtain ⟨a, ha⟩ := hB t
    by_cases ht : d t.2 + 2 * t.1 = q
    · have hπ : π (B t) = B t := by
        rw [ha]
        subst q
        simp only [π, LinearMap.comp_apply, ← DirectSum.lof_eq_of ℂ,
          DirectSum.component.lof_self]
      have hti : t ≠ (n, i) := fun h => hne (by subst t; exact ht)
      rw [hπ, Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_right hti]
    · have hπ : π (B t) = 0 := by
        rw [ha]
        simp [π, ← DirectSum.lof_eq_of ℂ, DirectSum.component.of, ht]
      rw [hπ, map_zero]
  have hz := LinearMap.congr_fun he (DirectSum.lof ℂ ℕ V q x)
  simp only [π, LinearMap.comp_apply, DirectSum.component.lof_self, LinearMap.zero_apply,
    Module.Basis.coord_apply, B, Module.Basis.smulTower_repr] at hz
  exact hz

end HodgeAtoms
