module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_power
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.additive_lift.api

public section

open AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

universe u
local notation "CH" X:max => (equivariantChowTotalModule X : Type _)

/-- Rescale all component lifts in a cleared rank-one Chow identity, leaving
a pure power of the coordinate character acting on both sides. -/
theorem bigJFixed_clear_one {k : Type u} [Field k] {C : Type*} [Fintype C]
    (X : AffineEquivariantDMStack k 1) (F : C → AffineEquivariantDMStack k 1)
    (p : ∀ c, CH (F c) →ₗ[ℚ] CH X)
    (v : CH X) (x : ∀ c, LocalizedEquivariantChow (F c))
    (s : equivariantChowDenominators.{u} 1) (y : ∀ c, CH (F c))
    (hy : ∀ c, (algebraMap (EquivariantChowCoefficients.{u} 1)
      (Localization (equivariantChowDenominators.{u} 1))) s.val • x c =
        LocalizedEquivariantChow.tmul (F c) 1 (y c))
    (h : equivariantOpCap X (equivariantChowCoefficientMap X s.val) v = ∑ c, p c (y c)) :
    let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    ∃ (m : ℕ) (z : ∀ c, CH (F c)),
      (∀ c, (algebraMap (EquivariantChowCoefficients.{u} 1)
        (Localization (equivariantChowDenominators.{u} 1))) (g ^ m) • x c =
          LocalizedEquivariantChow.tmul (F c) 1 (z c)) ∧
      (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ m) v = ∑ c, p c (z c) := by
  intro g
  obtain ⟨m, q, hq, hs⟩ := bigJFixed_character_power s
  let a := algebraMap ℚ (EquivariantChowCoefficients.{u} 1) q⁻¹
  have ha : g ^ m = a * s.val := by
    rw [hs, ← Algebra.smul_def, inv_smul_smul₀ hq]
  let cap (Z : AffineEquivariantDMStack k 1) :=
    (equivariantOpCap Z).comp (equivariantChowCoefficientMap Z)
  have scale (Z : AffineEquivariantDMStack k 1) (z : CH Z) : cap Z a z = q⁻¹ • z := by
    unfold a
    rw [(cap Z).commutes, Module.algebraMap_end_apply]
  refine ⟨m, fun c => q⁻¹ • y c, fun c => ?_, ?_⟩
  · dsimp only
    rw [ha, map_mul, mul_smul, hy, ← scale (F c) (y c)]
    exact (LocalizedEquivariantChow.smul_tmul (F c) _ 1 (y c)).trans
      (LocalizedEquivariantChow.tmul_algebraMap (F c) a 1 (y c))
  · change (cap X g ^ m) v = _
    rw [← map_pow, ha, map_mul, mul_apply_eq_comp, scale]
    change cap X s.val v = _ at h
    simp only [h, Finset.smul_sum, map_smul]

end HodgeAtoms
