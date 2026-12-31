module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.complexified_de_rham_wedge_power_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff DirectSum

namespace HodgeAtoms

/-- Scaled iterated left wedge by a real class of degree two compares to a scalar multiple
of left cup by a cup power. -/
@[blueprint "complexified_de_rham_wedge_power_comparison_smul"]
theorem complexifiedDeRhamWedgePower_comparison_smul
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (q k r : ℕ) (h : 2 * k + q = r) :
    letI : IsManifold 𝓘(ℝ, E) 2 Y := IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
    ∀ (m : ℂ)
      (x : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (a : TauCeti.deRhamCohomology 𝓘(ℝ, E) Y 2)
      (b : TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) Y q),
      complexDeRhamComparison 𝓘(ℝ, E) Y 2
          (TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, E) 2 a) = m • x →
      complexDeRhamComparison 𝓘(ℝ, E) Y r
          (LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) Y)
            h (complexifiedDeRhamWedgePower 2 q a k b)) =
        m ^ k • (TopCat.of Y).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * k) q r h
          ((singularCohomologyCupPower (TopCat.of Y) x).1 k)
          (complexDeRhamComparison 𝓘(ℝ, E) Y q b) := by
  intro m x a b hm
  let _ : IsManifold 𝓘(ℝ, E) 2 Y := IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
  let T := TopCat.of Y
  have hpow : ∀ n : ℕ, (singularCohomologyCupPower T (m • x)).1 n =
      m ^ n • (singularCohomologyCupPower T x).1 n := by
    intro n
    induction n with
    | zero =>
      rw [(singularCohomologyCupPower T (m • x)).2.1,
        (singularCohomologyCupPower T x).2.1]
      simp
    | succ n ih =>
      rw [(singularCohomologyCupPower T (m • x)).2.2.1 n, ih,
        (singularCohomologyCupPower T x).2.2.1 n]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, pow_succ]
      rw [mul_comm m (m ^ n)]
  rw [complexifiedDeRhamWedgePower_comparison (E := E) Y q k r h a b, hm, hpow k]
  rw [map_smul, LinearMap.smul_apply]

end HodgeAtoms
