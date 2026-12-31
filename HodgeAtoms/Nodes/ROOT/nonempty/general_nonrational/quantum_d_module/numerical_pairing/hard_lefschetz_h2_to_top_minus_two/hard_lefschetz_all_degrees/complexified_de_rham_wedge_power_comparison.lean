module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.complexified_de_rham_wedge_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power.api

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff DirectSum

namespace HodgeAtoms

/-- Iterated left wedge by a real class of degree two compares to left cup by a cup power. -/
@[blueprint "complexified_de_rham_wedge_power_comparison"]
theorem complexifiedDeRhamWedgePower_comparison
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (q k r : ℕ) (h : 2 * k + q = r) :
    letI : IsManifold 𝓘(ℝ, E) 2 Y := IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
    ∀ (a : TauCeti.deRhamCohomology 𝓘(ℝ, E) Y 2)
      (b : TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) Y q),
      complexDeRhamComparison 𝓘(ℝ, E) Y r
          (LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) Y)
            h (complexifiedDeRhamWedgePower 2 q a k b)) =
        (TopCat.of Y).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * k) q r h
          ((singularCohomologyCupPower (TopCat.of Y) (complexDeRhamComparison 𝓘(ℝ, E) Y 2
            (TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, E) 2 a))).1 k)
          (complexDeRhamComparison 𝓘(ℝ, E) Y q b) := by
  intro a b
  let _ : IsManifold 𝓘(ℝ, E) 2 Y := IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
  let I := 𝓘(ℝ, E)
  let T := TopCat.of Y
  let H : ℕ → Type := fun n => T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
  let cmp := complexDeRhamComparison I Y
  let ca := cmp 2 (TauCeti.complexDeRhamCohomology.ofReal I 2 a)
  have cast {s t : ℕ} (hs : s = t) (x : TauCeti.complexDeRhamCohomology I Y s) :
      DirectSum.of H t (cmp t (LinearEquiv.cast (R := ℂ)
        (M := TauCeti.complexDeRhamCohomology I Y) hs x)) =
        DirectSum.of H s (cmp s x) := by
    subst t
    exact Eq.refl _
  have prod {i j l : ℕ} (hl : i + j = l) (x : H i) (y : H j) :
      DirectSum.of H l (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom i j l hl x y) =
        DirectSum.of H i x * DirectSum.of H j y := by
    subst l
    exact ((singularCohomologyCupAlgebra T ℂ).1 i j x y).symm
  have step (n : ℕ) :
      DirectSum.of H (2 * n + q)
        (cmp (2 * n + q) (complexifiedDeRhamWedgePower 2 q a n b)) =
      DirectSum.of H 2 ca ^ n * DirectSum.of H q (cmp q b) := by
    induction n with
    | zero =>
      rw [(complexifiedDeRhamWedgePower_apply 2 q a b).1, pow_zero, one_mul]
      exact cast (Nat.zero_add q).symm b
    | succ n ih =>
      have hn : 2 + (2 * n + q) = 2 * (n + 1) + q := by omega
      rw [(complexifiedDeRhamWedgePower_apply 2 q a b).2 n]
      refine (cast hn (complexifiedDeRhamWedge 2 (2 * n + q) a
        (complexifiedDeRhamWedgePower 2 q a n b))).trans ?_
      dsimp only [cmp]
      rw [complexifiedDeRhamWedge_comparison (E := E) Y, prod, pow_succ', mul_assoc]
      exact congrArg (DirectSum.of H 2 ca * ·) ih
  apply DirectSum.of_injective (β := H) r
  refine (cast h _).trans ((step k).trans ?_)
  rw [prod, (singularCohomologyCupPower T ca).2.2.2.1 k]

end HodgeAtoms
