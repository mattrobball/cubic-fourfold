module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.complexified_de_rham_wedge_power_comparison_smul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import Mathlib.CategoryTheory.Monoidal.Category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology

public section

open CategoryTheory AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **Clause assembly.** If the comparison image of the complexification of a real
degree-two class `a` is `m` times a singular class `x`, the comparison image of a
complex class `b` is `bx`, and the Kronecker pairing of the cast iterated
complexified wedge power of `a` applied to `b` against a fundamental class is `RHS`,
then `m^k` times the Kronecker pairing of the cup product of the `k`-th cup power of
`x` (through the given cup operation and power operation) with `bx`, cast to the top
degree, against the fundamental class is `RHS`. -/
theorem singPairingEqIntegral_clause_assembly
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    {q k r : ℕ} (hd : 2 * k + q = r)
    (m : ℂ)
    (x : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (a : TauCeti.deRhamCohomology 𝓘(ℝ, E) Y 2)
    (b : TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) Y q)
    (bx : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
    (fundamentalC : AlgebraicTopology.Singular.Homology ℂ (TopCat.of Y) r)
    (cupC : ∀ {a b : ℕ},
      (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a →
      (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b →
      (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (a + b))
    (omegaPower : ∀ a : ℕ,
      (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * a))
    (hcup : ∀ {a b : ℕ}
      (u : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)
      (v : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b),
      cupC u v = (TopCat.of Y).singularCup ℂ
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom a b (a + b) rfl u v)
    (hωpowk : omegaPower k = (HodgeAtoms.singularCohomologyCupPower (TopCat.of Y) x).1 k)
    (hm1 : HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y 2
      (TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, E) 2 a) = m • x)
    (hb : HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y q b = bx)
    {RHS : ℂ}
    (hfin : ((TopCat.of Y).singularKronecker ℂ r
      (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y r
        (LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) Y) hd
          (HodgeAtoms.complexifiedDeRhamWedgePower 2 q a k b)))).hom fundamentalC = RHS) :
    (m ^ k * ((TopCat.of Y).singularKronecker ℂ r
      (show (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r from by
        rw [← hd]
        exact cupC (omegaPower k) bx)).hom fundamentalC = RHS) := by
  let T := TopCat.of Y
  let H : ℕ → Type := fun k =>
    T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  have hshow : (show H r from by
        rw [← hd]
        exact cupC (omegaPower k) bx) =
      Eq.mpr (congrArg H hd.symm) (cupC (omegaPower k) bx) := rfl
  have hcupk : cupC (omegaPower k) bx =
      T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
        (2 * k) q (2 * k + q) rfl
        ((HodgeAtoms.singularCohomologyCupPower T x).1 k) bx := by
    rw [hcup, hωpowk]
  have hcastCup : ∀ {a b : ℕ} (hh : a + q = b) (x' : H a) (y : H q),
      T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom a q b hh x' y =
      Eq.mpr (congrArg H hh.symm)
        (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom a q (a + q) rfl x' y) := by
    intro a b hh x' y
    cases hh
    rfl
  have hclass : (show H r from by
        rw [← hd]
        exact cupC (omegaPower k) bx) =
      T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
        (2 * k) q r hd
        ((HodgeAtoms.singularCohomologyCupPower T x).1 k)
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y q b) := by
    rw [hshow, hcupk, hb]
    exact (hcastCup hd _ _).symm
  have hcomp := HodgeAtoms.complexifiedDeRhamWedgePower_comparison_smul
    (E := E) (Y := Y) q k r hd m x a b hm1
  have hpair : m ^ k *
      (T.singularKronecker ℂ r
        (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
          (2 * k) q r hd
          ((HodgeAtoms.singularCohomologyCupPower T x).1 k)
          (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y q b))).hom fundamentalC =
      (T.singularKronecker ℂ r
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y r
          (LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) Y) hd
            (HodgeAtoms.complexifiedDeRhamWedgePower 2 q a k b)))).hom fundamentalC := by
    rw [hcomp]
    rw [show (T.singularKronecker ℂ r)
        ((m ^ k) •
          (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            (2 * k) q r hd
            ((HodgeAtoms.singularCohomologyCupPower T x).1 k)
            (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y q b))) =
        (m ^ k) •
          (T.singularKronecker ℂ r
            (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
              (2 * k) q r hd
              ((HodgeAtoms.singularCohomologyCupPower T x).1 k)
              (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y q b)))
      from LinearMap.map_smul _ _ _]
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, smul_eq_mul]
  calc (m ^ k * (T.singularKronecker ℂ r
        (show H r from by
          rw [← hd]
          exact cupC (omegaPower k) bx)).hom fundamentalC)
      = m ^ k *
        (T.singularKronecker ℂ r
          (T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            (2 * k) q r hd
            ((HodgeAtoms.singularCohomologyCupPower T x).1 k)
            (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y q b))).hom fundamentalC := by
        rw [hclass]
    _ = RHS := hpair.trans hfin

end HodgeAtoms
