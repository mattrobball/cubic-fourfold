module
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace HodgeAtoms

/-- Kronecker evaluation of a singular cup power transports along a continuous map:
pulling back the degree-two class, forming its `a`-th cup power on the source, and
evaluating on a source homology class gives the evaluation of the `a`-th cup power of
the original class on the pushed-forward homology class. -/
theorem singularCohomologyCupPower_singularKronecker_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    {K : Type u} [Field K]
    (P : Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) (a : ℕ)
    (z : ((singularHomologyFunctor (ModuleCat.{u} K) (2 * a)).obj
      (ModuleCat.of K K)).obj X) :
    (X.singularKronecker K (2 * a)
      ((singularCohomologyCupPower X ((TopCat.singularCohomologyMap f 2) P)).1 a)).hom z =
    (Y.singularKronecker K (2 * a) ((singularCohomologyCupPower Y P).1 a)).hom
      ((((singularHomologyFunctor (ModuleCat.{u} K) (2 * a)).obj
        (ModuleCat.of K K)).map f).hom z) := by
  have hpow : ∀ b : ℕ, (TopCat.singularCohomologyMap f (2 * b))
      ((singularCohomologyCupPower Y P).1 b) =
      (singularCohomologyCupPower X ((TopCat.singularCohomologyMap f 2) P)).1 b := by
    intro b
    induction b with
    | zero =>
      have hzY : (singularCohomologyCupPower Y P).1 0 =
          Y.singularCohomologyZeroOne (k := K) := by
        rw [(singularCohomologyCupPower Y P).2.1]
        exact (TopCat.singularCohomologyZeroOne_def Y).symm
      have hzX : (singularCohomologyCupPower X
          ((TopCat.singularCohomologyMap f 2) P)).1 0 =
          X.singularCohomologyZeroOne (k := K) := by
        rw [(singularCohomologyCupPower X ((TopCat.singularCohomologyMap f 2) P)).2.1]
        exact (TopCat.singularCohomologyZeroOne_def X).symm
      rw [hzY, hzX]
      exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := K) f
    | succ b ih =>
      rw [singularCohomologyCupPower_succ, singularCohomologyCupPower_succ]
      have hc := (TopCat.singularCup_naturality f K (λ_ _).inv (λ_ _).hom (2 * b) 2 (2 * (b + 1)) (by ring)
        ((singularCohomologyCupPower Y P).1 b) P).symm
      rw [hc]
      exact congrArg (fun x => X.singularCup K (λ_ _).inv (λ_ _).hom (2 * b) 2
        (2 * (b + 1)) (by ring) x ((TopCat.singularCohomologyMap f 2) P)) ih
  have hnat := TopCat.singularKronecker_naturality f K (2 * a)
    ((singularCohomologyCupPower Y P).1 a)
  have hz := ConcreteCategory.congr_hom hnat z
  rw [← hpow a]
  simpa using hz

end HodgeAtoms
