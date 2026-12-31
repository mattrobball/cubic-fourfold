module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

public section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The augmentation of the pushforward of a capped class is the Kronecker pairing. -/
theorem kronecker_cap_pushforward {X B : TopCat.{0}} (p : X ⟶ B)
    (v : ℕ) (z : Homology ℂ X v)
    (x : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) v) :
    B.singularHomology₀ε (ModuleCat.of ℂ ℂ)
        (homologyMap ℂ 0 p
          ((X.singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom v 0 v (Nat.add_zero v) x).hom z)) =
      (X.singularKronecker ℂ v x).hom z := by
  set w : Homology ℂ X 0 :=
    ((X.singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
      (λ_ (ModuleCat.of ℂ ℂ)).hom v 0 v (Nat.add_zero v) x).hom z)
  have hnat : B.singularHomology₀ε (ModuleCat.of ℂ ℂ) (homologyMap ℂ 0 p w) =
      X.singularHomology₀ε (ModuleCat.of ℂ ℂ) w := by
    have h := TauCeti.singularHomologyMap_singularHomology₀ε
      (C := ModuleCat.{0} ℂ) (R := ModuleCat.of ℂ ℂ) p
    have happ := congrArg (fun m : Homology ℂ X 0 ⟶ ModuleCat.of ℂ ℂ => m.hom w) h
    have h1 : B.singularHomology₀ε (ModuleCat.of ℂ ℂ)
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 0).obj
          (ModuleCat.of ℂ ℂ)).map p).hom w) =
        X.singularHomology₀ε (ModuleCat.of ℂ ℂ) w := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, Function.comp_apply] using happ
    simpa only [AlgebraicTopology.Singular.homologyMap] using h1
  rw [hnat]
  have hcomp := TopCat.singularCap_comp_singularHomology₀ε
    (C := ModuleCat.{0} ℂ) (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
    X ℂ v (Nat.add_zero v) x
  have hcomp' : (X.singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
      (λ_ (ModuleCat.of ℂ ℂ)).hom v 0 v (Nat.add_zero v) x) ≫
      X.singularHomology₀ε (ModuleCat.of ℂ ℂ) =
      X.singularKronecker ℂ v x := by
    simpa only [show (λ_ (ModuleCat.of ℂ ℂ)).inv = (ρ_ (ModuleCat.of ℂ ℂ)).inv
      from unitors_inv_equal, show (λ_ (ModuleCat.of ℂ ℂ)).hom =
      (ρ_ (ModuleCat.of ℂ ℂ)).hom from unitors_equal] using hcomp
  have happ := congrArg (fun m : Homology ℂ X v ⟶ ModuleCat.of ℂ ℂ => m.hom z) hcomp'
  rw [ModuleCat.hom_comp] at happ
  change X.singularHomology₀ε (ModuleCat.of ℂ ℂ)
      (((X.singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom v 0 v (Nat.add_zero v) x).hom z)) =
      ((X.singularKronecker ℂ v x).hom z) at happ
  simpa [w] using happ

end HodgeAtoms
