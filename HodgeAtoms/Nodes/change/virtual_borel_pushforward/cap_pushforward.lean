module

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import TauCeti.AlgebraicTopology.Cohomology.Manifold
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact

/-!
# Projection formula for the cap product and pushforward in homology
-/

public section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- The projection formula for `homologyMap` in all degrees: `c_*((c^* x) ⌢ w) = x ⌢ c_* w`. -/
theorem homologyMap_singularCap_pullback_all (K : Type) [Field K] {X X' : TopCat.{0}} (c : X ⟶ X')
    {q m n : ℕ} (h : q + m = n) (x : Hβ(K : X') q) (w : Homology K X n) :
    homologyMap K m c
        (((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          q m n h ((TopCat.singularCohomologyMap c q).hom x)).hom w)) =
      ((X'.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom q m n h
        x).hom (homologyMap K n c w)) := by
  have h' := TopCat.singularCap_naturality (X := X) (Y := X') c K
    (u := (λ_ (ModuleCat.of K K)).inv) (μ := (λ_ (ModuleCat.of K K)).hom)
    (p := q) (q := m) (n := n) h x
  exact congrArg (fun φ => φ.hom w) h'

end HodgeAtoms
