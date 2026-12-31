module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing

@[expose] public section

open CategoryTheory AlgebraicTopology

namespace HodgeAtoms

/-- The degree-two Lefschetz form `(x, y) ↦ ⟨ω^{N-2} ∪ (x ∪ y), c⟩` on singular cohomology.
The mixed Kronecker pairing extends the coefficients of the degree-`2 * N` homology class `c`
along `ℚ → K` and requires `K` and `T` in universe zero.

For a compact Kähler manifold with `ω` the Kähler class and `c` the rational fundamental class,
the real-coefficient case gives the degree-two intersection form in Voisin, *Hodge Theory and
Complex Algebraic Geometry I*, §6.3.2, p. 152. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form"]
noncomputable def liebermanLefschetzForm (K : Type) [Field K] [Algebra ℚ K] (T : TopCat.{0})
    (N : ℕ) (hN : 2 ≤ N)
    (ω : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2)
    (c : Singular.Homology ℚ T (2 * N)) :
    T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2 →ₗ[K]
      T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2 →ₗ[K] K :=
  let cup := fun (p q n : ℕ) (h : p + q = n) =>
    T.singularCup K (MonoidalCategory.leftUnitor (ModuleCat.of K K)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of K K)).hom p q n h
  let top : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 4 →ₗ[K] K :=
    (LinearMap.applyₗ' K c).comp
      ((mixedKroneckerPairing K T (2 * N)).comp
        (cup (2 * (N - 2)) 4 (2 * N) (by omega) ((singularCohomologyCupPower T ω).1 (N - 2))))
  (cup 2 2 4 rfl).compr₂ top

end HodgeAtoms
