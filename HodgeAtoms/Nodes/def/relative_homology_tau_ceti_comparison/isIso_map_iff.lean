module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Isomorphisms on relative homology: HodgeConjecture versus Tau Ceti

Since the comparison `HodgeAtoms.relativeHomologyTauCetiIso` is a natural isomorphism, a map of
pairs induces an isomorphism on HodgeConjecture's relative singular homology exactly when it
induces one on Tau Ceti's.  This lets results of Tau Ceti (excision, homotopy invariance, ...)
be used for maps of pairs on the HodgeConjecture carrier.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

universe u

namespace HodgeAtoms

/-- For a commutative ring `R`, a map of topological pairs `f` and `n ≥ 0`, `f` induces an
isomorphism on HodgeConjecture's relative singular homology `H_n(-; R)` if and only if it induces
an isomorphism on Tau Ceti's relative singular homology with coefficients `R`. -/
@[blueprint "def.relative_homology_tau_ceti_comparison.isIso_map_iff"]
theorem relativeHomologyTauCetiIso_isIso_map_iff (R : Type u) [CommRing R] {X Y : TopPair.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    IsIso ((relativeHomologyFunctor R n).map f) ↔
      IsIso (TopPair.singularHomologyMap f (ModuleCat.of R R) n) := by
  have h := relativeHomologyTauCetiIso_naturality R f n
  have h₁ : (relativeHomologyFunctor R n).map f =
      (relativeHomologyTauCetiIso R X n).hom ≫
        TopPair.singularHomologyMap f (ModuleCat.of R R) n ≫
          (relativeHomologyTauCetiIso R Y n).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : TopPair.singularHomologyMap f (ModuleCat.of R R) n =
      (relativeHomologyTauCetiIso R X n).inv ≫ (relativeHomologyFunctor R n).map f ≫
        (relativeHomologyTauCetiIso R Y n).hom := by
    rw [h, Iso.inv_hom_id_assoc]
  constructor
  · intro _; rw [h₂]; infer_instance
  · intro _; rw [h₁]; infer_instance

end HodgeAtoms
