module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison

/-!
# Naturality of the relative homology comparison

The isomorphism `HodgeAtoms.relativeHomologyTauCetiIso` from HodgeConjecture's relative singular
homology to Tau Ceti's commutes with the maps induced by a map of pairs: HodgeConjecture's
`relativeHomologyFunctor` on one side and Tau Ceti's `TopPair.singularHomologyMap` on the other.
At chain level both maps are induced by the same map of ambient singular chains, and the
comparison is compatible with the quotient maps.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology.Singular

universe u

namespace HodgeAtoms

/-- For a commutative ring `R`, a map of topological pairs `f : (X, A) → (Y, B)` and `n ≥ 0`,
the comparison isomorphism from HodgeConjecture's to Tau Ceti's relative singular homology is
natural: `f_* ≫ iso = iso ≫ f_*`. -/
@[blueprint "def.relative_homology_tau_ceti_comparison.naturality"]
theorem relativeHomologyTauCetiIso_naturality (R : Type u) [CommRing R] {X Y : TopPair.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    (relativeHomologyFunctor R n).map f ≫ (relativeHomologyTauCetiIso R Y n).hom =
      (relativeHomologyTauCetiIso R X n).hom ≫
        TopPair.singularHomologyMap f (ModuleCat.of R R) n := by
  have hπ : ∀ Z : TopPair.{u},
      cokernel.π (SSet.chainComplexMap (TopPair.toSSetPair.obj Z).hom (ModuleCat.of R R)) ≫
        (IsColimit.coconePointUniqueUpToIso
          (cokernelIsCokernel
            (SSet.chainComplexMap (TopPair.toSSetPair.obj Z).hom (ModuleCat.of R R)))
          (Z.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of R R))).hom =
        Z.singularChainComplexπ (ModuleCat.of R R) := fun Z ↦
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
      (Z.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of R R)) WalkingParallelPair.one
  have hmap :
      cokernel.π (SSet.chainComplexMap (TopPair.toSSetPair.obj X).hom (ModuleCat.of R R)) ≫
          (relativeChainFunctor R).map f =
        SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (ModuleCat.of R R) ≫
          cokernel.π (SSet.chainComplexMap (TopPair.toSSetPair.obj Y).hom (ModuleCat.of R R)) :=
    cokernel.π_desc _ _ _
  simp only [relativeHomologyTauCetiIso]
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  apply coequalizer.hom_ext
  calc _ = (cokernel.π (SSet.chainComplexMap (TopPair.toSSetPair.obj X).hom (ModuleCat.of R R)) ≫
          (relativeChainFunctor R).map f) ≫ _ := (Category.assoc _ _ _).symm
    _ = _ := by
      rw [hmap]; exact (Category.assoc _ _ _).trans (congrArg (fun g ↦ _ ≫ g) (hπ Y))
    _ = _ := TopPair.singularChainComplexπ_pair_naturality f (ModuleCat.of R R)
    _ = _ := by rw [← hπ X]; exact Category.assoc _ _ _

end HodgeAtoms
