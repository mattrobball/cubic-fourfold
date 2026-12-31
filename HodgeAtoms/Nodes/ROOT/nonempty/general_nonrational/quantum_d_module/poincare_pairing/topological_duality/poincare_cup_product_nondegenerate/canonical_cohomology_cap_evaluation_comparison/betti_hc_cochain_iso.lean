module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open CategoryTheory

universe u

/-- Identify the two singular cochain complexes by sending a module morphism to its
underlying linear map in each degree. -/
@[blueprint "betti_hc_cochain_iso"]
noncomputable def bettiHcCochainIso (K : Type u) [CommRing K] (T : TopCat.{u}) :
    TopCat.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K) T ≅
        AlgebraicTopology.Singular.SingularCochainComplex K T :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (ModuleCat.homLinearEquiv (S := K)
      (M := (AlgebraicTopology.Singular.SingularChainComplex K T).X n)
      (N := ModuleCat.of K K)).toModuleIso)
    (fun i j _ => by
      ext φ
      rfl)
