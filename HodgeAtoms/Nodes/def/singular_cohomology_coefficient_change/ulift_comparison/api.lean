module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import all HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import SymplecticGeometry.AlgebraicTopology.Cohomology.ChangeOfValues

public section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- On a space, the homology map of `singularCochainULiftIso` is the change of cochain values
along `ULift.moduleEquiv`, followed by the change of chain coefficients along its inverse.
`ModuleCat.instLinear` is the structure stored on that isomorphism. -/
theorem singularCochainULiftIso_homologyMap_eq_value_chain (X : TopCat.{0}) (n : ℕ) :
    homologyMap (singularCochainULiftIso ℤ X).1.hom n =
      TopCat.singularCohomologyValueMap X (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          ((ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom) n ≫
        TopCat.singularCohomologyChainCoefficientMap X ℤ (ModuleCat.of ℤ ℤ)
          ((ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.inv) n := by
  let BU : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let BZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let e : BU ≅ BZ := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let K := TopCat.toSSet.obj X
  let c := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.inv).app K
  let f := (K.chainComplex BU).linearYonedaObjMap ℤ e.hom
  let g := (TauCeti.ChainComplex.linearYonedaFunctor ℤ BZ).map c.op
  have hr : homologyMap (singularCochainULiftIso ℤ X).1.hom n = homologyMap (f ≫ g) n := by
    rfl
  rw [hr, homologyMap_comp f g n]
  rfl

end HodgeAtoms
