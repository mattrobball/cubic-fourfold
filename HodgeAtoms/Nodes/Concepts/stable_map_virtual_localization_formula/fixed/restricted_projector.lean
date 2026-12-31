module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.restricted_differentials
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.ambient_differentials
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.descend_projector

/-!
# The weight-zero projector and the moving part of the restricted differentials

For the restricted linearization of the differentials of `X`, a map onto the moving part is killed
by the weight-zero projector on `H⁰` of the restricted obstruction complex.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

/-- For the restricted linearization of the differentials, a map `d` identifying its source with the
moving part is killed by the weight-zero projector of the restricted obstruction complex, when
`H⁰` of that complex is identified with the restricted differentials by the obstruction theory. -/
theorem moving_comp_projector (R : D.RestrictedLinearization) (n : D.DifferentialsLinearization)
    (hn : R.squares.IsRestrictedDifferentials n)
    (qn : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing D.fixedStack.X.toSchPseudofunctor))
      D.restrictedDifferentials)
    {M : DifferentialStackModules D.fixedStack.X} (d : M ⟶ D.restrictedDifferentials)
    (u : M ≅ moduleMovingSubsheaf r D.inclusion.stack D.fixedStack_isDM.1
      D.restrictedDifferentials qn n)
    (hu : u.hom ≫ moduleMovingSubsheafInclusion r D.inclusion.stack D.fixedStack_isDM.1
      D.restrictedDifferentials qn n = d) :
    let i := D.fixedInclusion.left
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules D.fixedStack.X) 0
    let ε := DerivedCategory.singleFunctorCompHomologyFunctorIso
      (DifferentialStackModules D.fixedStack.X) 0
    let P := dmStackDerivedPullback i D.space.isDM.1 D.fixedStack_isDM.1
    let κ := dmCotangentToDifferentials (X := D.space.toStackOver) D.space.isDM.1
      D.theory.underlying.presentation
    ∀ w : H.obj D.restrictedComplex ≅ D.restrictedDifferentials,
      w.hom = H.map (P.map (D.theory.underlying.morphism ≫ κ) ≫
        dmDegreeZeroPullback i D.space.isDM.1 D.fixedStack_isDM.1 _) ≫ ε.hom.app _ →
      d ≫ w.inv ≫ H.map (derivedWeightProjector r D.inclusion.stack D.fixedStack_isDM.1
        D.restrictedComplex R.descent 1) = 0 := by
  intro i H ε P κ w hw
  exact DifferentialsDescend.moving_comp_projector r D.inclusion.stack D.fixedStack_isDM.1
    D.fixedInclusion.left R.squares.onProduct R.squares.projections R.squares.fixing
    (K := D.theory.E) D.differentialsDescend R.descent
    ((R.squares.isRestrictedDescent_iff R.descent).mp R.isRestrictedDescent) n
    ((ActionSquares.isRestrictedDifferentials_iff R.squares n).mp hn) qn d u hu w hw

end HodgeAtoms.EquivariantFixedComponentData
