module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_identity
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_composition
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_scalars
public import Mathlib.Algebra.Category.ModuleCat.Presheaf

/-!
# The chart-realization presheaf of modules of a quasi-coherent pullback

New-layer restatement (all schemes of a universe `u`, no base; algebraic spaces are TauCeti's
`AlgSpace`) of the old `chartRealization` (stated there over `Spec ℂ` at universe 0; nothing in it
uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic space `X`, a scheme `Z`, a morphism of algebraic spaces `g : X ⟶ Z` and a
quasi-coherent `O_Z`-module `N`, the chart-realization presheaf of modules on the scheme-object
étale site of `X`: at a stored chart `U`, the global sections of the pullback of `N` along the
chart map `U ⟶ X ⟶ Z`; restrictions are induced by the chart morphisms of the site arrows and the
canonical pullback-composition isomorphisms. Its scalars are the chart-realization structure
ring presheaf. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization"]
def chartRealization (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent) :
    PresheafOfModules
      ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
        forget₂ CommRingCat RingCat) := by
  let S := (ofAlgSpace X).toSchPseudofunctor
  let T := InducedCategory (AlgebraicSpaceEtaleObject S)
    (fun A : SchemeChartEtaleObjectData S => A.object)
  let R := (chartRealizationStructureRingPresheaf S) ⋙ forget₂ CommRingCat RingCat
  let fibre (A : Tᵒᵖ) : ModuleCat (R.obj A) := chartRealizationFibre X Z g N hN A
  let underlying : Tᵒᵖ ⥤ AddCommGrpCat := {
    obj := fun A => AddCommGrpCat.of (fibre A)
    map := fun {A B} f => chartRealizationRestriction X Z g N hN A B f
    map_id := by
      intro A
      exact chartRealizationRestrictionIdentity X Z g N hN A
    map_comp := by
      intro A B C f k
      exact chartRealizationRestrictionComposition X Z g N hN A B C f k }
  letI : ∀ A, Module (R.obj A) (underlying.obj A) := by
    intro A
    change Module (R.obj A) (fibre A)
    infer_instance
  exact PresheafOfModules.ofPresheaf (R := R) underlying
    (fun {A B} (f : A ⟶ B) (r : R.obj A) (m : underlying.obj A) => by
      exact chartRealizationRestrictionScalars X Z g N hN A B f r m)

end HodgeAtoms.Stack
