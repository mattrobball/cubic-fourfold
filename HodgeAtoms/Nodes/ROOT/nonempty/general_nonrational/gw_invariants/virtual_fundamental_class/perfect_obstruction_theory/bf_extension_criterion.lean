module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalToGlobal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex

public noncomputable section

open CategoryTheory
open HodgeAtoms.Stack
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The Behrend–Fantechi extension criterion over an arbitrary algebraic base stack.
The pulled-back obstruction detects existence of lifts, and the lift action
factors through a simply transitive action. When both laws are natural under
base change, the relative obstruction morphism satisfies the two cohomology
conditions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion"]
theorem bfExtensionCriterion
    {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S)
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    (E : DerivedCategory (Modules X))
    (hE : PerfectAmplitudeComplex X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (hObstructionAndTorsor :
      ∀ (T T' : Scheme.{u}) (i : T ⟶ T') [IsAffine T] [IsAffine T']
        (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
        (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (γ : g ≫ p ≅ schemeStackMap i ≫ h'),
      let Y := twoFibreProductStack p h'
      let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
      let D := twoFibreProductStack (X := Y) (Y := schemeStack T') (Z := Y) q q
      ∀ (C : RelativeDmCotangentPresentation (X := Y) (S := schemeStack T') q)
        (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
          (schemeStackMap i))
        (AΔ : RelativeDmCotangentPresentation (X := Y) (S := D)
          (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q))
        [HasDerivedCategory.{u + 1} (Modules Y)]
        [HasDerivedCategory.{u + 1} (Modules (schemeStack T))],
      let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
      let e := (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose
      bfSquareZeroLiftConditions hX.isAlgebraicStack hS i hi p hp g h' γ A C B AΔ
        (F.map φ ≫ e.hom))
    (hNaturality : bfSquareZeroLiftNaturality hX hS p hp A φ) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ) := by
  let hLocal := bfExtensionCriterionAffineLocalHomology hX hS p hp A E hE φ
    hObstructionAndTorsor hNaturality
  exact bfExtensionCriterionAffineLocalToGlobal hX hS p A E hE φ hLocal

end HodgeAtoms
