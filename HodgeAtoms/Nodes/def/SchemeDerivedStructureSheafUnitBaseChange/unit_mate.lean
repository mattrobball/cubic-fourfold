module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- The base-change comparison applied after the pulled-back unit is the unit of the other
adjunction followed by the pushed-forward pullback comparison. -/
@[blueprint "scheme_derived_structure_sheaf_unit_base_change_unit_mate"]
theorem derivedStructureSheafUnit_baseChange_unit_mate {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (comm : CommSq g' f' f g) (c : DerivedCategory Y.Modules) :
    L[g].map ((derivedAdjunction f).unit.app c) ≫
        (derivedPushforwardBaseChange f f' g g' comm).app (L[f].obj c) =
      (derivedAdjunction f').unit.app (L[g].obj c) ≫
        R[f'].map ((derivedPullbackSquareIso f f' g g' comm).hom.app c) := by
  have unitMateOfEq
      (G : DerivedCategory Y.Modules ⥤ DerivedCategory Y'.Modules)
      (H : DerivedCategory X.Modules ⥤ DerivedCategory X'.Modules)
      (L₁ : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules)
      (R₁ : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules)
      (L₂ : DerivedCategory Y'.Modules ⥤ DerivedCategory X'.Modules)
      (R₂ : DerivedCategory X'.Modules ⥤ DerivedCategory Y'.Modules)
      (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
      (α : CategoryTheory.TwoSquare G L₁ L₂ H) (β : R₁ ⋙ G ⟶ H ⋙ R₂)
      (hb : β = CategoryTheory.mateEquiv adj₁ adj₂ α) (d : DerivedCategory Y.Modules) :
      G.map (adj₁.unit.app d) ≫ β.app (L₁.obj d) =
        adj₂.unit.app (G.obj d) ≫ R₂.map (α.app d) := by
    subst β
    exact CategoryTheory.unit_mateEquiv adj₁ adj₂ α d
  exact unitMateOfEq L[g] L[g'] L[f] R[f] L[f'] R[f']
    (derivedAdjunction f) (derivedAdjunction f')
    (derivedPullbackSquareIso f f' g g' comm).hom
    (derivedPushforwardBaseChange f f' g g' comm)
    (derivedPushforwardBaseChange_eq_mate f f' g g' comm) c

end AlgebraicGeometry.Scheme.Modules
