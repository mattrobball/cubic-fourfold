module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pointed.marked
public import HodgeAtoms.Nodes.Concepts.good_pair_universal_torsor_section
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Comparison of a family on a cover with a stable map to the original
target, with the chosen parameter of the associated bundle. -/
def mixedSectionCurveComparison
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {B : Scheme.{0}} (b : B ⟶ S) (U : Over S) (Y : Over B)
    (cover : U ⊗ X.over ⟶ (Over.map b).obj Y)
    {C M : SchPseudofunctor.{0}} (z : C ⟶ M)
    (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left) :
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let FX := (degreeStableMapProperty X n β).fullsubcategory
    (C ⟶ sliceExtension FX) → (M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)) → Prop := by
  intro FX p Φ
  letI := stableMapObjectProperty_isClosed Y.hom n
  letI := degreeStableMapProperty_isClosed X n β
  exact
      let GY := map (z ≫ Φ) ⋙
        sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)
      let GX := map p ⋙ sliceExtensionTotalComparison FX
      ∃ (hX : ∀ x, (GX.obj x).base.left = x.base) (hY : ∀ x, (GY.obj x).base.left = x.base)
        (κ : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GX.obj x).fiber.obj.of.obj.curve.total),
        MarkedMapTotalCurveNatural (stableMapObjectProperty Y.hom n) (degreeStableMapProperty X n β) GY GX κ ∧
        ∀ x,
          let ξ := (GX.obj x).fiber.obj.of.obj
          let ζ := (GY.obj x).fiber.obj.of.obj
          (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hY x).trans (hX x).symm) ∧
          (∀ i, ζ.curve.marking i ≫ (κ x).hom = eqToHom ((hY x).trans (hX x).symm) ≫ ξ.curve.marking i) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X.over).left,
            j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left =
                ξ.curve.toBase ≫ eqToHom (hX x) ≫ u x ∧
            j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
                ξ.map ≫ pullback.fst X.structureMap (GX.obj x).base.hom ∧
            ζ.map ≫ pullback.fst Y.hom (GY.obj x).base.hom = (κ x).hom ≫ j ≫ cover.left

end HodgeAtoms
