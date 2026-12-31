module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural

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

/-- `Φ` sends a torsor with an equivariant family of stable maps to the family of stable maps to
the associated bundle: on the principal cover, its value at a test object has the source curve of
the value `p` of the family at the canonical section, naturally in the test object, with target map
`c ↦ cover (u c) (g c)`. -/
@[blueprint "is_natural_mixed_stable_map"]
def IsNaturalMixedStableMap (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (Φ : (a.mixed (stackActionQuotientForget GTor(r) (stableMapEquivariantChowStack X T hT n β ρ).stack
          (stableMapEquivariantChowStack X T hT n β ρ).action)).X.toSchPseudofunctor ⟶
        sliceExtension (stableMapSlicePseudofunctor Y.hom n)) : Prop :=
  -- The stable range only controls the Chow degree. Use the same torsor and
  -- classifying map at the always admissible index for the family itself.
  let a : EdidinGrahamStablePair (K := ℂ) r 1 0 :=
    ⟨a.codim, by omega, a.pair, a.classifying, a.classifies⟩
  family a Y cover Φ
where
  family (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (Φ : (a.mixed (stackActionQuotientForget GTor(r) (stableMapEquivariantChowStack X T hT n β ρ).stack
          (stableMapEquivariantChowStack X T hT n β ρ).action)).X.toSchPseudofunctor ⟶
        sliceExtension (stableMapSlicePseudofunctor Y.hom n)) : Prop :=
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.action
    let FX := (degreeStableMapProperty X n β).fullsubcategory
    let U := a.pair.torsorObject.E
    let P := stackActionQuotientSlicePresentation GTor(r) M.stack M.action
    let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking GTor(r) M.stack M.action).val
    ∃ (p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension FX)
      (_ : Nonempty (((a.principalProjection q).left ≫ (a.toQuotient q).left :
            (a.principalCover q).X.toSchPseudofunctor ⟶
              (stackActionQuotient GTor(r) M.stack M.action).X.toSchPseudofunctor) ≅
          (p ≫ (stackActionQuotientAtlasMap GTor(r) M.stack M.action).left)))
      (ρs : R ⟶ (Functor.const _).obj t)
      (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) ∧
      sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ ∧
      let GY := map ((a.principalProjection q).left ≫ Φ) ⋙
        sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)
      let GX := map p ⋙ sliceExtensionTotalComparison FX
      ∃ (hX : ∀ x, (GX.obj x).base.left = x.base) (hY : ∀ x, (GY.obj x).base.left = x.base)
        (κ : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GX.obj x).fiber.obj.of.obj.curve.total),
        MarkedMapTotalCurveNatural (stableMapObjectProperty Y.hom n) (degreeStableMapProperty X n β) GY GX κ ∧
        ∀ x,
          let w := W.obj (z.obj x)
          let V := w.base.base
          let u := sectionMap.app x ≫ E.map (ρs.app (z.obj x))
          let y := coherentEquivariantMap_at GTor(r) M.action ((torsorTotalSpace GTor(r)).obj w.base) V
            (sectionMap.app x) w.fiber
          let ξ := (GX.obj x).fiber.obj.of.obj
          let ζ := (GY.obj x).fiber.obj.of.obj
          u.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
          (∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck M.stack.val) ≅ GX.obj x,
            e.hom.base.left = χ.hom.app x ≫ eqToHom (hX x).symm) ∧
          (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hY x).trans (hX x).symm) ∧
          (∀ i, ζ.curve.marking i ≫ (κ x).hom = eqToHom ((hY x).trans (hX x).symm) ≫ ξ.curve.marking i) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X.over).left,
            j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left =
                ξ.curve.toBase ≫ eqToHom (hX x) ≫ x.fiber.snd.down.as ∧
            j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
                ξ.map ≫ pullback.fst X.structureMap (GX.obj x).base.hom ∧
            ζ.map ≫ pullback.fst Y.hom (GY.obj x).base.hom = (κ x).hom ≫ j ≫ cover.left

end HodgeAtoms
