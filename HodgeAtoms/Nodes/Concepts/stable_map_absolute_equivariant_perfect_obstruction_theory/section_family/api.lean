module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pointed.marked
public import HodgeAtoms.Nodes.Concepts.good_pair_universal_torsor_section
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map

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

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking
/-- The curve comparison and the evaluation at the marked section give
the two parts of mixed naturality. -/
theorem naturalMixedStableMap_of_curveComparison (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (Φ : (a.mixed (stackActionQuotientForget GTor(r) (stableMapEquivariantChowStack X T hT n β ρ).stack
          (stableMapEquivariantChowStack X T hT n β ρ).action)).X.toSchPseudofunctor ⟶
        sliceExtension (stableMapSlicePseudofunctor Y.hom n)) :
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.action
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
    ∀ (ρs : R ⟶ (Functor.const _).obj t)
      (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) →
      sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ →
      (∀ x, (sectionMap.app x ≫ E.map (ρs.app (z.obj x))).left =
        χ.hom.app x ≫ x.fiber.snd.down.as) →
      ∀ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension M.stack.val,
      Nonempty (((a.principalProjection q).left ≫ (a.toQuotient q).left :
            (a.principalCover q).X.toSchPseudofunctor ⟶
              (stackActionQuotient GTor(r) M.stack M.action).X.toSchPseudofunctor) ≅
          (p ≫ (stackActionQuotientAtlasMap GTor(r) M.stack M.action).left)) →
      (∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let y := coherentEquivariantMap_at GTor(r) M.action ((torsorTotalSpace GTor(r)).obj w.base) V
          (sectionMap.app x) w.fiber
        ∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck M.stack.val) ≅
          (sliceExtensionTotalComparison M.stack.val).obj ((map p).obj x),
          e.hom.base.left = χ.hom.app x ≫ eqToHom ((map p).obj x).fiber.2.symm) →
      mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
        (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ →
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ := by
  intro M q U P H c z W R t E χ ρs s hρ hs hu p ha he hc
  unfold mixedSectionCurveComparison at hc
  obtain ⟨hX, hY, κ, hκ, hcurve⟩ := hc
  refine ⟨p, ha, ρs, s, hρ, hs, hX, hY, κ, hκ, ?_⟩
  intro x
  exact ⟨hu x, he x, hcurve x⟩

end HodgeAtoms
