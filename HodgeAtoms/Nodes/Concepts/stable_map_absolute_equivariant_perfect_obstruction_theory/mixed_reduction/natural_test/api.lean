module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.natural.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.selection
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

/-- A section test can be verified using the objectwise evaluation marking. -/
theorem goodPairSectionTest_of_markedEvaluation {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val) :
    let q := stackActionQuotientForget GTor(r) X A
    let P := stackActionQuotientSlicePresentation GTor(r) X A
    let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking GTor(r) X A).val
    ∀ R₀ : ((a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val) → Prop,
    (∀ (ρs : R ⟶ (Functor.const _).obj t)
      (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) →
      sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ →
      (∀ x, (sectionMap.app x ≫ E.map (ρs.app (z.obj x))).left =
        χ.hom.app x ≫ x.fiber.snd.down.as) →
      ∀ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val,
      (∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let y := coherentEquivariantMap_at GTor(r) A ((torsorTotalSpace GTor(r)).obj w.base) V
          (sectionMap.app x) w.fiber
        ∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck X.val) ≅
          (sliceExtensionTotalComparison X.val).obj ((map p).obj x),
          e.hom.base.left = χ.hom.app x ≫ eqToHom ((map p).obj x).fiber.2.symm) → R₀ p) → goodPairSectionTest a X A R₀ := by
  refine fun R₀ step ρs s hρ hs hu p j hj => step ρs s hρ hs hu p ?_
  exact goodPairSectionEvaluationMarked a X A ρs s hρ hs hu p j hj

end HodgeAtoms
