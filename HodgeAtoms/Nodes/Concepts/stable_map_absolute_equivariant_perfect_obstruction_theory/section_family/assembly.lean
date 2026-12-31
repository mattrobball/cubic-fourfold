module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.selection

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pointed.marked
public import HodgeAtoms.Nodes.Concepts.good_pair_universal_torsor_section
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.principal_atlas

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
/-- The universal section expressed over the quotient evaluation diagram. -/
theorem goodPairUniversalSectionOnDiagram {r : ℕ}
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
      ∃ ρs : R ⟶ (Functor.const _).obj t,
        (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) ∧
        ∃ s : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E,
          s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ ∧
          ∀ x, (s.app x ≫ E.map (ρs.app (z.obj x))).left = χ.hom.app x ≫ x.fiber.snd.down.as := by
    intro q P H c z W R t E χ
    exact goodPairUniversalTorsorSection a X A

/-- Choose the universal section and stack map, retaining both the
atlas comparison and the identification on every test. -/
theorem goodPairMarkedSection_induction {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val) (L : Prop) :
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
    (∀ (ρs : R ⟶ (Functor.const _).obj t)
      (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) →
      sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ →
      (∀ x, (sectionMap.app x ≫ E.map (ρs.app (z.obj x))).left =
        χ.hom.app x ≫ x.fiber.snd.down.as) →
      let B := (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H
      let e := pointedQuotientEvaluationFunctor GTor(r) A X.property.1 (z ⋙ W) sectionMap
      let D := coherentActionUnitLabelledDiagram A X.property.1 B e.val e.property.1
      let mark : D.val ⋙ totalProj X.val ≅ Pseudofunctor.CoGrothendieck.forget (a.principalCover q).X.toSchPseudofunctor :=
        Functor.isoWhiskerRight (eqToIso D.property) (Over.forget S) ≪≫ χ
      ∀ (p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val)
        (j : map p ⋙ sliceExtensionTotalComparison X.val ≅ D.val),
        (∀ x, (totalProj X.val).map (j.hom.app x) ≫ mark.hom.app x =
          (sliceExtensionTotalComparisonProjection X.val).hom.app ((map p).obj x)) →
      Nonempty (((a.principalProjection q).left ≫ (a.toQuotient q).left :
          (a.principalCover q).X.toSchPseudofunctor ⟶
            (stackActionQuotient GTor(r) X A).X.toSchPseudofunctor) ≅
        (p ≫ (stackActionQuotientAtlasMap GTor(r) X A).left)) →
      (∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let y := coherentEquivariantMap_at GTor(r) A ((torsorTotalSpace GTor(r)).obj w.base) V
          (sectionMap.app x) w.fiber
        ∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck X.val) ≅
          (sliceExtensionTotalComparison X.val).obj ((map p).obj x),
          e.hom.base.left = χ.hom.app x ≫ eqToHom ((map p).obj x).fiber.2.symm) → L) → L := by
  intro q P H c z W R t E χ step
  have h := goodPairUniversalSectionOnDiagram a X A
  let ρs := h.choose
  have hρ := h.choose_spec.1
  let s := h.choose_spec.2.choose
  have hs := h.choose_spec.2.choose_spec.1
  have hu := h.choose_spec.2.choose_spec.2
  have hp := goodPairPrincipalSectionStackMap a X A s
  let p := hp.choose
  let j := hp.choose_spec.choose
  have hj := hp.choose_spec.choose_spec
  have ha := goodPairPrincipalSectionAtlasIso a X A s p j hs
  have he := goodPairSectionEvaluationMarked a X A ρs s hρ hs hu p j hj
  exact step ρs s hρ hs hu p j hj ⟨(Classical.choice ha).symm⟩ he

end HodgeAtoms
