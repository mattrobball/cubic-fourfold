module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.compare
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.conjugate
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.assemble
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.base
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


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val)
    (α : A.action ⟶ A.action) (K : F.val ⟶ F.val)

/-- Transport of a marked section and its value through postcomposition by a coherent action map. -/
theorem mixedSwap_section
    (hK : (show F.val ⟶ F.val from Eq.mp
      (congrArg (fun C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) A.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).vcomp K =
        Pseudofunctor.StrongTrans.id F.val) :
  let q := stackActionQuotientForget T F A
  let r := stackActionMixedQuotientMapAlong T F A a.classifying F A α
  let z₀ := (a.principalProjection q).left
  ∀ (l : (a.principalCover q).X.toSchPseudofunctor ⟶ (a.principalCover q).X.toSchPseudofunctor),
    l.vcomp z₀ = z₀.vcomp r.left →
    (∀ x, ((map l).obj x).fiber.snd.down.as = x.fiber.snd.down.as) →
  let P := stackActionQuotientSlicePresentation T F A
  let H := quotientSlice (T).X (Over.mk (𝟙 S))
  let c := map (a.toQuotient q).left
  let z := map (a.principalProjection q).left
  let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
  let E := torsorTotalSpace T ⋙ Mod.forget (D := Over S) (T).X
  let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking T F A).val
  ∀ (GX : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck ⥤ F.val.CoGrothendieck)
    (hX : ∀ x, (GX.obj x).base.left = x.base)
    (ρs : R ⟶ (Functor.const _).obj t)
    (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
    (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) →
    sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection T) = 𝟙 _ →
      (∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let u := sectionMap.app x ≫ E.map (ρs.app (z.obj x))
        let y := coherentEquivariantMap_at T A ((torsorTotalSpace T).obj w.base) V
          (sectionMap.app x) w.fiber
        u.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
        (∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck F.val) ≅ GX.obj x,
          e.hom.base.left = χ.hom.app x ≫ eqToHom (hX x).symm)) →
    let GX := map l ⋙ GX ⋙ map K
    let hX : ∀ x, (GX.obj x).base.left = x.base := fun x => hX ((map l).obj x)
    ∃ (ρs : R ⟶ (Functor.const _).obj t)
    (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
    (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) ∧
    sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection T) = 𝟙 _ ∧
      ∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let u := sectionMap.app x ≫ E.map (ρs.app (z.obj x))
        let y := coherentEquivariantMap_at T A ((torsorTotalSpace T).obj w.base) V
          (sectionMap.app x) w.fiber
        u.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
        (∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck F.val) ≅ GX.obj x,
          e.hom.base.left = χ.hom.app x ≫ eqToHom (hX x).symm) := by
  refine fun l hl hu => ?_
  obtain ⟨i, hi⟩ := mixedSwap_comparison a F A α
  let q := stackActionQuotientForget T F A
  let r := stackActionMixedQuotientMapAlong T F A a.classifying F A α
  let P := stackActionQuotientSlicePresentation T F A
  let c := map (a.toQuotient q).left
  let z := map (a.principalProjection q).left
  let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking T F A).val
  refine mixedSwap_section_assemble F A α K hK l (a.principalProjection q).left r.left hl
    (c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor) i hi
    ⟨a.pair.quotient, a.pair.torsorObject⟩ (fun x => x.fiber.snd.down.as) ?_
    (fun x => x.fiber.snd.down.as) hu (fun x => χ.hom.app x) ?_
  · intro x
    exact congrArg (fun k : (a.mixed q).X.toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor =>
      ((k.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)
      (mixedSwap_projection a F A α)
  · intro x
    exact ⟨_, (actionQuotientUnderlyingTestMarking T F A).property (c.obj (z.obj x))⟩

end HodgeAtoms
