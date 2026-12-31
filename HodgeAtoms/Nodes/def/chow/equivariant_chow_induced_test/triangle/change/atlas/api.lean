module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.natural
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.underlying_restriction
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api

public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Change of group along an equivariant map has the prescribed marking on the atlas. -/
theorem changeGroupMap_atlas_naturality {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (i : A.action ⟶ (B.restrictGroup (yonedaGrp.map ρ)).action)
    (d : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G Y B).val).action)
    (hd : IsTorsorQuotientCoconeEvaluationId G Y (stackActionQuotientSliceStack G Y B) B d (𝟙 _)) :
    let R := B.restrictGroup (yonedaGrp.map ρ)
    Nonempty (((stackActionQuotientAtlasMap H X A).left ≫
      (stackActionQuotientMap H X Y A R i).left ≫ (stackActionQuotientChangeGroupMap G ρ Y B d).left :
      (OnBase X).X.toSchPseudofunctor ⟶ (stackActionQuotient G Y B).X.toSchPseudofunctor) ≅
      (coherentActionUnderlyingMap H X A Y R i).left ≫ (stackActionQuotientAtlasMap G Y B).left) := by
  intro R
  let Z := stackActionQuotientSliceStack G Y B
  let D := trivialCoherentAction (yonedaGrp.obj G) Z.val
  let F := trivialCoherentAction (yonedaGrp.obj H) Z.val
  let L := stackActionQuotientSliceMap H X Y A R i
  let M := torsorQuotientCoconeDescentMap ρ Y Z B d
  let r := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := B) (A' := D) d
  let c := r ≫ eqToHom (congrArg CoherentGroupPresheafAction.action
    (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z.val))
  have hM := (IsTorsorQuotientCoconeEvaluation.iff_restrictGroup ρ Y Z B d M).mp
    (stackActionQuotientChangeGroupMap_isEvaluation G ρ Y B d)
  have hL := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap H (A := A) (B := R) i hM
  obtain ⟨hs⟩ := quotientEvaluation_atlas_comp H (A := A) Z (i ≫ c) (L ≫ M) hL
  obtain ⟨ht⟩ := coherentActionUnderlyingMap_comp_iso H X Y Z A R F i c (i ≫ c) (Iso.refl _)
  have aux (U V : CoherentGroupPresheafAction (yonedaGrp.obj H) Z.val) (h : U = V)
      (v : R.action ⟶ U.action) :
      Nonempty (@Iso ((OnBase Y).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor) _
        (coherentActionUnderlyingMap H Y R Z V (v ≫ eqToHom (congrArg CoherentGroupPresheafAction.action h))).left
        (coherentActionUnderlyingMap H Y R Z U v).left) := by
    subst V
    obtain ⟨a⟩ := coherentActionUnderlyingMap_comp_iso H Y Z Z R U U v (𝟙 _) v (ρ_ v)
    rw [eqToHom_refl]
    obtain ⟨b⟩ := coherentActionUnderlyingMap_comp_iso H Y Z Z R U U v (𝟙 _) (v ≫ 𝟙 _) (Iso.refl _)
    exact ⟨b.symm ≪≫ a⟩
  obtain ⟨hc⟩ := aux _ F (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z.val) r
  obtain ⟨hg⟩ := quotientEvaluation_atlas_comp G (A := B) Z d (𝟙 _) hd
  obtain ⟨hid⟩ := StackOver.ofSliceMap_id_iso Z.property.1 Z.property.2
  let y : (OnBase Y).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor :=
    (stackActionQuotientAtlasMap G Y B).left
  let v : (OnBase Y).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor :=
    (coherentActionUnderlyingMap H Y R Z F c).left
  have hv : v ≅ y := by
    have hr := coherentActionUnderlyingMap_restrictGroupHom ρ Y Z B D d
    exact hc ≪≫ eqToIso (congrArg (fun z => z.left) hr) ≪≫ hg.symm ≪≫
      Bicategory.whiskerLeftIso y hid ≪≫ ρ_ y
  let a : (OnBase X).X.toSchPseudofunctor ⟶ (stackActionQuotient H X A).X.toSchPseudofunctor :=
    (stackActionQuotientAtlasMap H X A).left
  let u : (OnBase X).X.toSchPseudofunctor ⟶ (OnBase Y).X.toSchPseudofunctor :=
    (coherentActionUnderlyingMap H X A Y R i).left
  let P := stackActionQuotientSliceStack H X A
  let Q := stackActionQuotientSliceStack H Y R
  let cmp := StackOver.ofSliceMapComp P.property.1 Q.property.1 Z.property.1
    P.property.2 Q.property.2 Z.property.2 L M (L ≫ M)
    (Pseudofunctor.CoGrothendieck.mapCompIso L M).symm (fun _ => rfl)
  exact ⟨Bicategory.whiskerLeftIso a cmp ≪≫ hs ≪≫ ht.symm ≪≫ Bicategory.whiskerLeftIso u hv⟩

end HodgeAtoms.Stack
