module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.equivariant_rigidity
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} {G : Grp (Over S)} (hG : IsSplitTorusOver G)
    (X Z : FppfSliceStack S) (hDM : IsDeligneMumford (OnBase Z).X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase Z))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)

include hG hDM hSep

/-- Rigidity of equivariant maps when their underlying maps on stacks are isomorphic. -/
theorem equivariant_iso_of_stackIso
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val) (f g : A.action ⟶ B.action)
    (i : @Iso ((OnBase X).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor) _
      (coherentActionUnderlyingMap G X A Z B f).left (coherentActionUnderlyingMap G X A Z B g).left) :
    Nonempty (f ≅ g) := by
  rw [coherentActionUnderlyingMap_eq, coherentActionUnderlyingMap_eq] at i
  apply splitTorus_equivariant_iso_of_underlying Z hDM
    (isSeparatedHom_isomToBase_of_isSeparatedStack _ hSep) hG B A f g
  exact (sliceMapOfStackOverHom_ofSliceMap_iso (F := X) (H := Z) _).symm ≪≫
    sliceMapOfStackOverHom_iso_of_iso (F := X) (H := Z) i ≪≫
    sliceMapOfStackOverHom_ofSliceMap_iso (F := X) (H := Z) _

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- An isomorphism on the marked atlas descends through a split torus quotient
when the target is separated Deligne–Mumford. -/
theorem quotientAtlas_rigid
    (f g : StackOver.Hom (stackActionQuotient G X A) (OnBase Z))
    (i : @Iso ((OnBase X).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor) _
      ((stackActionQuotientAtlasMap G X A).left ≫ f.left)
      ((stackActionQuotientAtlasMap G X A).left ≫ g.left)) :
    Nonempty (@Iso ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶
      (OnBase Z).X.toSchPseudofunctor) _ f.left g.left) := by
  let P := stackActionQuotientSliceStack G X A
  let a : (OnBase X).X.toSchPseudofunctor ⟶ (OnBase P).X.toSchPseudofunctor :=
    (stackActionQuotientAtlasMap G X A).left
  let l := sliceMapOfStackOverHom (F := P) (H := Z) f
  let r := sliceMapOfStackOverHom (F := P) (H := Z) g
  obtain ⟨il⟩ := ofSliceMap_sliceMapOfStackOverHom_iso (F := P) (H := Z) f
  obtain ⟨ir⟩ := ofSliceMap_sliceMapOfStackOverHom_iso (F := P) (H := Z) g
  obtain ⟨q, hq⟩ := exists_identityEvaluationCocone_concrete G X A
  let J := (CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
  let c := q ≫ J.whiskerLeft l
  let d := q ≫ J.whiskerLeft r
  have hl := IsTorsorQuotientCoconeEvaluationId.postcomp G (X := X) (Z := P) (W := Z)
    (A := A) (c := q) (c' := c) l (Iso.refl _) hq
  have hr := IsTorsorQuotientCoconeEvaluationId.postcomp G (X := X) (Z := P) (W := Z)
    (A := A) (c := q) (c' := d) r (Iso.refl _) hq
  obtain ⟨al⟩ := quotientEvaluation_atlas_comp G (A := A) Z c _ hl
  obtain ⟨ar⟩ := quotientEvaluation_atlas_comp G (A := A) Z d _ hr
  obtain ⟨ul⟩ := StackOver.ofSliceMap_iso_of_iso P.property.1 Z.property.1 P.property.2 Z.property.2 (λ_ l)
  obtain ⟨ur⟩ := StackOver.ofSliceMap_iso_of_iso P.property.1 Z.property.1 P.property.2 Z.property.2 (λ_ r)
  obtain ⟨e⟩ := equivariant_iso_of_stackIso hG X Z hDM hSep A (trivialCoherentAction _ Z.val) c d
    (al.symm ≪≫ Bicategory.whiskerLeftIso a (ul ≪≫ il) ≪≫ i ≪≫
      Bicategory.whiskerLeftIso a (ur ≪≫ ir).symm ≪≫ ar)
  have hl' := IsTorsorQuotientCoconeEvaluationId.postcomp G (X := X) (Z := P) (W := Z)
    (A := A) (c := q) (c' := d) l e hq
  obtain ⟨t, ht⟩ := IsTorsorQuotientCoconeEvaluationId.existsIso G hl' hr
  obtain ⟨v, -⟩ := exists_strongTransIso_of_total _ _ t ht
  obtain ⟨w⟩ := StackOver.ofSliceMap_iso_of_iso P.property.1 Z.property.1 P.property.2 Z.property.2 v
  exact ⟨(ul ≪≫ il).symm ≪≫ w ≪≫ ur ≪≫ ir⟩

end HodgeAtoms.Stack
