module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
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

/-- The marked quotient atlases are natural for equivariant maps. -/
theorem stackActionQuotientAtlasMap_natural {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) (i : A.action ⟶ B.action) :
    Nonempty (@Iso ((OnBase X).X.toSchPseudofunctor ⟶
        (stackActionQuotient G Y B).X.toSchPseudofunctor) _
      ((stackActionQuotientAtlasMap G X A).left ≫ (stackActionQuotientMap G X Y A B i).left)
      ((coherentActionUnderlyingMap G X A Y B i).left ≫
        (stackActionQuotientAtlasMap G Y B).left)) := by
  let Z := stackActionQuotientSliceStack G Y B
  let F := trivialCoherentAction (yonedaGrp.obj G) Z.val
  let L := stackActionQuotientSliceMap G X Y A B i
  obtain ⟨d, hd⟩ := exists_identityEvaluationCocone_concrete G Y B
  have hL := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G (A := A) (B := B) (Z := Z) i hd
  obtain ⟨hs⟩ := quotientEvaluation_atlas_comp G (A := A) Z (i ≫ d) (L ≫ 𝟙 _) hL
  obtain ⟨ht⟩ := coherentActionUnderlyingMap_comp_iso G X Y Z A B F i d (i ≫ d) (Iso.refl _)
  obtain ⟨hg⟩ := quotientEvaluation_atlas_comp G (A := B) Z d (𝟙 _) hd
  obtain ⟨hid⟩ := StackOver.ofSliceMap_id_iso Z.property.1 Z.property.2
  let P := stackActionQuotientSliceStack G X A
  obtain ⟨hl⟩ := StackOver.ofSliceMap_iso_of_iso P.property.1 Z.property.1
    P.property.2 Z.property.2 (ρ_ L)
  let y : (OnBase Y).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor :=
    (stackActionQuotientAtlasMap G Y B).left
  let a : (OnBase X).X.toSchPseudofunctor ⟶ (stackActionQuotient G X A).X.toSchPseudofunctor :=
    (stackActionQuotientAtlasMap G X A).left
  let u : (OnBase X).X.toSchPseudofunctor ⟶ (OnBase Y).X.toSchPseudofunctor :=
    (coherentActionUnderlyingMap G X A Y B i).left
  let v : (OnBase Y).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor :=
    (coherentActionUnderlyingMap G Y B Z F d).left
  have hv : v ≅ y := hg.symm ≪≫ Bicategory.whiskerLeftIso y hid ≪≫ ρ_ y
  exact ⟨Bicategory.whiskerLeftIso a hl.symm ≪≫ hs ≪≫ ht.symm ≪≫ Bicategory.whiskerLeftIso u hv⟩

end HodgeAtoms.Stack
