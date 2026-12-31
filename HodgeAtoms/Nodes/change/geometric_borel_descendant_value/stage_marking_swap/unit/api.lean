module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianAssembly
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unitCartesian.api

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
import all HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianAction.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.exists_identityEvaluationCocone

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}

theorem mixedSwap_vertical {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P : D ⥤ E) {F G H J : C ⥤ D} (θ : F ≅ G) (β : H ≅ G) (γ : H ≅ J)
    (hθ : ∀ z, ∃ h, P.map (θ.hom.app z) = eqToHom h)
    (hβ : ∀ z, ∃ h, P.map (β.hom.app z) = eqToHom h)
    (hγ : ∀ z, ∃ h, P.map (γ.hom.app z) = eqToHom h) :
    ∃ e : F ≅ J, ∀ z, ∃ h, P.map (e.hom.app z) = eqToHom h := by
  refine ⟨θ ≪≫ β.symm ≪≫ γ, fun z => ?_⟩
  obtain ⟨a, ha⟩ := hθ z
  obtain ⟨b, hb⟩ := hβ z
  obtain ⟨c, hc⟩ := hγ z
  have hb' : P.map (β.inv.app z) = eqToHom b.symm := by
    apply (cancel_epi (P.map (β.hom.app z))).mp
    rw [← Functor.map_comp, Iso.hom_inv_id_app, P.map_id, hb, eqToHom_trans]
    rfl
  exact ⟨a.trans (b.symm.trans c), by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, ha, hb', hc,
      eqToHom_trans]⟩

theorem mixedSwap_marked_unit_iso
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G))
    (i : ∀ z : X.val.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A X.property.1).ev z.base).obj (L.pt z) ≅
        (actionSectionFunctor A X.property.1).obj (op z))
    (hi : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (i z).hom)
    (hL : ∀ {z z' : X.val.CoGrothendieck} (h : z ⟶ z'),
      ((i z').hom ≫ (actionSectionFunctor A X.property.1).map h.op ≫ (i z).inv) ≫
        (((trivialTorsorPointedFamily G).evaluation A X.property.1).ev z.base).map (L.hom h) =
          ((trivialTorsorPointedFamily G).evaluation A X.property.1).θ h.base (L.pt z')) :
    let PA := stackActionQuotientSlicePresentation G X A
    let jA := (stackActionQuotient_unit_marked_exists G X A).choose
    ∃ θ : Pseudofunctor.CoGrothendieck.map jA ⋙ PA.2.val.functor ≅ L.functor,
      ∀ z, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app z) = eqToHom h := by
  intro PA jA
  obtain ⟨q, hq⟩ := exists_identityEvaluationCocone G X A
  obtain ⟨N, mk, hmk, hrel, θ, hθ⟩ :=
    (stackActionQuotient_unit_marked_exists G X A).choose_spec.2
  obtain ⟨β, hβ⟩ := exists_markedLift_iso_of_evaluationId G X A q hq
    N.functor (markedLift_proj_obj A N) (markedLiftLabel A N)
    (fun z _ ε _ b => markedLiftLabel_push_π_op A N z ε b) mk hmk
    (fun {x y} f => by
      obtain ⟨m⟩ := nonempty_markedLift_label_hom A N f
      exact ⟨m, hrel f m⟩)
  obtain ⟨γ, hγ⟩ := exists_unitLift_iso_of_evaluationId G X A q hq L i hi hL
  exact mixedSwap_vertical (stackActionQuotientProjection G A) θ β γ hθ hβ hγ

theorem mixedSwap_unitCartesian (α : A.action ⟶ B.action) :
    IsTwoCartesian (stackActionQuotientAtlasMap G X A).left
      (coherentActionUnderlyingMap G X A Y B α).left
      (stackActionQuotientMap G X Y A B α).left (stackActionQuotientAtlasMap G Y B).left := by
  let jA := (stackActionQuotient_unit_marked_exists G X A).choose
  let jB := (stackActionQuotient_unit_marked_exists G Y B).choose
  obtain ⟨LA, iA, LB, iB, N, hiA, hLA, hiB, hLB, hN, fullA, essA, fullB⟩ :=
    exists_equivariantUnitLift_natural G A B X.property.1 Y.property.1 α
  obtain ⟨θA, hθA⟩ := mixedSwap_marked_unit_iso G X A LA iA hiA hLA
  obtain ⟨θB, hθB⟩ := mixedSwap_marked_unit_iso G Y B LB iB hiB hLB
  have hx := stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property
  have hy := stackActionQuotient_isStack G Y B _ _ (stackActionQuotientSlicePresentation G Y B).2.property
  obtain ⟨ex⟩ := StackOver.ofSliceMap_iso_ofSlice_map_exists X.property.1 hx.1 X.property.2 hx.2 jA
  obtain ⟨ey⟩ := StackOver.ofSliceMap_iso_ofSlice_map_exists Y.property.1 hy.1 Y.property.2 hy.2 jB
  refine isTwoCartesian_of_iso_top_bot ex ey ?_
  exact quotientEvaluation_unitCartesian_of_unitLifts G X Y A B α jA jB
    LA.functor LB.functor LA.functor_forget LB.functor_forget N hN fullA essA fullB
    θA hθA θB hθB

end HodgeAtoms.Stack
