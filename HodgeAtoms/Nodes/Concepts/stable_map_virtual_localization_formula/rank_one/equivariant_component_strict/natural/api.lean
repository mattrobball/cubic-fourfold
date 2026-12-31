module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor.naturality.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.total.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

universe w z v u v' u'

/-- The section functor commutes strictly with the functor induced by a strong
transformation (the isomorphism in `grothSectionFunctor_naturality` has identity
components). -/
theorem Stack.grothSectionFunctor_comp_map_eq {B : Type u} [Category.{v} B]
    {P Q : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
    [ha : ∀ b, IsGroupoid (P.obj b)] [hg : ∀ b, IsGroupoid (Q.obj b)]
    {C : Type u'} [Category.{v'} C] (L : Cᵒᵖ ⥤ B) (α : P ⟶ Q) :
    Stack.grothSectionFunctor P L ⋙ Pseudofunctor.Grothendieck.map α =
      (Pseudofunctor.CoGrothendieck.map (L.toPseudofunctor.whiskerLeft α)).op ⋙
        Stack.grothSectionFunctor Q L := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y φ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.comp_map]
  change (Pseudofunctor.Grothendieck.map α).map ((Stack.grothSectionFunctor P L).map φ) =
    (Stack.grothSectionFunctor Q L).map
      ((Pseudofunctor.CoGrothendieck.map (L.toPseudofunctor.whiskerLeft α)).op.map φ)
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  refine (Category.id_comp _).trans ?_
  symm
  refine @IsIso.inv_eq_of_hom_inv_id _ _ _ _ _ ((hg _).all_isIso _) _ ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Cat.Hom.toNatIso (α.naturality _)).hom_inv_id_app_assoc _ _)).trans ?_
  refine (Functor.map_comp _ _ _).symm.trans ?_
  have : IsIso φ.unop.fiber := (ha _).all_isIso _
  exact (congrArg _ (IsIso.hom_inv_id φ.unop.fiber)).trans (CategoryTheory.Functor.map_id _ _)

local notation "Y(" X ")" => StackOver.ofSlice (X).val (X).property.1 (X).property.2
variable {S : Scheme.{0}} {G : Grp (Over S)}

/-- Recovery of an arbitrary test diagram commutes with an equivariant transformation. -/
theorem recoveryFunctor_whisker_eq {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) H)
    (a : D.action ⟶ A.action)
    (hF : ∀ U, IsGroupoid (F.obj ⟨U⟩)) (hH : ∀ U, IsGroupoid (H.obj ⟨U⟩))
    {C : Type 1} [Category.{0} C] (V : C ⥤ F.CoGrothendieck) :
    coherentActionRecoveryFunctor D hF V ⋙ Pseudofunctor.Grothendieck.map a =
      coherentActionRecoveryFunctor A hH
        (V ⋙ Pseudofunctor.CoGrothendieck.map
          (D.restrict ▸ A.restrict ▸ (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft a :
            F ⟶ H)) := by
  obtain ⟨d, rfl⟩ := D
  obtain ⟨q, rfl⟩ := A
  have : ∀ b, IsGroupoid (d.obj b) :=
    fun b => action_fiber_isGroupoid ⟨d, rfl⟩ hF b.as
  have : ∀ b, IsGroupoid (q.obj b) :=
    fun b => action_fiber_isGroupoid ⟨q, rfl⟩ hH b.as
  exact congrArg (fun f => V.op ⋙ f)
    (Stack.grothSectionFunctor_comp_map_eq (yonedaGrp.obj G).singleObjSection.toFunctor a)

/-- Recovery commutes with the functor induced by an equivariant morphism. -/
@[blueprint "HodgeAtoms.recoveryFunctor_vcomp"]
theorem recoveryFunctor_vcomp {Z X : FppfSliceStack S}
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (a : D.action ⟶ A.action)
    {W : StackInGroupoids.{0}} (p : StackInGroupoids.Hom W (Y(Z)).X) :
    coherentActionRecoveryFunctor D Z.property.1
      (Pseudofunctor.CoGrothendieck.map p ⋙ sliceExtensionTotalComparison Z.val) ⋙
      Pseudofunctor.Grothendieck.map a =
    coherentActionRecoveryFunctor A X.property.1
      (Pseudofunctor.CoGrothendieck.map (p.vcomp
        (coherentActionUnderlyingMap G Z D X A a).left) ⋙ sliceExtensionTotalComparison X.val) := by
  let α : Z.val ⟶ X.val := D.restrict ▸ A.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft a
  refine (recoveryFunctor_whisker_eq D A a Z.property.1 X.property.1
    (Pseudofunctor.CoGrothendieck.map p ⋙ sliceExtensionTotalComparison Z.val)).trans ?_
  apply congrArg (coherentActionRecoveryFunctor A X.property.1)
  rw [coherentActionUnderlyingMap_eq]
  have h := StackOver.ofSliceMap_total_eq Z.property.1 X.property.1 Z.property.2 X.property.2 α
  exact (congrArg (fun t => Pseudofunctor.CoGrothendieck.map p ⋙ t) h.symm).trans
    (congrArg (fun t => t ⋙ sliceExtensionTotalComparison X.val)
      (Pseudofunctor.CoGrothendieck.map_comp_eq p
        (StackOver.ofSliceMap Z.property.1 X.property.1 Z.property.2 X.property.2 α).left).symm)

end HodgeAtoms
