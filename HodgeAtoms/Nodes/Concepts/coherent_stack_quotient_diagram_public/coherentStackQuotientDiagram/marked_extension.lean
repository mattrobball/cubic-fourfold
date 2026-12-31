module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs

public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection.api
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

theorem torsorComparison_extension_inv {S : Scheme.{0}}
    (P Q : FppfSliceStack S)
    {F₁ F₂ : (sliceExtension P.val).CoGrothendieck ⥤ Q.val.CoGrothendieck}
    (β : F₁ ≅ F₂) (t : (sliceExtension P.val).CoGrothendieck)
    (hβ : (Pseudofunctor.CoGrothendieck.forget Q.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison P.val).obj t).base) (β.hom.app t)) :
    ∃ e, (Pseudofunctor.CoGrothendieck.forget Q.val).map (β.inv.app t) = eqToHom e := by
  have hfac := IsHomLift.fac (Pseudofunctor.CoGrothendieck.forget Q.val)
    (𝟙 ((sliceExtensionTotalComparison P.val).obj t).base) (β.hom.app t)
  have hdom := IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget Q.val)
    (𝟙 ((sliceExtensionTotalComparison P.val).obj t).base) (β.hom.app t)
  have hcod := IsHomLift.codomain_eq (Pseudofunctor.CoGrothendieck.forget Q.val)
    (𝟙 ((sliceExtensionTotalComparison P.val).obj t).base) (β.hom.app t)
  have hhom_eq : (Pseudofunctor.CoGrothendieck.forget Q.val).map (β.hom.app t) =
      eqToHom (hdom.trans hcod.symm) := by
    have h' := congrArg (eqToHom hdom ≫ · ≫ eqToHom hcod.symm) hfac
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp] using h'.symm
  refine ⟨hcod.trans hdom.symm, ?_⟩
  have hid : (Pseudofunctor.CoGrothendieck.forget Q.val).map (β.hom.app t) ≫
      (Pseudofunctor.CoGrothendieck.forget Q.val).map (β.inv.app t) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, β.hom_inv_id_app t,
      CategoryTheory.Functor.map_id]
  rw [hhom_eq] at hid
  have h' := congrArg (eqToHom (hcod.trans hdom.symm) ≫ ·) hid
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.id_comp] using h'

set_option backward.isDefEq.respectTransparency false in
theorem torsorComparison_extension_vertical {S : Scheme.{0}} {G : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (P Q : FppfSliceStack S) (d : P.val ⟶ Q.val)
    (W : Q.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hW : W ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Q.val)
    (α : Pseudofunctor.CoGrothendieck.map
      (StackOver.ofSliceMap P.property.1 Q.property.1 P.property.2 Q.property.2 d).left ⋙
        sliceExtensionTotalComparison Q.val ≅
      sliceExtensionTotalComparison P.val ⋙ Pseudofunctor.CoGrothendieck.map d)
    (hv : ∀ t, (Pseudofunctor.CoGrothendieck.forget Q.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison P.val).obj t).base) (α.hom.app t)) :
    ∀ t, ∃ e, (W.map (α.inv.app t)).base.base = eqToHom e := by
  have hproj : ∀ {x y : StackActionQuotientTotal G A} (φ : x ⟶ y),
      φ.base.base = (stackActionQuotientProjection G A).map φ := by
    intro x y φ
    rw [stackActionQuotientProjection_map_base,
      Pseudofunctor.CoGrothendieck.forget_map]
  intro t
  obtain ⟨einv, heinv⟩ := torsorComparison_extension_inv P Q α t (hv t)
  refine ⟨?_, ?_⟩
  · exact (Functor.congr_obj hW _).trans
      (einv.trans (Functor.congr_obj hW _).symm)
  · rw [hproj, ← CategoryTheory.Functor.comp_map, Functor.congr_hom hW, heinv,
      eqToHom_trans, eqToHom_trans]

theorem torsorComparison_whisker
    {E : Type*} {J : Type*} {K : Type*} {L : Type*} {M : Type*}
    [Category* E] [Category* J] [Category* K] [Category* L] [Category* M]
    (D : E ⥤ J) (U : E ⥤ K) (V : J ⥤ L) (T : K ⥤ L) (W : L ⥤ M)
    (i : D ⋙ V ≅ U ⋙ T) (p : ∀ {x y : M}, (x ⟶ y) → Prop)
    (hv : ∀ t, p (W.map (i.inv.app t))) :
    ∃ a : U ⋙ (T ⋙ W) ⟶ D ⋙ (V ⋙ W), ∀ t, p (a.app t) :=
  ⟨Functor.whiskerRight i.inv W, hv⟩

theorem torsorComparison_extension_square {S : Scheme.{0}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {E : Type*} {J : Type*} {K : Type*} {L : Type*} [Category* E] [Category* J] [Category* K] [Category* L]
    (D : E ⥤ J) (U : E ⥤ K) (V : J ⥤ L) (T : K ⥤ L)
    (F : K ⥤ StackActionQuotientTotal H R) (W : L ⥤ StackActionQuotientTotal G A)
    (h : HasTorsorComparison ρ (X := X) R A F (T ⋙ W))
    (i : D ⋙ V ≅ U ⋙ T) (hv : ∀ t, ∃ e, (W.map (i.inv.app t)).base.base = eqToHom e) :
    HasTorsorComparison ρ (X := X) R A (U ⋙ F) (D ⋙ (V ⋙ W)) := by
  obtain ⟨a, ha⟩ := torsorComparison_whisker D U V T W i
    (fun {_ _} f => ∃ e, f.base.base = eqToHom e) hv
  exact torsorComparison_reindex ρ X R A F (T ⋙ W) h U (D ⋙ (V ⋙ W))
    a ha

set_option backward.isDefEq.respectTransparency false in
theorem torsorComparison_extension {S : Scheme.{0}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (P Q : FppfSliceStack S) (d : P.val ⟶ Q.val)
    (F : P.val.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (W : Q.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hW : W ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Q.val)
    (h : HasTorsorComparison ρ (X := X) R A F (Pseudofunctor.CoGrothendieck.map d ⋙ W)) :
    let D := Pseudofunctor.CoGrothendieck.map
      (StackOver.ofSliceMap P.property.1 Q.property.1 P.property.2 Q.property.2 d).left
    HasTorsorComparison ρ (X := X) R A (sliceExtensionTotalComparison P.val ⋙ F)
      (D ⋙ (sliceExtensionTotalComparison Q.val ⋙ W)) := by
  exact torsorComparison_extension_square ρ X R A _ (sliceExtensionTotalComparison P.val)
    (sliceExtensionTotalComparison Q.val) (Pseudofunctor.CoGrothendieck.map d) F W h
    (StackOver.ofSliceMapComparison P.property.1 Q.property.1 P.property.2 Q.property.2 d)
    (torsorComparison_extension_vertical X A P Q d W hW _
      (fun t => StackOver.ofSliceMapComparison_vertical P.property.1 Q.property.1
        P.property.2 Q.property.2 d t))

end HodgeAtoms.Stack
