module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.natural
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.point
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- Descend the base arrow of a commuting square along the equivalence
from the point quotient to the classifying stack. -/
theorem descend_classifying_square {S : Scheme.{u}} {P Q B : StackOver S}
    (e : StackOver.Hom P B) (he : e.left.IsFiberwiseEquiv)
    (b : StackOver.Hom P Q) (t : StackOver.Hom Q B) :
    ∃ m : StackOver.Hom B B, ∀ {X Y : SchPseudofunctor.{u}}
      (a : X ⟶ Y) (f : X ⟶ P.X.toSchPseudofunctor) (g : Y ⟶ Q.X.toSchPseudofunctor)
      (p : X ⟶ B.X.toSchPseudofunctor) (q : Y ⟶ B.X.toSchPseudofunctor),
      (a ≫ g ≅ f ≫ b.left) → (f ≫ e.left ≅ p) → (g ≫ t.left ≅ q) →
      Nonempty (a ≫ q ≅ p ≫ m.left) := by
  let u : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := e.left
  let v : P.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := b.left
  let w : Q.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := t.left
  let s : B.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := B.toBase
  let z : Q.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := Q.toBase
  let y : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := P.toBase
  have : ∀ a, (u.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he a.as.unop
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence u
  let r : B.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := E.inv
  have c : r ≫ u ≅ 𝟙 B.X.toSchPseudofunctor := E.counit
  let m := r ≫ v ≫ w
  have hm : m ≫ s ≅ s :=
    α_ r (v ≫ w) s ≪≫ Bicategory.whiskerLeftIso r
      (α_ v w s ≪≫ Bicategory.whiskerLeftIso v (eqToIso (show w ≫ s = z from Over.w t)) ≪≫
       eqToIso (show v ≫ z = y from Over.w b) ≪≫ (eqToIso (show u ≫ s = y from Over.w e)).symm) ≪≫
      (α_ r u s).symm ≪≫ Bicategory.whiskerRightIso c s ≪≫ λ_ s
  let M : StackOver.Hom B B := Over.homMk m (hom_schemeStack_eq_of_iso hm)
  have h : u ≫ m ≅ v ≫ w :=
    (α_ u r (v ≫ w)).symm ≪≫ Bicategory.whiskerRightIso E.unit.symm _ ≪≫ λ_ _
  refine ⟨M, ?_⟩
  intro X Y a f g p q i j k
  exact ⟨Bicategory.whiskerLeftIso a k.symm ≪≫ (α_ a g w).symm ≪≫
    Bicategory.whiskerRightIso i w ≪≫ α_ f v w ≪≫ Bicategory.whiskerLeftIso f h.symm ≪≫
    (α_ f u m).symm ≪≫ Bicategory.whiskerRightIso j m⟩

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))

/-- Change of group on quotient stacks covers a single map on the classifying
stack, independently of the action and choice of identity evaluation unit. -/
theorem changeGroupMap_over_classifying (ρ : T ⟶ T) :
    ∃ m : StackOver.Hom BT BT, ∀ (X : AffineEquivariantDMStack ℂ 1)
      (c : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
        (stackActionQuotientSliceStack T X.stack X.action).val).action),
      IsTorsorQuotientCoconeEvaluationId T X.stack (stackActionQuotientSliceStack T X.stack X.action)
        X.action c (𝟙 _) →
      let R := X.action.restrictGroup (yonedaGrp.map ρ)
      Nonempty (((stackActionQuotientChangeGroupMap T ρ X.stack X.action c).left ≫
        (stackActionQuotientForget T X.stack X.action).left :
        (stackActionQuotient T X.stack R).X.toSchPseudofunctor ⟶ (BT).X.toSchPseudofunctor) ≅
        (stackActionQuotientForget T X.stack R).left ≫ m.left) := by
  obtain ⟨P, _, hp, h⟩ := equivariantChowPoint_exists (k := ℂ) 1
  let R := P.action.restrictGroup (yonedaGrp.map ρ)
  obtain ⟨d, hd⟩ := exists_identityEvaluationCocone_concrete T P.stack P.action
  have he := stackActionQuotientForget_point_isFiberwiseEquiv T P.stack R
    ((point_action_restrictGroup ρ P.action hp).trans hp)
  obtain ⟨m, hm⟩ := descend_classifying_square (stackActionQuotientForget T P.stack R) he
    (stackActionQuotientChangeGroupMap T ρ P.stack P.action d)
    (stackActionQuotientForget T P.stack P.action)
  refine ⟨m, ?_⟩
  intro X c hc A
  obtain ⟨i, _⟩ := h X
  let l := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := X.action) (A' := P.action) i
  obtain ⟨n⟩ := changeGroupMap_evaluation_naturality ρ X.stack P.stack X.action P.action i c d hc hd
  obtain ⟨s⟩ := stackActionQuotientMap_forget_iso T X.stack P.stack A R l
  obtain ⟨t⟩ := stackActionQuotientMap_forget_iso T X.stack P.stack X.action P.action i
  exact hm (X := (stackActionQuotient T X.stack A).X.toSchPseudofunctor)
    (Y := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor)
    (stackActionQuotientChangeGroupMap T ρ X.stack X.action c).left
    (stackActionQuotientMap T X.stack P.stack A R l).left
    (stackActionQuotientMap T X.stack P.stack X.action P.action i).left _ _ n s t

end HodgeAtoms.Stack
