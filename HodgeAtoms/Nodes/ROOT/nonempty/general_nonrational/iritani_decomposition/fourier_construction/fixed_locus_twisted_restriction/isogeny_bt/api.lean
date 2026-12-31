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

import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.point_cartesian
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.classifying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_slice
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- Conjugate the lower edge by two equivalences to the same base,
preserving the Cartesian property for every square above it. -/
theorem descend_classifying_cartesian {S : Scheme.{u}} {P Q B : StackOver S}
    (e : StackOver.Hom P B) (he : e.left.IsFiberwiseEquiv)
    (b : StackOver.Hom P Q) (t : StackOver.Hom Q B) (ht : t.left.IsFiberwiseEquiv) :
    ∃ m : StackOver.Hom B B, ∀ {X Y : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom X Y) (f : StackInGroupoids.Hom X P.X)
      (g : StackInGroupoids.Hom Y Q.X) (p : StackInGroupoids.Hom X B.X)
      (q : StackInGroupoids.Hom Y B.X), IsTwoCartesian a f g b.left →
      ((f ≫ e.left : X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p) →
      ((g ≫ t.left : Y.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ q) →
      IsTwoCartesian a p q m.left := by
  let v : P.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := b.left
  obtain ⟨m, hm⟩ := descend_classifying_square e he b t
  obtain ⟨i⟩ := hm v (𝟙 P.X.toSchPseudofunctor) (𝟙 Q.X.toSchPseudofunctor) e.left t.left
    ((ρ_ v) ≪≫ (λ_ v).symm) (λ_ _) (λ_ _)
  have h : IsTwoCartesian e.left b.left m.left t.left :=
    isTwoCartesian_of_isFiberwiseEquiv he ht i.inv.as fun V =>
      ⟨i.hom.as.app V, congrArg (fun z => z.as.app V) i.inv_hom_id,
        congrArg (fun z => z.as.app V) i.hom_inv_id⟩
  refine ⟨m, ?_⟩
  intro X Y a f g p q ha j k
  exact isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot j k
    (isTwoCartesian_paste_left h (isTwoCartesian_swap ha) rfl rfl))

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))

/-- The change-of-group map for the one-dimensional torus is the
base change of a single endomorphism of its classifying stack. -/
theorem changeGroupMap_classifying_cartesian (ρ : T ⟶ T) :
    ∃ m : StackOver.Hom BT BT, ∀ (X : AffineEquivariantDMStack ℂ 1)
      (c : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
        (stackActionQuotientSliceStack T X.stack X.action).val).action),
      IsTorsorQuotientCoconeEvaluationId T X.stack (stackActionQuotientSliceStack T X.stack X.action)
        X.action c (𝟙 _) →
      let R := X.action.restrictGroup (yonedaGrp.map ρ)
      IsTwoCartesian (stackActionQuotientChangeGroupMap T ρ X.stack X.action c).left
        (stackActionQuotientForget T X.stack R).left
        (stackActionQuotientForget T X.stack X.action).left m.left := by
  obtain ⟨P, _, hp, h⟩ := equivariantChowPoint_exists (k := ℂ) 1
  let R := P.action.restrictGroup (yonedaGrp.map ρ)
  obtain ⟨d, hd⟩ := exists_identityEvaluationCocone_concrete T P.stack P.action
  have he := stackActionQuotientForget_point_isFiberwiseEquiv T P.stack R
    ((point_action_restrictGroup ρ P.action hp).trans hp)
  obtain ⟨m, hm⟩ := descend_classifying_cartesian (stackActionQuotientForget T P.stack R) he
    (stackActionQuotientChangeGroupMap T ρ P.stack P.action d)
    (stackActionQuotientForget T P.stack P.action)
    (stackActionQuotientForget_point_isFiberwiseEquiv T P.stack P.action hp)
  refine ⟨m, ?_⟩
  intro X c hc A
  obtain ⟨i, _⟩ := h X
  let l := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := X.action) (A' := P.action) i
  obtain ⟨c', hc'⟩ := exists_identityEvaluationCocone_concrete T X.stack A
  obtain ⟨d', hd'⟩ := exists_identityEvaluationCocone_concrete T P.stack R
  obtain ⟨sq⟩ := changeGroupMap_point_slice_cartesian T ρ X.stack P.stack X.action P.action hp
    i c d hc hd c' d' hc' hd'
  have hsq := ofSliceMap_twoCartesianSquareAt (stackActionQuotientSliceStack T X.stack A)
    (stackActionQuotientSliceStack T X.stack X.action)
    (stackActionQuotientSliceStack T P.stack P.action)
    (stackActionQuotientSliceStack T P.stack R) _ _ _ _ sq
  obtain ⟨s⟩ := stackActionQuotientMap_forget_iso T X.stack P.stack A R l
  obtain ⟨t⟩ := stackActionQuotientMap_forget_iso T X.stack P.stack X.action P.action i
  exact hm (stackActionQuotientChangeGroupMap T ρ X.stack X.action c).left
    (stackActionQuotientMap T X.stack P.stack A R l).left
    (stackActionQuotientMap T X.stack P.stack X.action P.action i).left _ _ hsq s t
end HodgeAtoms.Stack
