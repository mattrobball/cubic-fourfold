module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_vertical
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.exists_identityEvaluationCocone
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
variable {S : Scheme.{0}}
set_option quotPrecheck false
local notation "D" => (Over.forget S).op.toPseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- A slice extension followed by an absolute map agrees along the
canonical inclusion with the composite of its slice comparisons. -/
theorem bigJFixed_label_slice {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {j : F ⟶ (D).comp (sliceExtension F)} {k : G ⟶ (D).comp (sliceExtension G)}
    (hj : IsSliceInclusion.{1,0,0,1} F j) (hk : IsSliceInclusion.{1,0,0,1} G k)
    (f : F ⟶ G) (b : sliceExtension G ⟶ Z) (d : G ⟶ (D).comp Z)
    (e : k ≫ (D).whiskerLeft b ≅ d) :
    Nonempty (j ≫ (D).whiskerLeft (sliceExtensionMap f ≫ b) ≅ f ≫ d) := by
  obtain ⟨i⟩ := sliceInclusion_mapIso f hj hk
  exact ⟨Bicategory.whiskerLeftIso j ((D).whiskerLeftComp _ _) ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso f e⟩

variable (H : Grp (Over S)) [IsAffineHom H.X.hom] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom] (X Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj H) X.val
local notation "P" => stackActionQuotientSlicePresentation H X A
local notation "Q" => stackActionQuotientSlicePresentation H Y B
local notation "M" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a descended cocone back to the quotient of the trivial
action recovers the original equivariant composite on all labels. -/
theorem bigJFixed_label_cocone (α : (A).action ⟶ B.action)
    (Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) (hZ : (∀ U : (Over S)ᵒᵖ,
      IsGroupoid (((D).comp Z).obj ⟨U⟩)) ∧ ((D).comp Z).IsStack (Scheme.fppfTopology.over S))
    (c : B.action ⟶ (π).comp ((D).comp Z)) (d : (Q).1 ⟶ (D).comp Z)
    (hd : IsTorsorQuotientCoconeEvaluationId H Y ⟨_,hZ⟩ B c d)
    (r : (A).action ⟶ (π).comp (P).1)
    (hr : IsTorsorQuotientCoconeEvaluationId H X
      ⟨(P).1,stackActionQuotient_isStack H X A _ _ (P).2.property⟩ A r (𝟙 _))
    {j : (P).1 ⟶ (D).comp (sliceExtension (P).1)}
    {k : (Q).1 ⟶ (D).comp (sliceExtension (Q).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (P).1 j) (hk : IsSliceInclusion.{1,0,0,1} (Q).1 k)
    (b : sliceExtension (Q).1 ⟶ Z) (e : k ≫ (D).whiskerLeft b ≅ d) :
    Nonempty ((r ≫ (π).whiskerLeft j) ≫ (π).whiskerLeft
      ((D).whiskerLeft ((stackActionQuotientMap H X Y A B α).left ≫ b)) ≅ α ≫ c) := by
  let f := stackActionQuotientSliceMap H X Y A B α
  have hf : (stackActionQuotientMap H X Y A B α).left = sliceExtensionMap f := by
    unfold stackActionQuotientMap
    exact StackOver.ofSliceMap_left _ _ _ _ _
  obtain ⟨i⟩ := bigJFixed_label_slice hj hk f b d e
  obtain ⟨l⟩ := bigJFixed_label_descend H X r i
  have hd' := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap H (X := X) («A» := A) α hd
  obtain ⟨t⟩ := quotientEvaluation_coconeIso H r hr ⟨_,hZ⟩ (α ≫ c) (f ≫ d) hd'
  rw [hf]
  exact ⟨α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso r ((π).whiskerLeftComp _ _).symm ≪≫ l ≪≫ t⟩

set_option backward.isDefEq.respectTransparency false in
/-- A bundle fixed by the kernel of the fixed quotient projection is
fixed on all labels of the equivariant composite with a descended map. -/
theorem bigJFixed_label_action (α : (A).action ⟶ B.action)
    {desc : _} (hp : IsTorsorQuotientCoconeEvaluation (𝟙 H) X X A (𝟙 _) desc)
    (Z : StackInGroupoids.{0}) (hZ : (∀ U : (Over S)ᵒᵖ,
      IsGroupoid (((D).comp Z.toSchPseudofunctor).obj ⟨U⟩)) ∧
      ((D).comp Z.toSchPseudofunctor).IsStack (Scheme.fppfTopology.over S))
    (c : B.action ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (d : (Q).1 ⟶ (D).comp Z.toSchPseudofunctor)
    (hd : IsTorsorQuotientCoconeEvaluationId H Y ⟨_,hZ⟩ B c d)
    {k : (Q).1 ⟶ (D).comp (sliceExtension (Q).1)}
    (hk : IsSliceInclusion.{1,0,0,1} (Q).1 k)
    (b : sliceExtension (Q).1 ⟶ Z.toSchPseudofunctor) (e : k ≫ (D).whiskerLeft b ≅ d)
    (L : StackFiniteLocallyFreeModule Z)
    (h : ∀ (z : (stackActionQuotient H X A).X.toSchPseudofunctor.CoGrothendieck)
      (a : z ⟶ z), a.base = 𝟙 z.base →
        (M (trivialActionQuotientProjection H X desc hp).left).map a = 𝟙 _ →
          ∀ s, L.carrier.val.map ((M b).map
            ((M (stackActionQuotientMap H X Y A B α).left).map a)).op s = s)
    (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) :
    ∀ s, L.carrier.val.map (bigJFixed_label_loop U x g (α ≫ c)).op s = s := by
  obtain ⟨r,hr⟩ := exists_identityEvaluationCocone H X A
  obtain ⟨j,hj⟩ := exists_isSliceInclusion (P).1
  obtain ⟨w⟩ := bigJFixed_label_cocone H X Y B α Z.toSchPseudofunctor hZ c d hd r hr hj hk b e
  refine bigJFixed_label_zero H X hp r hr hj L ((stackActionQuotientMap H X Y A B α).left ≫ b)
    (α ≫ c) w ?_ U x g
  rw [Pseudofunctor.CoGrothendieck.map_comp_eq]
  exact h

end HodgeAtoms
