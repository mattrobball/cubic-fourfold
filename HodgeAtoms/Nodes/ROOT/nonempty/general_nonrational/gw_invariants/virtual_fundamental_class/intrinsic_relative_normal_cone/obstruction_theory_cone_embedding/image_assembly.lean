module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.closed_image

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Replace the map of an equivariant ambient model by its presentation-compatible image
subcone, keeping properties A, B, C and P for the same model data and the subcone
projection and action; property R is assumed for the given data only. -/
@[blueprint "obstruction_theory_cone_embedding_image_assembly"]
theorem obstructionTheoryConeEmbeddingImageAssembly
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (ambPic tgtPic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    {Ecal : StackInGroupoids.{0}}
    (coneData : RelativeClosedImmersionPackage
      (StackOver.ofSlice F hF hStk).X ambPic.CoGrothendieck)
    (coneAction : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
      coneData.cone coneData.coneProjection (StackOver.ofSlice F hF hStk).toBase)
    {A : (Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck) → Prop}
    {B : (ambPic ⟶ tgtPic) → Prop}
    {C : (Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck) →
      (ambPic ⟶ tgtPic) → StackInGroupoids.Hom coneData.ambient Ecal → Prop}
    {P : (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) →
      Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
        (StackOver.ofSlice F hF hStk).toBase →
      (Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck) → Prop}
    {R : (Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck) →
      (ambPic ⟶ tgtPic) → StackInGroupoids.Hom coneData.ambient Ecal →
      (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) →
      (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
        (StackOver.ofSlice F hF hStk).toBase) →
      Cones.EquivariantMorphism coneAction action → Prop}
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck)
    (picardMap : ambPic ⟶ tgtPic)
    (dualMap : StackInGroupoids.Hom coneData.ambient Ecal)
    (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
      (StackOver.ofSlice F hF hStk).toBase)
    (embedding : Cones.EquivariantMorphism coneAction action)
    (hA : A model)
    (hB : B picardMap)
    (hC : C model picardMap dualMap)
    (hEmbedding : embedding.φ =
      Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap)
    (hClosed : Stack.IsClosedImmersion (X := coneData.cone) (Y := Ecal)
      (Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap))
    (hProjection : Nonempty (dualMap ≫ π ≅ coneData.ambientProjection))
    (hP : P π action model)
    (_hR : R model picardMap dualMap π action embedding)
    (presentation : ∀ (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck)
      (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
        (StackOver.ofSlice F hF hStk).toBase),
      P π action model → ∀ D : ClosedSubstack Ecal,
      (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (c : T.as.unop.presheaf.obj (op ⊤))
        (x : Ecal.toSchPseudofunctor.obj T),
        D.objects.prop T x → D.objects.prop T ((action.m T.as.unop c).obj x)) →
      HasHomogeneousConePresentation (X := StackOver.ofSlice F hF hStk) π action D) :
    ∃ (image : PresentationCompatibleClosedSubconeStack
        (StackOver.ofSlice F hF hStk) Ecal)
      (e : Bicategory.Equivalence coneData.cone.toSchPseudofunctor
        image.subcone.toStack.toSchPseudofunctor),
      let ambient : StackOver Base :=
        ⟨Ecal, image.p.vcomp (StackOver.ofSlice F hF hStk).toBase⟩
      let incl := (ClosedSubstack.inclusionOver ambient image.subcone).left
      A model ∧ B picardMap ∧ C model picardMap dualMap ∧
      (∃ embedding' : Cones.EquivariantMorphism coneAction image.contractionAction,
        embedding'.φ = Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap) ∧
      Stack.IsClosedImmersion (X := coneData.cone) (Y := Ecal)
        (Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap) ∧
      Nonempty (dualMap ≫ image.p ≅ coneData.ambientProjection) ∧
      Nonempty (e.hom ≫ incl ≅ coneData.inclusion ≫ dualMap) ∧
      Nonempty ((e.hom ≫ incl) ≫ image.p ≅ coneData.coneProjection) ∧
      P image.p image.contractionAction model := by
  have hPresentation : ∀ D : ClosedSubstack Ecal,
      D.objects = saturatedImage (Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap) →
      HasHomogeneousConePresentation (X := StackOver.ofSlice F hF hStk) π action D :=
    fun D hD => presentation model π action hP D
      (saturatedImage_action_invariant embedding D (by rw [hEmbedding]; exact hD))
  obtain ⟨image, e, hp, haction, hembedding, hproj, hincl, hinclproj⟩ :=
    obstructionTheoryConeEmbeddingClosedImage F hF hStk hX ambPic tgtPic Ecal model
      coneData coneAction π action dualMap embedding hEmbedding hClosed hProjection
      hPresentation
  have key : ∀ (q : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (b : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal q
        (StackOver.ofSlice F hF hStk).toBase),
      q = π → HEq b action → P q b model := by
    intro q b hq hb
    subst hq
    exact (eq_of_heq hb) ▸ hP
  exact ⟨image, e, hA, hB, hC, hembedding, hClosed, hproj, hincl,
    hinclproj, key image.p image.contractionAction hp haction⟩

end HodgeAtoms
