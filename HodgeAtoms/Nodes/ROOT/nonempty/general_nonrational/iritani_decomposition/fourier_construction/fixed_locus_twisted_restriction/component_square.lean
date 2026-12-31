module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
set_option backward.isDefEq.respectTransparency false

/-- Restrict the slice comparison to the selected component, retaining the
pullback square and full faithfulness of both vertical arrows. -/
theorem bigJFixed_component_square {Q R F : StackOver S} (hR : IsSeparatedDMFiniteType R)
    (π : StackOver.Hom Q R) (c : ConnectedComponents (StackPoints R.X))
    (i : StackOver.Hom F R) (hi : IsStackConnectedComponentInclusion i.left c)
    (D : ClosedSubstack Q.X)
    (hD : ∀ (U : Scheme.{0}) (x : Q.X.toSchPseudofunctor.obj ⟨op U⟩),
      D.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.X from stackPointsMap π.left (StackPoints.ofObj x u)) = c)
    (ho : representableOpenImmersion Q.X.toSchPseudofunctor
      (D.toStackOver Q).X.toSchPseudofunctor (D.inclusionOver Q).left)
    {X M : FppfSliceStack S} (E : StackOver.Hom Q (OnBase X))
    (hE : ∀ V, (E.left.app V).toFunctor.IsEquivalence)
    (r : StackOver.Hom R (OnBase M))
    (hr : ∀ V, Nonempty (r.left.app V).toFunctor.FullyFaithful)
    (α : X.val ⟶ M.val)
    (h : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (π.left.vcomp r.left))) :
    let u := D.inclusionOver Q
    ∃ q : StackOver.Hom (D.toStackOver Q) F,
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (q.left.vcomp i.left) (u.left.vcomp π.left)) ∧
      IsTwoCartesian q.left u.left i.left π.left ∧
      let j := u.left.vcomp E.left
      let k := i.left.vcomp r.left
      Nonempty (j ≫ sliceExtensionMap α ≅ q.left ≫ k) ∧
      (∀ V, Nonempty (j.app V).toFunctor.FullyFaithful) ∧
      ∀ V, Nonempty (k.app V).toFunctor.FullyFaithful := by
  intro u
  obtain ⟨q, ⟨e⟩, hc⟩ := bigJFixed_component_pullback hR π c i hi D hD ho
  refine ⟨q, ⟨e⟩, hc, ⟨?_⟩, ?_, ?_⟩
  · exact (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left h.some ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e.symm r.left ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _)
  · rintro ⟨⟨U⟩⟩
    obtain ⟨faith, full⟩ := representableOpenImmersion_fibre_fullyFaithful u.left ho U
    let := hE ⟨op U⟩
    exact ⟨(Functor.FullyFaithful.ofFullyFaithful (u.left.app ⟨op U⟩).toFunctor).comp
      (Functor.FullyFaithful.ofFullyFaithful (E.left.app ⟨op U⟩).toFunctor)⟩
  · rintro ⟨⟨U⟩⟩
    obtain ⟨faith, full⟩ := representableOpenImmersion_fibre_fullyFaithful i.left
      (isStackConnectedComponentInclusion_open hi) U
    exact ⟨(Functor.FullyFaithful.ofFullyFaithful (i.left.app ⟨op U⟩).toFunctor).comp
      (hr ⟨op U⟩).some⟩

end HodgeAtoms
