module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {B : Scheme.{u}} {X : StackOver B}

local notation "stackOf" Z => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- A reduced scheme mapping set-theoretically into a closed substack lifts into it. -/
theorem liftClosed_of_reduced_points (Z : ClosedSubstack X.X)
    {N : Over B} [IsReduced N.left] (p : StackOver.Hom (stackOf N) X)
    (hp : ∀ x, stackPointsMap p.left x ∈ Set.range (stackPointsMap (Z.inclusionOver X).left)) :
    ∃ q : StackOver.Hom (stackOf N) (Z.toStackOver X),
      q.left.vcomp (Z.inclusionOver X).left = p.left := by
  have h := ClosedSubstack.map_mem_of_isReduced_of_fieldPoints (U := N.left) p.left Z
  have hf : ∀ (S : Scheme.{u}), IsSpecOfField S →
      ∀ g : (schemeStack N.left).toSchPseudofunctor.obj ⟨op S⟩,
        Z.objects.prop ⟨op S⟩ ((p.left.app ⟨op S⟩).toFunctor.obj g) := by
    intro S hS g
    obtain ⟨⟨a⟩, ha⟩ := hp (Quot.mk _ ⟨S, hS, g⟩)
    obtain ⟨A, hA, y⟩ := a
    erw [stackPointsMap_mk, stackPointsMap_mk] at ha
    exact Z.mem_of_points_eq ⟨S, hS, _⟩ ⟨A, hA, y.obj⟩ ha.symm y.property
  exact ⟨Z.liftOverStack p (h hf), Z.liftOverStack_comp p (h hf)⟩

/-- A map missing the closed image on stack points lifts to the open complement. -/
theorem liftOpenComplement_of_points (Z : ClosedSubstack X.X)
    {G : StackOver B} (p : StackOver.Hom G X)
    (hp : ∀ x, stackPointsMap p.left x ∉ Set.range (stackPointsMap (Z.inclusionOver X).left)) :
    ∃ q : StackOver.Hom G (Z.openComplement X).1,
      q.left.vcomp (Z.openComplement X).2.left = p.left := by
  let P := Z.openComplementObjects X.X
  have h : ∀ T (w : G.X.toSchPseudofunctor.obj T),
      P.prop T ((p.left.app T).toFunctor.obj w) := by
    intro T w K inst f hf
    have hK : IsSpecOfField (Spec (.of K)) := ⟨CommRingCat.of K, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let x := (G.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w
    have e := (Cat.Hom.toNatIso (p.left.naturality f.op.toLoc)).app w
    have hz := @CategoryTheory.ObjectProperty.prop_of_iso _ _ (Z.objects.prop _)
      (Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _) _ _ e.symm hf
    exact hp (Quot.mk _ ⟨_, hK, x⟩) ⟨Quot.mk _ ⟨_, hK, ⟨_, hz⟩⟩, by erw [stackPointsMap_mk, stackPointsMap_mk]; rfl⟩
  let q : StackInGroupoids.Hom G.X (Z.openComplement X).1.X :=
    IntegralSubstack.fullSubstackLift P (Z.openComplement_isStack X.X) p.left h
  have eq : q.vcomp (Z.openComplement X).2.left = p.left :=
    IntegralSubstack.fullSubstackLift_comp_ι P (Z.openComplement_isStack X.X) p.left h
  have key : ∀ {a b c d : StackInGroupoids.{u}} (f : a ⟶ b) (g : b ⟶ c) (m : a ⟶ c)
      (t : c ⟶ d) (s : a ⟶ d), f ≫ g = m → m ≫ t = s → f ≫ g ≫ t = s := by
    intro a b c d f g m t s h₁ h₂
    rw [← Category.assoc, h₁, h₂]
  exact ⟨Over.homMk q (key q (Z.openComplement X).2.left p.left X.toBase G.toBase eq (Over.w p)), eq⟩

end HodgeAtoms.Stack
