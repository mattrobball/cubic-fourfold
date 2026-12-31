module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.representation_intertwines
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every scheme base change of a proper morphism of Deligne–Mumford stacks induces a closed
map on point spaces. -/
@[blueprint "representable_proper_dm_morphism.closed"]
theorem representableProperDM_morphism_closed {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (_hf : IsProperStack f.left) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
        dmFiniteTypeProperStacks.points (twoFibreProductStack f.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack f.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _) (pT T t)) := by
  intro pT
  have hrep : IsRepresentableWith IsProperHom f.left :=
    (IsProperStack.iff_representable f.left).mp _hf
  intro T t
  obtain ⟨R, hR⟩ := hrep.2.2 T t
  have hUC : IsUniversallyClosedHom R.toBase := hR.2.2
  have hclosed : IsClosedMap (Points.map R.toBase) :=
    isClosedMap_of_isUniversallyClosedHom R.toBase hUC
  have hchoose : Classical.choose (stackPoints_map_continuous
        (X := twoFibreProductStack f.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t)) =
      stackPointsMap (X := twoFibreProductStack f.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t) := by
    funext x
    induction x using Quot.ind with
    | _ a =>
      rcases a with ⟨S, hS, a⟩
      have h1 := (Classical.choose_spec (stackPoints_map_continuous
        (X := twoFibreProductStack f.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t))).2 ⟨S, hS, a⟩
      have h2 := stackPointsMap_mk (X := twoFibreProductStack f.left t)
        (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t) S hS a
      exact h1.trans h2.symm
  have hpT : pT T t = stackPointsMap
        (X := twoFibreProductStack f.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t) := by
    have hpt : pT T t = Classical.choose (stackPoints_map_continuous
          (X := twoFibreProductStack f.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t)) :=
      pointsMaps_choose_eq (X := twoFibreProductStack f.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t)
    rw [hpt, hchoose]
  let _ : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
    dmFiniteTypeProperStacks.pointsTopology
  have hQA : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology
        (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})))
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
        (stackPointsMap (X := ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
          (Y := schemeStack T)
          (ofPresheafHom R.toBase :
            StackInGroupoids.Hom (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
              (schemeStack T))) :=
    closedAlgSpaceTransport (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) R.toBase hclosed
  obtain ⟨he, hhe⟩ := closedStackPointsEquivalenceHomeomorph
    (X := ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
    (Y := twoFibreProductStack f.left t)
    (R.bicategoricalEquivalence.hom :
        StackInGroupoids.Hom (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
          (twoFibreProductStack f.left t))
    (R.bicategoricalEquivalence.inv :
        StackInGroupoids.Hom (twoFibreProductStack f.left t)
          (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})))
    ⟨R.bicategoricalEquivalence.unit.symm⟩
    ⟨R.bicategoricalEquivalence.counit⟩
  have hcompEq := closedRepresentationIntertwines R
  have hφeq : stackPointsMap (X := twoFibreProductStack f.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t) =
      stackPointsMap (X := ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
          (Y := schemeStack T)
          (ofPresheafHom R.toBase :
            StackInGroupoids.Hom (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
              (schemeStack T)) ∘
        (⇑he.symm) := by
    funext x
    have h := congrFun hcompEq (he.symm x)
    rw [← hhe] at h
    simp only [Function.comp_apply] at h
    rw [he.apply_symm_apply] at h
    exact h
  rw [hpT, hφeq]
  exact hQA.comp he.symm.isClosedMap

end HodgeAtoms.Stack
