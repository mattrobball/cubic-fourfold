module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.two_fibre_product_snd_closed_of_scheme_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The coarse moduli map induces a closed map on point spaces. -/
@[blueprint "coarse_map_points_closed_over_base"]
theorem coarseMap_pointsClosed_overBase {B : Scheme.{u}} [IsLocallyNoetherian B]
    (Y : StackOver B)
    (hDM : IsDeligneMumford Y.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom Y.X (ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Y hDM hSep hFT M π) :
    @IsClosedMap _ _
      (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M))
      (Classical.choose (stackPoints_map_continuous π)) := by
  have hsch : ∀ (U : Scheme.{u})
      (u : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace M)),
      @IsClosedMap _ _
        (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π u))
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack U))
        (Classical.choose (stackPoints_map_continuous
          (X := twoFibreProductStack π u) (Y := schemeStack U)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u))) := fun U u =>
    coarseMap_universallyClosed Y hDM hSep hFT M π hCoarse U u
  let target : StackInGroupoids.{u} := ofAlgSpace M
  have hclosed := twoFibreProductSnd_isClosedMap_of_scheme
    (X := Y.X) (Z := target) (T := target)
    (algebraicSpace_isArtinStack M) π (𝟙 target) hsch
  let fst : StackInGroupoids.Hom (twoFibreProductStack π (𝟙 target)) Y.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π (𝟙 target)
  let snd : StackInGroupoids.Hom (twoFibreProductStack π (𝟙 target)) target :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π (𝟙 target)
  let fMap := Classical.choose (stackPoints_map_continuous π)
  have hfMap_spec := Classical.choose_spec (stackPoints_map_continuous π)
  let fstMap := Classical.choose (stackPoints_map_continuous fst)
  have hfstMap_spec := Classical.choose_spec (stackPoints_map_continuous fst)
  let sndMap := Classical.choose (stackPoints_map_continuous snd)
  have hsndMap_spec := Classical.choose_spec (stackPoints_map_continuous snd)
  have hfst_surj : Function.Surjective fstMap := by
    intro q
    induction q using Quot.ind with
    | _ a =>
      rcases a with ⟨S, hS, x⟩
      let w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} π (𝟙 target)).obj ⟨op S⟩ :=
        ⟨x, (π.app ⟨op S⟩).toFunctor.obj x, Iso.refl _⟩
      refine ⟨Quot.mk _ ⟨S, hS, w⟩, ?_⟩
      exact hfstMap_spec.2 ⟨S, hS, w⟩
  have hcompat : ∀ z, fMap (fstMap z) = sndMap z := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with ⟨S, hS, w⟩
      have h1 : fstMap (Quot.mk _ ⟨S, hS, w⟩) =
          (Quot.mk _ ⟨S, hS, w.fst⟩ : StackPoints Y.X) :=
        hfstMap_spec.2 ⟨S, hS, w⟩
      have h2 : fMap (Quot.mk _ ⟨S, hS, w.fst⟩ : StackPoints Y.X) =
          Quot.mk _ ⟨S, hS, (π.app ⟨op S⟩).toFunctor.obj w.fst⟩ :=
        hfMap_spec.2 ⟨S, hS, w.fst⟩
      have h3 : sndMap (Quot.mk _ ⟨S, hS, w⟩) = Quot.mk _ ⟨S, hS, w.snd⟩ :=
        hsndMap_spec.2 ⟨S, hS, w⟩
      have h4 : (Quot.mk _ ⟨S, hS, (π.app ⟨op S⟩).toFunctor.obj w.fst⟩ :
            StackPoints target) = Quot.mk _ ⟨S, hS, w.snd⟩ := by
        refine Quot.sound ⟨S, hS, 𝟙 S, 𝟙 S, ⟨?_⟩⟩
        exact (target.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso w.iso
      exact (congrArg fMap h1).trans (h2.trans (h4.trans h3.symm))
  intro s hs
  have hs' : @IsClosed _
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π (𝟙 target)))
      (fstMap ⁻¹' s) :=
    @IsClosed.preimage _ _
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π (𝟙 target)))
      (dmFiniteTypeProperStacks.pointsTopology Y.X)
      fstMap hfstMap_spec.1 s hs
  have himg : (fMap '' s : Set (dmFiniteTypeProperStacks.points target)) =
      sndMap '' (fstMap ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := hfst_surj x
      exact ⟨z, hx, (hcompat z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fstMap z, hz, hcompat z⟩
  exact (congrArg (@IsClosed _ (dmFiniteTypeProperStacks.pointsTopology target)) himg).mpr
    (hclosed _ hs')

end HodgeAtoms.Stack
