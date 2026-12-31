module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.AffineLine

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the complement of the zero fibre of a deformation space is the pullback of the punctured
line, its projection to the ambient stack is flat of pure relative dimension one. -/
@[blueprint "stack_deformation_open_flat_dim"]
theorem openProjection_flat_pureRelativeDimension {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (b : StackInGroupoids.Hom (D.zero.openComplement D.total).1.X
      (schemeStack ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))).basicOpen
        (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit)).toScheme))
    (h : IsTwoCartesian D.openProjection.left b Z.toBase
      (schemeStackMap (((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))).basicOpen
        (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit)).ι ≫
          (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))))) :
    IsFlatMorphismDMStacks D.openProjection.left ∧
      IsPureRelativeDimensionDMStacks D.openProjection.left 1 := by
  let G := (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))).basicOpen
    (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit)
  let φ : G.toScheme ⟶ Spec (CommRingCat.of k) :=
    G.ι ≫ (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
  have hline : SmoothOfRelativeDimension 1
      (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) :=
    Stacks.AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_line _
  have hrel : SmoothOfRelativeDimension 1 φ := by
    have h₀ : SmoothOfRelativeDimension 0 G.ι := inferInstance
    exact smoothOfRelativeDimension_comp 0 1 G.ι
      (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
  obtain ⟨hsm, hpure⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension φ).1 hrel
  have : Flat φ := inferInstance
  have : LocallyOfFiniteType φ := inferInstance
  have hflat : IsFlatMorphismDMStacks (schemeStackMap φ) :=
    schemeStackMap_isFlatMorphismDMStacks
  have hdim : IsPureRelativeDimensionDMStacks (schemeStackMap φ) 1 :=
    schemeStackMap_isPureRelativeDimensionDMStacks
  obtain ⟨sq, hapex, -, hsnd⟩ := isTwoCartesian_swap h
  have H := twoCartesianSquare_snd_flat_pure sq hflat hdim
  obtain ⟨_, _, _, apex, _, snd, _, _⟩ := sq
  subst hapex
  have heq : snd = D.openProjection.left := eq_of_heq hsnd
  exact ⟨heq ▸ H.1, heq ▸ H.2⟩

end HodgeAtoms.Stack
