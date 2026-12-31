module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.specializationFlatPullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat base change of deformation specialization along a parameter-preserving flat map `m`
whose projection square is 2-Cartesian over a flat map `p`. If `c` is the induced 2-Cartesian
map of zero fibres and is flat of the same pure relative dimension, then flat pullback along `c`
sends specialization to specialization after flat pullback along `p`. -/
theorem stackDeformationSpecialization_flatPullback_of_isTwoCartesian {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (p : StackOver.Hom Z₁ Z)
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total)
    (ht : IsFlatMorphismDMStacks D.parameter) (ht₁ : IsFlatMorphismDMStacks D₁.parameter)
    (hop : IsFlatMorphismDMStacks D.openProjection.left)
    (hopdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hop₁ : IsFlatMorphismDMStacks D₁.openProjection.left)
    (hopdim₁ : IsPureRelativeDimensionDMStacks D₁.openProjection.left 1)
    (hp : IsFlatMorphismDMStacks p.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks p.left n)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (hC₁ : IsSeparatedDMFiniteType (D₁.zero.toStackOver D₁.total))
    (m : StackOver.Hom D₁.total D.total)
    (hpar : m.left.vcomp D.parameter = D₁.parameter)
    (hmsq : IsTwoCartesian m.left D₁.projection.left D.projection.left p.left)
    (hm : IsFlatMorphismDMStacks m.left) (hmn : IsPureRelativeDimensionDMStacks m.left n)
    (c : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total))
    (hc : IsTwoCartesian c.left (D₁.zero.inclusionOver D₁.total).left
      (D.zero.inclusionOver D.total).left m.left)
    (hcflat : IsFlatMorphismDMStacks c.left) (hcn : IsPureRelativeDimensionDMStacks c.left n)
    (k : ℤ) (x : rationalChowGroup Z.X k) :
    rationalChowFlatPullback hC₁ hC c hcflat n hcn k
        (stackDeformationSpecialization D hZ hD ht hop hopdim k x) =
      stackDeformationSpecialization D₁ hZ₁ hD₁ ht₁ hop₁ hopdim₁ (k + (n : ℤ))
        (rationalChowFlatPullback hZ₁ hZ p hp n hn k x) := by
  obtain ⟨o, ho⟩ := exists_openComplement_map_deformation D D₁ m hpar
  have hcart' : IsTwoCartesian D₁.projection.left m.left p.left D.projection.left :=
    isTwoCartesian_swap hmsq
  have hapex : IsTwoCartesian (D₁.zero.openComplement D₁.total).2.left o.left m.left
      (D.zero.openComplement D.total).2.left :=
    isTwoCartesian_swap ho
  have hpaste : IsTwoCartesian D₁.openProjection.left o.left p.left D.openProjection.left := by
    refine isTwoCartesian_paste_left hcart' hapex ?_ ?_
    · exact StackDeformationSpace.openProjection_left D₁
    · exact StackDeformationSpace.openProjection_left D
  have hoP : IsTwoCartesian o.left D₁.openProjection.left D.openProjection.left p.left :=
    isTwoCartesian_swap hpaste
  exact stackDeformationSpecialization_flatPullback
    (p := p) (D := D) (D₁ := D₁) (hZ := hZ) (hZ₁ := hZ₁) (hD := hD) (hD₁ := hD₁)
    (ht := ht) (ht₁ := ht₁) (hop := hop) (hopdim := hopdim) (hop₁ := hop₁)
    (hopdim₁ := hopdim₁) (hp := hp) (n := n) (hn := hn) (m := m) (hpar := hpar)
    (c₀ := c) (hc₀ := hc) (hC := hC) (hC₁ := hC₁) (hc₀flat := hcflat) (hc₀n := hcn)
    (o := o) (ho := ho) (hoP := hoP) (hm := hm) (hmn := hmn) (k := k) (x := x)

/-- Flat base change of deformation specialization along a Cartesian base change of the test
map: the parameter-preserving flat map of deformations, its induced map of zero fibres, and the
specialization identity exist together. -/
theorem stackDeformationSpecialization_flatPullback_of_cartesian {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    (sq : IsTwoCartesian q.left w₁.left w.left p.left)
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total)
    (ht : IsFlatMorphismDMStacks D.parameter) (ht₁ : IsFlatMorphismDMStacks D₁.parameter)
    (hop : IsFlatMorphismDMStacks D.openProjection.left)
    (hopdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hop₁ : IsFlatMorphismDMStacks D₁.openProjection.left)
    (hopdim₁ : IsPureRelativeDimensionDMStacks D₁.openProjection.left 1)
    (hp : IsFlatMorphismDMStacks p.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks p.left n)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (hC₁ : IsSeparatedDMFiniteType (D₁.zero.toStackOver D₁.total))
    (k : ℤ) (x : rationalChowGroup Z.X k) :
    ∃ (m : StackOver.Hom D₁.total D.total)
      (c : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total))
      (_hpar : m.left.vcomp D.parameter = D₁.parameter)
      (_hmsq : IsTwoCartesian m.left D₁.projection.left D.projection.left p.left)
      (_hm : IsFlatMorphismDMStacks m.left)
      (_hmn : IsPureRelativeDimensionDMStacks m.left n)
      (_hc : IsTwoCartesian c.left (D₁.zero.inclusionOver D₁.total).left
        (D.zero.inclusionOver D.total).left m.left)
      (hcflat : IsFlatMorphismDMStacks c.left)
      (hcn : IsPureRelativeDimensionDMStacks c.left n),
      rationalChowFlatPullback hC₁ hC c hcflat n hcn k
          (stackDeformationSpecialization D hZ hD ht hop hopdim k x) =
        stackDeformationSpecialization D₁ hZ₁ hD₁ ht₁ hop₁ hopdim₁ (k + (n : ℤ))
          (rationalChowFlatPullback hZ₁ hZ p hp n hn k x) := by
  obtain ⟨m, hmpar, hmsq, hm, hmn⟩ :=
    exists_deformation_baseChange_flat p q sq D D₁ hZ hZ₁ hD hD₁ hp hn
  obtain ⟨c, hc⟩ := exists_zero_fibre_map D D₁ m hmpar
  obtain ⟨hcflat, hcn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc) hm hmn
  exact ⟨m, c, hmpar, hmsq, hm, hmn, hc, hcflat, hcn,
    stackDeformationSpecialization_flatPullback_of_isTwoCartesian p D D₁ hZ hZ₁ hD hD₁
      ht ht₁ hop hopdim hop₁ hopdim₁ hp n hn hC hC₁ m hmpar hmsq hm hmn c hc hcflat hcn k x⟩

end HodgeAtoms.Stack
