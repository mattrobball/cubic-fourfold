module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.specialization_base_change
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compatible flat base change of the deformation, zero-fibre, and open-complement data of two
refined Gysin diagrams over a flat map `p`, together with the resulting base-change identity for
deformation specialization. -/
theorem exists_refinedGysin_deformation_baseChange {K : Type u} [Field K]
    {Y' Y Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (p : StackOver.Hom Z₁ Z) (hp : IsFlatMorphismDMStacks p.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (F : RefinedGysinGeometry i g d (twoFibreProduct_dmFiniteType hY' hY hZ i g))
    (g₁ : StackOver.Hom Z₁ Y)
    (hg₁ : g₁ = (show Z₁.toOver ⟶ Y.toOver from p ≫ g))
    (F₁ : RefinedGysinGeometry i g₁ d (twoFibreProduct_dmFiniteType hY' hY hZ₁ i g₁))
    (q : StackOver.Hom (StackOver.twoFibreProduct g₁ i) (StackOver.twoFibreProduct g i))
    (hq : IsFlatMorphismDMStacks q.left)
    (hqn : IsPureRelativeDimensionDMStacks q.left n)
    (hsq : IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i).left
      (StackOver.twoFibreProductFst g i).left p.left) :
    ∃ (m : StackOver.Hom F₁.deformation.total F.deformation.total)
      (c : StackOver.Hom (F₁.deformation.zero.toStackOver F₁.deformation.total)
          (F.deformation.zero.toStackOver F.deformation.total))
      (v : StackOver.Hom (F₁.deformation.zero.openComplement F₁.deformation.total).1
          (F.deformation.zero.openComplement F.deformation.total).1)
      (hcflat : IsFlatMorphismDMStacks c.left)
      (hcn : IsPureRelativeDimensionDMStacks c.left n),
      m.left.vcomp F.deformation.parameter = F₁.deformation.parameter ∧
      IsTwoCartesian m.left F₁.deformation.projection.left F.deformation.projection.left p.left ∧
      IsFlatMorphismDMStacks m.left ∧ IsPureRelativeDimensionDMStacks m.left n ∧
      IsTwoCartesian c.left (F₁.deformation.zero.inclusionOver F₁.deformation.total).left
        (F.deformation.zero.inclusionOver F.deformation.total).left m.left ∧
      IsTwoCartesian v.left (F₁.deformation.zero.openComplement F₁.deformation.total).2.left
        (F.deformation.zero.openComplement F.deformation.total).2.left m.left ∧
      IsTwoCartesian v.left F₁.deformation.openProjection.left
        F.deformation.openProjection.left p.left ∧
      IsFlatMorphismDMStacks v.left ∧ IsPureRelativeDimensionDMStacks v.left n ∧
      ∀ (k : ℤ) (x : rationalChowGroup Z.X k),
        rationalChowFlatPullback F₁.coneFinite F.coneFinite c hcflat n hcn k
            (stackDeformationSpecialization F.deformation hZ F.deformationFinite
              F.parameterFlat F.openFlat F.openDim k x) =
          stackDeformationSpecialization F₁.deformation hZ₁ F₁.deformationFinite
            F₁.parameterFlat F₁.openFlat F₁.openDim (k + (n : ℤ))
            (rationalChowFlatPullback hZ₁ hZ p hp n hn k x) := by
  subst hg₁
  obtain ⟨m, hmpar, hmsq, hm, hmn⟩ :=
    exists_deformation_baseChange_flat p q hsq F.deformation F₁.deformation hZ hZ₁
      F.deformationFinite F₁.deformationFinite hp hn
  obtain ⟨c, hc⟩ := exists_zero_fibre_map F.deformation F₁.deformation m hmpar
  obtain ⟨hcflat, hcn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc) hm hmn
  obtain ⟨v, hv⟩ := exists_openComplement_map_deformation F.deformation F₁.deformation m hmpar
  obtain ⟨hvflat, hvn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hv) hm hmn
  have hcart' : IsTwoCartesian F₁.deformation.projection.left m.left p.left
      F.deformation.projection.left := isTwoCartesian_swap hmsq
  have hapex : IsTwoCartesian (F₁.deformation.zero.openComplement F₁.deformation.total).2.left
      v.left m.left (F.deformation.zero.openComplement F.deformation.total).2.left :=
    isTwoCartesian_swap hv
  have hpaste : IsTwoCartesian F₁.deformation.openProjection.left v.left p.left
      F.deformation.openProjection.left := by
    refine isTwoCartesian_paste_left hcart' hapex ?_ ?_
    · exact StackDeformationSpace.openProjection_left F₁.deformation
    · exact StackDeformationSpace.openProjection_left F.deformation
  have hvP : IsTwoCartesian v.left F₁.deformation.openProjection.left
      F.deformation.openProjection.left p.left := isTwoCartesian_swap hpaste
  refine ⟨m, c, v, hcflat, hcn, hmpar, hmsq, hm, hmn, hc, hv, hvP, hvflat, hvn, ?_⟩
  intro k x
  exact stackDeformationSpecialization_flatPullback_of_isTwoCartesian p F.deformation
    F₁.deformation hZ hZ₁ F.deformationFinite F₁.deformationFinite F.parameterFlat
    F₁.parameterFlat F.openFlat F.openDim F₁.openFlat F₁.openDim hp n hn F.coneFinite
    F₁.coneFinite m hmpar hmsq hm hmn c hc hcflat hcn k x

end HodgeAtoms.Stack
