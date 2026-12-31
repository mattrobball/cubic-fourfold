module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_cone_specialization_gysin.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_cone_specialization_gysin
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.total_finite
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_flat_dim
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ}
  {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}

/-- The base geometric witness data for the mixed cone comparison: the closed immersion of `F`
into the total space of the obstruction bundle given by the zero section over `w`, the inverse
image of the marked cone, an arbitrary deformation to the normal cone of the inverse-image
inclusion with all its geometric finiteness and flatness properties, and the 2-Cartesian square
expressing it as the pullback of the marked cone inclusion. -/
theorem mixedConeSpecializationGysin_baseWitness
    (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (G : NormalConeEmbeddingInBundle w hF s N) :
    let V := bundleTotalSpace hM.1 H.V₁
    let cone : ClosedSubstack V.X := cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y))
      H.bundleEq) (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left)
    let C := cone.toStackOver V
    let j := cone.inclusionOver V
    ∃ (z : StackOver.Hom F V) (hV : IsSeparatedDMFiniteType V)
      (hC : IsSeparatedDMFiniteType C) (pj : IsProperMorphismDMStacks hC hV j),
      z.left = w.left.vcomp H.V₁.zero ∧
      let Z := cone.inverseImage z.left
      ∃ (u : StackOver.Hom (Z.toStackOver F) C) (D : StackDeformationSpace u)
        (hD : IsSeparatedDMFiniteType D.total) (ht : IsFlatMorphismDMStacks D.parameter)
        (ho : IsFlatMorphismDMStacks D.openProjection.left)
        (hd : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
        (h₀ : IsSeparatedDMFiniteType (D.zero.toStackOver D.total)),
        IsTwoCartesian (Z.inclusionOver F).left u.left z.left j.left := by
  classical
  let V := bundleTotalSpace hM.1 H.V₁
  let cone : ClosedSubstack V.X := cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y))
    H.bundleEq) (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left)
  let C := cone.toStackOver V
  let j := cone.inclusionOver V
  have hV : IsSeparatedDMFiniteType V :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase M hM r₁ H.M₁ H.V₁
  have hC : IsSeparatedDMFiniteType C :=
    isSeparatedDMFiniteType_closedSubstack V hV cone
  have pj : IsProperMorphismDMStacks hC hV j :=
    closedSubstack_inclusionOver_isProper hV cone hC
  let zeroOver : StackOver.Hom M V :=
    vectorBundleZeroSectionOver M hM.1 H.M₁ H.V₁
  let z : StackOver.Hom F V :=
    CategoryTheory.Over.homMk (w.left.vcomp zeroOver.left) (by
      change (w.left.vcomp zeroOver.left).vcomp V.toBase = F.toBase
      rw [← vcomp_assoc_schemeStack w.left zeroOver.left V.toBase]
      have h0 : zeroOver.left.vcomp V.toBase = M.toBase := CategoryTheory.Over.w zeroOver
      rw [h0]
      exact CategoryTheory.Over.w w)
  have hz : (show StackOver.Hom F V from z).left = w.left.vcomp H.V₁.zero := by
    change w.left.vcomp zeroOver.left = w.left.vcomp H.V₁.zero
    rw [vectorBundleZeroSectionOver_left]
  let Z := cone.inverseImage z.left
  obtain ⟨u, ⟨sqAt⟩⟩ := cartier_inverseImage_isTwoCartesian z cone
  have h0 : IsTwoCartesian u.left (Z.inclusionOver F).left j.left z.left :=
    ⟨sqAt.square, sqAt.apex_eq, sqAt.fst_heq, sqAt.snd_heq⟩
  have hcart1 : IsTwoCartesian (Z.inclusionOver F).left u.left z.left j.left :=
    isTwoCartesian_swap h0
  have hzeroClosed : IsClosedImmersion H.V₁.zero := by
    refine ⟨M.X.isGroupoid, H.V₁.total.isGroupoid, fun T t => ?_⟩
    obtain ⟨Z0, j0, hjCI, R0, hSpace0, hBase0⟩ :=
      bundle_zero_spaceRep H.V₁.toBundleTotalGeography T t
    refine ⟨R0, ?_⟩
    have hYon : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map j0) :=
      MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hjCI
    have hBase' : R0.toBase = eqToHom hSpace0 ≫ yoneda.map j0 := by
      erw [← hBase0, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    have hTransport : ∀ {F' G' : Schemeᵒᵖ ⥤ Type _} (h : F' = G') (f : G' ⟶ yoneda.obj T),
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f →
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (eqToHom h ≫ f) := by
      rintro F' _ rfl f hf
      simpa using hf
    rw [hBase']
    exact hTransport hSpace0 (yoneda.map j0) hYon
  have hzClosed : IsClosedImmersion z.left := by
    rw [hz]
    exact closedImmersionCompositionOnStacks w.left H.V₁.zero G.deformation.centreClosed
      hzeroClosed
  have huClosed : IsClosedImmersion u.left :=
    isRepresentableWith_fst_of_isTwoCartesian
      (P := fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
      h0 hzClosed
  obtain ⟨D⟩ := stackDeformationSpace_nonempty u huClosed hC.1
  have hD : IsSeparatedDMFiniteType D.total :=
    isSeparatedDMFiniteType_deformationTotal u hC D
  have ht : IsFlatMorphismDMStacks D.parameter :=
    isFlatMorphismDMStacks_deformationParameter u hC D
  have h₀ : IsSeparatedDMFiniteType (D.zero.toStackOver D.total) :=
    isSeparatedDMFiniteType_closedSubstack D.total hD D.zero
  obtain ⟨b0, -, hcartOpen⟩ := exists_isTwoCartesian_openPart u hC D
  have hflatdim := openProjection_flat_pureRelativeDimension D b0 hcartOpen
  exact ⟨z, hV, hC, pj, hz, u, D, hD, ht, hflatdim.1, hflatdim.2, h₀, hcart1⟩

end HodgeAtoms
