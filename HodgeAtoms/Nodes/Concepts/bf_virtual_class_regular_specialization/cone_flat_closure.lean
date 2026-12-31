module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_closure.strict_transform_open_eq
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_closure.strict_transform_meets_open
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_closure.pure_closed_substack_maximal_dim
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_closed_substack_flat_pullback_dimension
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_integral.open_closure_eq
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.chart_atlas
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_dense
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_flat_closed_substack
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure_open_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.Rigidity
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierIntegralComponents
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.SmoothIrreducibleStratification

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_flat_dimension

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

/-- Schematic closure of a pure closed substack over the punctured deformation. -/
theorem coneSpecialization_flatClosure {K : Type} [Field K]
    {W V : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W V}
    (D : StackDeformationSpace w) (hV : IsSeparatedDMFiniteType V)
    (hD : IsSeparatedDMFiniteType D.total) (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (CE : ClosedSubstack V.X) (d : ℤ) (hd : 0 ≤ d)
    (hpure : ∀ x : GeometricPoint (CE.toStackOver V).X, HasDimensionAt (CE.toStackOver V) x d) :
    ∃ L : ClosedSubstack D.total.X,
      L.inverseImage (D.zero.openComplement D.total).2.left =
        CE.inverseImage D.openProjection.left ∧
      (∀ A : IntegralClosedSubstack D.total, A.W ≤ L →
        (∀ B : IntegralClosedSubstack D.total, B.W ≤ L → A.W ≤ B.W → B.W ≤ A.W) →
        A.dimension = WithBot.some (Int.toNat (d + 1) : ℕ∞)) ∧
      IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter) := by
  classical
  -- Step 1: Étale atlas of `V`, closed charts of the centre and `CE`, and Rees chart atlas of `D`.
  obtain ⟨T₀, t₀, ht₀E, ht₀S⟩ := hV.1.exists_etale_atlas
  obtain ⟨fT, hfT, -⟩ := schemeStackHom_representation (t₀.vcomp V.toBase)
  let Tover : Over (Spec (CommRingCat.of K)) := Over.mk fT
  let t : StackOver.Hom (schemeOverStack Tover) V := Over.homMk t₀ hfT
  obtain ⟨U, iU, jU, hiU, hcartU⟩ :=
    exists_scheme_closed_chart w.left D.centreClosed t.left
  have : AlgebraicGeometry.IsClosedImmersion iU := hiU
  obtain ⟨a, haE, haS, hchart_a, hpar_a⟩ :=
    D.chart_atlas Tover t ht₀E ht₀S U iU jU hcartU
  obtain ⟨U_CE, i_CE, j_CE, hi_CE, hcart_CE⟩ :=
    exists_scheme_closed_chart (CE.inclusionOver V).left CE.isClosedImmersion t.left
  have : AlgebraicGeometry.IsClosedImmersion i_CE := hi_CE
  let q : Tover.left.IdealSheafData := i_CE.ker
  obtain ⟨eCE, heCE⟩ := Stacks.AlgebraicGeometry.exists_iso_subscheme_ker i_CE q rfl
  have hq : letI : CE.objects.IsClosedUnderMapObj := CE.isClosedUnderMapObj
      ∃ toD : StackInGroupoids.Hom (schemeStack q.subscheme) CE.toStack,
        IsTwoCartesian toD (schemeStackMap q.subschemeι) CE.objects.ι t.left := by
    let _ : CE.objects.IsClosedUnderMapObj := CE.isClosedUnderMapObj
    have hcomm : eCE.inv ≫ i_CE = q.subschemeι ≫ 𝟙 Tover.left := by
      rw [Category.comp_id, ← heCE, Iso.inv_hom_id_assoc]
    have hpb : CategoryTheory.IsPullback eCE.inv q.subschemeι i_CE (𝟙 Tover.left) :=
      CategoryTheory.IsPullback.of_horiz_isIso ⟨hcomm⟩
    have hsq : IsTwoCartesian (schemeStackMap eCE.inv) (schemeStackMap q.subschemeι)
        (schemeStackMap i_CE) (schemeStackMap (𝟙 Tover.left)) :=
      schemePullbackIsTwoCartesian hpb
    have hpaste := isTwoCartesian_paste_left hcart_CE hsq rfl rfl
    let _ : Category ((schemeStack Tover.left).toSchPseudofunctor ⟶ V.X.toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.homCategory
    let tL : StackInGroupoids.Hom (schemeStack Tover.left) V.X := t.left
    have eBot : (schemeStackMap (𝟙 Tover.left)).vcomp tL ≅ tL :=
      HodgeAtoms.Stack.strongTrans_iso_of_schemeStack_id _ _ (eqToIso (by
        change (tL.app ⟨op Tover.left⟩).toFunctor.obj
          (((schemeStackMap (𝟙 Tover.left)).app ⟨op Tover.left⟩).toFunctor.obj
            (show (schemeStack Tover.left).toSchPseudofunctor.obj ⟨op Tover.left⟩ from
              ⟨⟨𝟙 Tover.left⟩⟩)) = _
        have h1 : (show (schemeStack Tover.left).toSchPseudofunctor.obj ⟨op Tover.left⟩ from
            ⟨⟨𝟙 Tover.left⟩⟩) = schemePt (𝟙 Tover.left) := (schemePt_eq_mk (𝟙 Tover.left)).symm
        rw [h1, strictTransform_schemeStackMap_schemePt, Category.id_comp, schemePt_eq_mk]))
    exact ⟨(schemeStackMap eCE.inv).vcomp j_CE, isTwoCartesian_of_iso_bottom eBot hpaste⟩
  -- Step 2: Strict transform closed substack `L` and flatness over the parameter line.
  obtain ⟨L, hL⟩ := exists_closedSubstack_strictTransform_of_closedSubstack
    D Tover t ht₀E ht₀S U iU jU hcartU a haE haS hchart_a hpar_a CE q hq
  have hflat : IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter) :=
    flat_strictTransform_closedSubstack D Tover U iU a haE haS hpar_a q L hL
  -- Step 3: Equality on the open complement of `D.zero`.
  have hopen : L.inverseImage (D.zero.openComplement D.total).2.left =
      CE.inverseImage D.openProjection.left :=
    strictTransform_closedSubstack_openComplement_eq
      D Tover t U iU a haE haS hchart_a hpar_a CE q hq L hL
  -- Step 4: Every maximal integral closed substack of `L` has dimension `d + 1`.
  exact ⟨L, hopen, coneSpecialization_flatDimension D hV hD ht hp hpdim CE d hd hpure L hopen hflat, hflat⟩

end HodgeAtoms.Stack
