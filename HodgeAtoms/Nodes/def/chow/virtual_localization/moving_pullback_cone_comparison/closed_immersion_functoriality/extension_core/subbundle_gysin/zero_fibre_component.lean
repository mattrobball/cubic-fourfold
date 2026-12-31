module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FiniteTypeTwiceDimension
import StacksFrontier.AlgebraicGeometry.Groupoids.More.Properties.GenericOrbitInvariantAffine
import StacksFrontier.AlgebraicGeometry.Intersection.MovingLemma.StalkDimensions
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.generic_components
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.zero_fibre_atlas
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_coefficient
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_dim
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_dim_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The dimension of a point of a scheme over a field. -/
local notation "dimAt[" p "]" =>
  Stacks.Chow.relativeDimension
    (Stacks.Chow.ChowSituation.dimensionFunction (Stacks.Chow.fieldChowSituation _)) p

/-- Let `C` be the zero fibre of a map from `D` to the affine line and `L` an integral closed substack of
`D` of dimension `n + 1`, not contained in `C`. If `L` meets `C`, then `L ∩ C` contains an integral
closed substack of dimension `n`. -/
theorem exists_integralClosedSubstack_zeroFibre {K : Type u} [Field K]
    {D : StackOver (Spec (CommRingCat.of K))} (hD : IsSeparatedDMFiniteType D) (C : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K))))
    (z : StackInGroupoids.Hom C.toStack (schemeStack (Spec (CommRingCat.of K))))
    (hz : IsTwoCartesian z (C.inclusionOver D).left (HodgeAtoms.schemeStackMap
      (AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of K))) fun _ => 0)) t)
    (L : IntegralClosedSubstack D) (n : ℕ) (hL : L.dimension = ((n + 1 : ℕ) : WithBot ℕ∞))
    (hLC : ¬ L.W ≤ C)
    (hmeet : (Set.range (ClosedSubstack.pointsMap L.W) ∩
      Set.range (ClosedSubstack.pointsMap C)).Nonempty) :
    ∃ R : IntegralClosedSubstack (C.toStackOver D),
      R.W ≤ L.W.inverseImage (C.inclusionOver D).left ∧ R.dimension = (n : WithBot ℕ∞) := by
  obtain ⟨A, p, pA, hpA, hpE, hpS⟩ :=
    ClosedSubstack.exists_etaleAtlas_locallyOfFiniteType D hD L.W
  have hA : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian pA
  have hred : AlgebraicGeometry.IsReduced A := L.etaleAtlases_reduced A p hpE hpS
  have hpure := IntegralSubstack.atlas_isPureDimensional K D L (n + 1) hL A p hpE hpS
  obtain ⟨τ, hτ₀, -⟩ := schemeStackHom_representation (p.vcomp ((L.W.inclusionOver D).left.vcomp t))
  have hτ : (p.vcomp (L.W.inclusionOver D).left).vcomp t = HodgeAtoms.schemeStackMap τ :=
    Eq.trans (strongTrans_eq_of_pt fun T x => rfl) hτ₀
  let g := τ.appTop (AffineSpace.coord (Spec (CommRingCat.of K)) PUnit.unit)
  let I := Stacks.Divisors.zeroScheme A (Stacks.AlgebraicGeometry.Scheme.unitModule A) g
  have hpb := cartier_coordinate_pullback τ
  obtain ⟨q, hqE, hqS, hq, hmem⟩ :=
    exists_zeroFibre_atlas D C L.W t z hz p hpE hpS τ hτ I.subschemeι _ hpb
  let F : ClosedSubstack (C.toStackOver D).X := L.W.inverseImage (C.inclusionOver D).left
  -- points of the zero scheme lie over points of `C`
  have hpt : ∀ x : I.subscheme, StackPoints.ofScheme (p.vcomp (L.W.inclusionOver D).left)
      (I.subschemeι.base x) ∈ Set.range (ClosedSubstack.pointsMap C) := fun x =>
    ⟨_, (ClosedSubstack.pointsMap_ofScheme D C I.subscheme
      (q.vcomp (F.inclusionOver (C.toStackOver D)).left) x).trans
      ((congrArg (fun G : StackInGroupoids.Hom (schemeStack I.subscheme) D.X =>
        StackPoints.ofScheme G x) hq).trans (StackPoints.ofScheme_precomp _ I.subschemeι x))⟩
  -- the function is regular, since no component of the atlas lies in the zero fibre
  have hnot : ∀ η : A, η ∈ genericPoints A → η ∉ Set.range I.subschemeι.base := by
    rintro _ hη ⟨x, rfl⟩
    refine hLC (integralClosedSubstack_le_of_range_points_subset L C ?_)
    rw [← closure_ofScheme_eq_range_of_genericPoint L p hpE hpS _ hη]
    exact closure_minimal (Set.singleton_subset_iff.mpr (hpt x))
      (ClosedSubstack.pointsMap_isClosed_range C)
  have hreg := cartier_isRegularSection_of_notMem_zeroScheme g hnot
  -- the zero scheme is nonempty, so it has a generic point
  obtain ⟨y, ⟨l, hl⟩, hy⟩ := hmeet
  obtain ⟨a, ha⟩ : ∃ a : A, StackPoints.ofScheme (p.vcomp (L.W.inclusionOver D).left) a = y := by
    have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
      refine ⟨hpE.1, hpE.2.1, fun T s => ?_⟩
      obtain ⟨R', π, hπ⟩ := hpE.2.2 T s
      have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
      exact ⟨R', π, inferInstance⟩
    obtain ⟨a, ha⟩ := smoothAtlas_pointOfScheme_surjective L.W.toStack ⟨A, p, hsm, hpS⟩ l
    exact ⟨a, (ClosedSubstack.pointsMap_ofScheme D L.W A p a).symm.trans
      ((congrArg (ClosedSubstack.pointsMap L.W) ha).trans hl)⟩
  obtain ⟨x, -⟩ := hmem a (ha ▸ hy)
  obtain ⟨ζ, hζ, -⟩ := Stacks.AlgebraicGeometry.exists_mem_genericPoints_mem_closure x
  have hdim := cartier_relativeDimension_zeroScheme_generic pA n hpure g hreg ζ hζ
  obtain ⟨R, hRF, -, hRcl⟩ :=
    exists_component_of_genericPoint hC F q (I.subschemeι ≫ pA) hqE hqS ζ hζ
  obtain ⟨d, hd⟩ := integralClosedSubstack_dimension_eq_natCast R
  refine ⟨R, hRF, ?_⟩
  have h1 := relativeDimension_eq_dimension_of_genericPoint hC F q (I.subschemeι ≫ pA) hqE hqS ζ hζ R
    hRF d hd (hRcl ▸ subset_closure rfl)
  rw [Stacks.Chow.relativeDimension_comp_closedImmersion _ I.subschemeι pA ζ, hdim] at h1
  rw [hd, Int.ofNat_inj.mp h1]

end HodgeAtoms.Stack
