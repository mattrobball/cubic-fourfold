module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api.stable_map_universal_square_comparison_to_extra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.universal_square_base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.curve
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_scheme_atlas

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- On a universal curve represented by schemes over scheme tests, the
geometric fibre condition gives the nodal atlas for base change. -/
theorem qrrFlowGRRChartOfSchemeModels {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (models : ∀ T : Scheme.{0}, ∀ t : StackInGroupoids.Hom (schemeStack T)
      (stableMapDMRealization Y n β).X, ∃ (R : SpaceRep U.proj t) (D : Scheme.{0}),
        Nonempty (R.space ≅ yoneda.obj D)) :
    ∃ A : NodalSchemeChart U.proj, IsRepresentableWith (HoldsViaSome @Etale) A.toBase ∧
      IsRepresentableWith (HoldsViaSome @Surjective) A.toBase := by
  have fib : HasPrestableGeometricFibres U.proj := by
    apply hasPrestableGeometricFibres_of_forall
    intro K _ _ t
    obtain ⟨R,D,f,e,he,hPre,_⟩ := U.geometricFibre K t
    have hc := spaceRep_isTwoCartesian U.proj t R e.symm
    have eq : yoneda.preimage (e.symm.hom ≫ R.toBase) = f := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, ← he, Iso.symm_hom, e.inv_hom_id_assoc]
    obtain ⟨Q,h₁,h₂,h₃⟩ := hc
    rw [eq] at h₃
    exact ⟨D,_,f,TwoCartesianSquareAt.mk Q h₁ h₂ h₃,hPre⟩
  obtain ⟨u,v,flat⟩ := (isRepresentableWith_iff U.proj).mp U.isFlat
  have both (P : MorphismProperty Scheme.{0})
      (le : ∀ {X Z : Scheme.{0}} (f : X ⟶ Z),
        AlgebraicGeometry.Flat f ∧ LocallyOfFinitePresentation f → P f) :
      IsRepresentableWith (HoldsViaSome P) U.proj := by
    refine (isRepresentableWith_iff U.proj).mpr ⟨u,v,?_⟩
    intro T t
    obtain ⟨R,hR⟩ := flat T t
    obtain ⟨p,hp⟩ := (holdsViaSome_iff_exists _).mp hR
    exact ⟨R,(holdsViaSome_iff_exists _).mpr ⟨p,le _ hp⟩⟩
  refine stableMapUniversalSquareWith_extra_elim _ (stableMapProjectionNodalInputs Y n β) ?_
  intro B C p q H
  obtain ⟨_,_,hM,_,hc,_,hd,_⟩ := H
  exact existsNodalDualityAtlas U.proj hM hc hd U.isProper
    (both _ fun _ h => h.1) (both _ fun _ h => h.2) models fib

/-- Choose the universal map and a single surjective etale nodal chart
of its projection on the same comparison square. -/
theorem qrrFlowGRRUniversalAtlas (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    ∃ (U : StableMapUniversalCurve Y n β) (A : NodalSchemeChart U.proj),
      IsRepresentableWith (HoldsViaSome @Etale) A.toBase ∧
      IsRepresentableWith (HoldsViaSome @Surjective) A.toBase := by
  let goal := ∃ (U : StableMapUniversalCurve Y n β) (A : NodalSchemeChart U.proj),
    IsRepresentableWith (HoldsViaSome @Etale) A.toBase ∧
    IsRepresentableWith (HoldsViaSome @Surjective) A.toBase
  have geo := stableMapUniversalSquareWith_geometry_of_pred
    (cotangentObstructionComparisonUniversalSquareBaseData Y n β)
  have h := stableMapUniversalSquareComparisonToExtra (Q := fun {_ _} _ _ => goal)
    (by
      intro B C p q h iU eAbs hAll
      obtain ⟨hP,_,_,models⟩ := hAll
      rw [cotangentObstructionComparisonBaseDataOnSquare_iff] at hP
      rcases hP with ⟨hM, hU, _, _, _, F, _, _, _, _, _, hc, _, hLift, _⟩
      obtain ⟨hp, hflat⟩ :=
        nodalSchemeCharts_proper_flat_fp (TauCeti.Stack.twoFiberProduct.fst p q) hU hM hc
      have hf := universalStableMapLift_genusZeroFibres Y n β p q hM hU h F hLift hc
      let U : StableMapUniversalCurve Y n β := ⟨_,_,p,q,h,F,hLift,hU,hp,hflat,hf⟩
      exact ⟨U,qrrFlowGRRChartOfSchemeModels U models⟩) geo
  exact stableMapUniversalSquareWith_extra_elim _ h fun _ _ hQ => hQ

end HodgeAtoms.Stack
