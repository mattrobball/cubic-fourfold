module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.AlgebraicGeometry.Modules.Presheaf

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction_scalar_final

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- The composite ring homomorphism from functions on an open of T to the structure sheaf of
Y at the composite chart object, obtained from the identity-chart ring homomorphism by the
inverse comparison of T, the inverse slice structure isomorphism, and the comparison of Y,
equals the direct-chart ring homomorphism of Y along x: precisely, any compatible family
φ3 which agrees with that composite on sections equals the direct-chart ring homomorphism. -/
@[blueprint "stack_projective_bundle_etale_chart_pullback_identity_restriction_scalar"]
theorem etaleChartIdentityScalar {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let GT : T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
    let C := sliceChartFunctor hY Z
    let H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      GT ⋙ C ⋙ Over.forget Z
    ∀ (φ3 : ∀ W : T.Opensᵒᵖ, T.ringCatSheaf.obj.obj W →+*
        ((H.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj).obj W)),
      (∀ (W : T.Opensᵒᵖ) (a : T.ringCatSheaf.obj.obj W),
        φ3 W a =
          (((structureSheafComparison Y).hom.hom.app (op (H.obj W.unop))).hom.comp
            ((((sheafCompose (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
                (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
              (normalChartSliceStructureIso hY Z).inv).hom.app (op (GT.obj W.unop))).hom.comp
            (((structureSheafComparison (schemeStack T)).inv.hom.app
                (op (GT.obj W.unop))).hom.comp (zariskiRestrictionRingHom (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale W)))) a) →
      ∀ (W : T.Opensᵒᵖ) (a : T.ringCatSheaf.obj.obj W),
        HEq (φ3 W a) ((zariskiRestrictionRingHom Y.toSchPseudofunctor T x hx) W a) := by
  intro chart Z GT C H φ3 hφ3 W a
  rw [hφ3]
  let Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor := GT.obj W.unop
  let V := H.obj W.unop
  let ρ := (structureSheafComparison (schemeStack T)).inv.hom.app
    (op (GT.obj W.unop))
  let σ := ((sheafCompose (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
    (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      (normalChartSliceStructureIso hY Z).inv).hom.app (op Q)
  let τ := (structureSheafComparison Y).hom.hom.app (op V)
  change HEq (τ (σ (ρ (zariskiRestrictionRingHom (schemeStack T).toSchPseudofunctor
      T chart.v chart.isEtale W a)))) (zariskiRestrictionRingHom Y.toSchPseudofunctor T x hx W a)
  have hSource := zariskiRestrictionRingHom_apply
    (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale W a
  have hTarget := zariskiRestrictionRingHom_apply Y.toSchPseudofunctor T x hx W a
  refine (heq_of_eq (congrArg (fun r => τ (σ (ρ r))) hSource)).trans ?_
  refine HEq.trans ?_ (heq_of_eq hTarget.symm)
  exact etaleChartIdentityScalar_final hY x hx W a

end HodgeAtoms.Stack
