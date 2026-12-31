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
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction_site
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.iso_sheafify_inv_cast_hom_heq
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction_scalar_invhom_y_cast

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- The inverse sheafification unit at the slice-composite chart object applied to
the composite chart comparison of the sheafification unit at the restricted identity
chart equals the same inverse unit applied to the sheafification unit at the direct
restricted chart object transported along their equality. -/
private theorem etaleChartIdentityScalar_invHomY_part0
    (hRY : Presheaf.IsSheaf (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1}))
    {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (W : T.Opensᵒᵖ) (a : T.ringCatSheaf.obj.obj W) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let GT : T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
    let H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      GT ⋙ sliceChartFunctor hY Z ⋙ Over.forget Z
    let Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor := GT.obj W.unop
    let V := H.obj W.unop
    let ρ := (structureSheafComparison (schemeStack T)).inv.hom.app (op (GT.obj W.unop))
    let σ := ((sheafCompose (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (normalChartSliceStructureIso hY Z).inv).hom.app (op Q)
    let τ := (structureSheafComparison Y).hom.hom.app (op V)
    let D := (zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx).obj W.unop
    let hobj : V = D :=
      congrArg (fun F : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor => F.obj W.unop)
        (etaleChartIdentitySite hY x hx)
    (isoSheafify (etaleTopology Y.toSchPseudofunctor) hRY).inv.app (op V)
        (τ (σ (ρ ((toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
            (structurePresheaf (schemeStack T).toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op Q)
          ((representedGlobalSectionsEvaluation
              ((T.restrictFunctor ⋙ Over.forget T).obj W.unop)).symm
            ((T.restrictFunctorΓ.inv.app W).hom a)))))) =
      (isoSheafify (etaleTopology Y.toSchPseudofunctor) hRY).inv.app (op V)
        (cast (congrArg (fun Z => ((sheafify (etaleTopology Y.toSchPseudofunctor)
            (structurePresheaf Y.toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj Z : Type (u + 1)))
          (congrArg Opposite.op hobj).symm)
          ((isoSheafify (etaleTopology Y.toSchPseudofunctor) hRY).hom.app (op D)
            ((representedGlobalSectionsEvaluation
                ((T.restrictFunctor ⋙ Over.forget T).obj W.unop)).symm
              ((T.restrictFunctorΓ.inv.app W).hom a)))) := by
  intro chart Z GT H Q V ρ σ τ D hobj
  have hT := schemeStack_isDeligneMumford T
  have hRT := structurePresheaf_isSheaf (schemeStack T)
  have hCT : Presheaf.IsSheaf (etaleTopology (schemeStack T).toSchPseudofunctor)
      (structurePresheaf (schemeStack T).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat) hRT
  have hCY : Presheaf.IsSheaf (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat) hRY
  have key_cast : ∀ {A B : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (h : A = B)
      (t : (((structurePresheaf Y.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj (op B)) : Type (u + 1))),
      t ≍ cast (congrArg (fun Z => (((structurePresheaf Y.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj Z) : Type (u + 1)))
        (congrArg Opposite.op h).symm) t := by
    intro A B h t
    cases h
    exact HEq.refl _
  refine Eq.trans (b := ((representedGlobalSectionsEvaluation
      ((T.restrictFunctor ⋙ Over.forget T).obj W.unop)).symm
    ((T.restrictFunctorΓ.inv.app W).hom a))) ?_ ?_
  · erw [structureSheafComparison_hom_inv_app_apply hY hRY hCY V,
      normalChartSliceStructureIso_inv_inv_app_apply hY Z hCY hCT Q,
      structureSheafComparison_inv_inv_app_apply hT hRT hCT Q,
      ← isoSheafify_hom _ hRT, CategoryTheory.Iso.hom_inv_id_app_apply]
  · rw [isoSheafify_hom _ hRY,
      etaleChartIdentityScalar_invHomY_cast hY x hx W a,
      ← isoSheafify_hom _ hRY, CategoryTheory.Iso.hom_inv_id_app_apply]
    exact eq_of_heq (key_cast hobj _)

/-- Final stage of `etaleChartIdentityScalar`: after rewriting both chart ring
homomorphisms by their sheafification units, the composite comparison applied to the
common section equals the direct unit applied to it. -/
@[blueprint "stack_projective_bundle_etale_chart_pullback_identity_restriction_scalar_final"]
theorem etaleChartIdentityScalar_final {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (W : T.Opensᵒᵖ) (a : T.ringCatSheaf.obj.obj W) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let GT : T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
    let H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      GT ⋙ sliceChartFunctor hY Z ⋙ Over.forget Z
    let Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor := GT.obj W.unop
    let V := H.obj W.unop
    let ρ := (structureSheafComparison (schemeStack T)).inv.hom.app (op (GT.obj W.unop))
    let σ := ((sheafCompose (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (normalChartSliceStructureIso hY Z).inv).hom.app (op Q)
    let τ := (structureSheafComparison Y).hom.hom.app (op V)
    τ (σ (ρ ((toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
        (structurePresheaf (schemeStack T).toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op Q)
      ((representedGlobalSectionsEvaluation
          ((T.restrictFunctor ⋙ Over.forget T).obj W.unop)).symm
        ((T.restrictFunctorΓ.inv.app W).hom a))))) ≍
    (toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app
      (op ((zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx).obj W.unop))
      ((representedGlobalSectionsEvaluation
          ((T.restrictFunctor ⋙ Over.forget T).obj W.unop)).symm
        ((T.restrictFunctorΓ.inv.app W).hom a)) := by
  intro chart Z GT H Q V ρ σ τ
  have hRY := structurePresheaf_isSheaf Y
  apply heq_of_eq
  let e := (isoSheafify _ hRY).app (op V)
  have hLeft : Function.LeftInverse e.hom.hom e.inv.hom :=
    fun s => congrFun (congrArg (fun f => f.hom) e.inv_hom_id) s
  apply hLeft.injective
  change (isoSheafify _ hRY).inv.app (op V) _ = (isoSheafify _ hRY).inv.app (op V) _
  rw [← isoSheafify_hom _ hRY, etaleChartIdentityScalar_invHomY_part0 hY hRY x hx W a]
  apply eq_of_heq
  congr 1

end HodgeAtoms.Stack
