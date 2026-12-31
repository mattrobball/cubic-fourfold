module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.lift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import Mathlib.CategoryTheory.Comma.Arrow
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_direct_arrow
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_natural_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

/-- A comparison on all opens of a chart that intertwines the two arrows
identifies the lifted arrow with the direct image of the chart pullback. -/
theorem nativeLift_arrow_iso_chart {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {W : Scheme.{0}} (u : StackInGroupoids.Hom (schemeStack W) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    {A B : W.Modules} (f : A ⟶ B)
    {C D : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (g : C ⟶ D)
    (a : ∀ U : W.Opens, Γ(A, U) ≃+ C.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu).obj U)))
    (b : ∀ U : W.Opens, Γ(B, U) ≃+ D.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu).obj U)))
    (h : ∀ (U : W.Opens) (s : Γ(A, U)),
      g.val.app (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu).obj U)) (a U s) = b U (f.app U s))
    (ha : ∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(A, V)),
      C.val.map ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu).map i).op (a V s) = a U (A.presheaf.map i.op s))
    (hb : ∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(B, V)),
      D.val.map ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu).map i).op (b V s) = b U (B.presheaf.map i.op s))
    (sa : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(A, U)),
      a U (r • s) = chartRingSection X ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu).obj U)
        ((representedGlobalSectionsEvaluation U.toScheme).symm
          (W.restrictFunctorΓ.inv.app (op U) r)) • a U s)
    (sb : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(B, U)),
      b U (r • s) = chartRingSection X ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu).obj U)
        ((representedGlobalSectionsEvaluation U.toScheme).symm
          (W.restrictFunctorΓ.inv.app (op U) r)) • b U s) :
    let P := Sheaf.modulePullback.{1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford W))
    Nonempty (Arrow.mk ((nativeZariskiModuleLift W).map f) ≅
      Arrow.mk ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)).map (P.map g))) := by
  intro P
  let chart := ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object
  obtain ⟨β, hs, hr, hn⟩ := exists_natural_chartPullbackEquiv hX (schemeStack_isDeligneMumford W)
    u hu chart.v chart.isEtale (schemeEtaleComparisonFunctor_id_obj_v W)
  refine nativeLift_arrow_iso_directImage f (P.map g)
    (fun U => (a U).trans (β C U)) (fun U => (b U).trans (β D U)) ?_ ?_ ?_ ?_ ?_
  · intro U s
    exact (hn g U (a U s)).symm.trans (congrArg (β D U) (h U s))
  · intro U V i s
    exact (hr C i (a V s)).symm.trans (congrArg (β C U) (ha i s))
  · intro U V i s
    exact (hr D i (b V s)).symm.trans (congrArg (β D U) (hb i s))
  · intro U r s
    exact (congrArg (β C U) (sa U r s)).trans (hs C U _ (a U s))
  · intro U r s
    exact (congrArg (β D U) (sb U r s)).trans (hs D U _ (b U s))

end HodgeAtoms.Stack
