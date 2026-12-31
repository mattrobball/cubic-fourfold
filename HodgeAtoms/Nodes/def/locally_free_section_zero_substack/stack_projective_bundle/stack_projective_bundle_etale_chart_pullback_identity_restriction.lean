module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction_site
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction_scalar
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction_assembly

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- Transport along an equality of presheaves of modules is the identity on sections, up to
the equality of the section types. -/
private theorem identityRestrictionEqToIsoHEq {T : Scheme.{u}}
    {P Q : PresheafOfModules.{u + 1} T.ringCatSheaf.obj} (h : P = Q)
    (X : T.Opensᵒᵖ) (p : P.obj X) : HEq ((eqToIso h).hom.app X p) p := by
  cases h
  exact HEq.rfl

/-- An equality of presheaves of modules gives an isomorphism between them by transport, and
that isomorphism is the identity on sections up to heterogeneous equality. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction.0.HodgeAtoms.Stack.identityRestrictionExistsOfValEq"]
theorem identityRestrictionExistsOfValEq {T : Scheme.{u}}
    {P Q : PresheafOfModules.{u + 1} T.ringCatSheaf.obj} (hEq : P = Q) :
    ∃ φ : P ≅ Q, ∀ (O : T.Opens) (s : P.obj (op O)), HEq (φ.hom.app (op O) s) s := by
  refine ⟨eqToIso hEq, ?_⟩
  intro O s
  exact identityRestrictionEqToIsoHEq hEq (op O) s

/-- The underlying presheaf of modules of the identity-chart Zariski restriction of the
slice-transported module equals that of the direct Zariski restriction along the chart. -/
private theorem identityRestrictionValEq {T : Scheme.{u}}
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
    let _H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      GT ⋙ C ⋙ Over.forget Z
    let _GY : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx
    let G := (normalChartSliceModules hY Z).obj
      ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
          Z).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison Y).hom).obj F))
    ((zariskiRestriction (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack T)).inv).obj G)).val =
      ((zariskiRestriction Y.toSchPseudofunctor T x hx).obj F).val := by
  intro chart Z GT C H GY G
  let φY := zariskiRestrictionRingHom Y.toSchPseudofunctor T x hx
  have hRHSval := zariskiRestriction_obj_val Y.toSchPseudofunctor T x hx F
  have transportRestriction (K : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (ψ : ∀ W : T.Opensᵒᵖ, T.ringCatSheaf.obj.obj W →+*
        (K.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj).obj W)
      (hψ : ∀ {W V : T.Opensᵒᵖ} (i : W ⟶ V) (r : T.ringCatSheaf.obj.obj W),
        (K.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj).map i (ψ W r) =
          ψ V (T.ringCatSheaf.obj.map i r))
      (hK : K = GY) (hψY : ∀ W a, HEq (ψ W a) (φY W a)) :
      (zariskiPresheafModuleRestriction (K.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj)
          T.ringCatSheaf.obj ψ hψ).obj
        ((PresheafOfModules.pushforward₀ K (structureSheaf Y.toSchPseudofunctor).obj).obj F.val) =
        ((zariskiRestriction Y.toSchPseudofunctor T x hx).obj F).val := by
    subst K
    have hScalar : ψ = φY := by
      funext W
      exact RingHom.ext (fun a => eq_of_heq (hψY W a))
    subst ψ
    exact hRHSval.symm
  obtain ⟨φ3, hφ3, hModule, hFormula⟩ := etaleChartIdentityAssembly hY F x hx
  exact hModule.trans (transportRestriction H φ3 hφ3 (etaleChartIdentitySite hY x hx)
    (etaleChartIdentityScalar hY x hx φ3 hFormula))

/-- Restricting the slice-transported module to the identity chart gives the direct Zariski
restriction of the original module along the chart. -/
@[blueprint "stack_projective_bundle_etale_chart_pullback_identity_restriction"]
theorem projectiveBundleTestEtalePullback_identityRestriction {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let G := (normalChartSliceModules hY Z).obj
      ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
          Z).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison Y).hom).obj F))
    let hT := schemeStack_isDeligneMumford T
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    ∃ φ : (((zariskiRestriction (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars
            (structureSheafComparison (schemeStack T)).inv).obj G)).val ≅
        ((zariskiRestriction Y.toSchPseudofunctor T x hx).obj F).val),
      ∀ (O : T.Opens)
        (s : (((zariskiRestriction (schemeStack T).toSchPseudofunctor T chart.v
            chart.isEtale).obj
          ((SheafOfModules.restrictScalars
            (structureSheafComparison (schemeStack T)).inv).obj G)).val.obj (op O))),
        HEq (φ.hom.app (op O) s) s := by
  intro Z G _hT chart
  exact identityRestrictionExistsOfValEq (identityRestrictionValEq hY F x hx)

end HodgeAtoms.Stack
