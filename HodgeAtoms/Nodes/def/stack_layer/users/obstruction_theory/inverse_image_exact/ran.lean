module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category.api
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Logic.Small.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.chart_product.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_site_pullback_underlying_presheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false


/-- The scheme map between chart schemes induced by a morphism of algebraic spaces
between chart spaces: conjugate by the chart isomorphisms and take the preimage
under the algebraic-space-of-a-scheme functor. -/
private noncomputable def inverseImageRanSchemeMap {X Y : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData X} {B : SchemeChartEtaleObjectData Y}
    (ψ : A.object.V ⟶ B.object.V) : A.U ⟶ B.U :=
  AlgSpace.ofScheme.preimage (A.chart.inv ≫ ψ ≫ B.chart.hom)

/-- The algebraic-space map of a chart scheme map is the conjugate of the original
algebraic-space map by the chart isomorphisms. -/
private theorem inverseImageRanSchemeMap_map {X Y : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData X} {B : SchemeChartEtaleObjectData Y}
    (ψ : A.object.V ⟶ B.object.V) :
    AlgSpace.ofScheme.map (inverseImageRanSchemeMap ψ) =
      A.chart.inv ≫ ψ ≫ B.chart.hom :=
  AlgSpace.ofScheme.map_preimage _

/-- The presheaf map of a chart scheme map is the conjugate of the original presheaf
map by the chart isomorphisms. -/
private theorem inverseImageRanSchemeMap_hom {X Y : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData X} {B : SchemeChartEtaleObjectData Y}
    (ψ : A.object.V ⟶ B.object.V) :
    yoneda.map (inverseImageRanSchemeMap ψ) =
      A.chart.inv.hom ≫ ψ.hom ≫ B.chart.hom.hom := by
  rw [← AlgSpace.ofScheme_map_hom, inverseImageRanSchemeMap_map]
  rfl

/-- The structure presheaf map of an étale restriction: the underlying presheaf map
followed by the structure presheaf map of the original object. -/
private theorem inverseImageRanEtaleRestrict_homOfStrongTrans {X : AlgSpace.{u}}
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    {V : AlgSpace.{u}} (ψ : V ⟶ Q.V) (hψ : IsEtaleSpaceHom ψ) :
    homOfStrongTrans (etaleRestrict Q ψ hψ).v =
      ψ.hom ≫ homOfStrongTrans Q.v := by
  have h2 := homOfStrongTrans_functorial.2.1
    (Pseudofunctor.ofPresheafMap ψ.hom) Q.v
  have h3 : homOfStrongTrans (Pseudofunctor.ofPresheafMap ψ.hom) = ψ.hom := by
    ext s x
    rfl
  exact h2.trans (congrArg (· ≫ homOfStrongTrans Q.v) h3)

/-- The underlying presheaf map of a square, followed by the structure presheaf map of
its target chart, is the structure presheaf map of its source chart followed by `c`:
the defining pointwise equation of the square category. -/
theorem inverseImageRanSquareHomComp {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (E : (inverseImageSquareCategory X₁ X₂ c).1) :
    E.obj.hom.hom ≫
        homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E).object.v =
      homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.1.obj E).object.v ≫
        c.hom := by
  ext T x
  show (homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E).object.v).app T
      (E.obj.hom.hom.app T x) =
    c.hom.app T
      ((homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.1.obj E).object.v).app T x)
  rw [homOfStrongTrans_app, homOfStrongTrans_app]
  exact E.property T x

/-- The scheme pullback of chart schemes over a chart scheme, for two morphisms of
algebraic spaces to the middle chart space. -/
private noncomputable def inverseImageRanPullbackScheme {XA XB XZ : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData XA} {B : SchemeChartEtaleObjectData XB}
    {Z : SchemeChartEtaleObjectData XZ} (α : A.object.V ⟶ Z.object.V)
    (β : B.object.V ⟶ Z.object.V) : Scheme.{u} :=
  pullback (inverseImageRanSchemeMap α) (inverseImageRanSchemeMap β)

/-- The first projection from the chart pullback scheme to the first chart space. -/
private noncomputable def inverseImageRanPullbackFstSpace {XA XB XZ : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData XA} {B : SchemeChartEtaleObjectData XB}
    {Z : SchemeChartEtaleObjectData XZ} (α : A.object.V ⟶ Z.object.V)
    (β : B.object.V ⟶ Z.object.V) :
    AlgSpace.ofScheme.obj (inverseImageRanPullbackScheme α β) ⟶ A.object.V :=
  AlgSpace.ofScheme.map
      (pullback.fst (inverseImageRanSchemeMap α) (inverseImageRanSchemeMap β)) ≫
    A.chart.inv

/-- The second projection from the chart pullback scheme to the second chart space. -/
private noncomputable def inverseImageRanPullbackSndSpace {XA XB XZ : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData XA} {B : SchemeChartEtaleObjectData XB}
    {Z : SchemeChartEtaleObjectData XZ} (α : A.object.V ⟶ Z.object.V)
    (β : B.object.V ⟶ Z.object.V) :
    AlgSpace.ofScheme.obj (inverseImageRanPullbackScheme α β) ⟶ B.object.V :=
  AlgSpace.ofScheme.map
      (pullback.snd (inverseImageRanSchemeMap α) (inverseImageRanSchemeMap β)) ≫
    B.chart.inv

/-- The presheaf map of the first projection from the chart pullback scheme. -/
private theorem inverseImageRanPullbackFstSpace_hom {XA XB XZ : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData XA} {B : SchemeChartEtaleObjectData XB}
    {Z : SchemeChartEtaleObjectData XZ} (α : A.object.V ⟶ Z.object.V)
    (β : B.object.V ⟶ Z.object.V) :
    (inverseImageRanPullbackFstSpace α β).hom =
      yoneda.map (pullback.fst (inverseImageRanSchemeMap α)
        (inverseImageRanSchemeMap β)) ≫ A.chart.inv.hom := by
  show (AlgSpace.ofScheme.map (pullback.fst (inverseImageRanSchemeMap α)
      (inverseImageRanSchemeMap β))).hom ≫ A.chart.inv.hom = _
  rw [AlgSpace.ofScheme_map_hom]

/-- The presheaf map of the second projection from the chart pullback scheme. -/
private theorem inverseImageRanPullbackSndSpace_hom {XA XB XZ : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData XA} {B : SchemeChartEtaleObjectData XB}
    {Z : SchemeChartEtaleObjectData XZ} (α : A.object.V ⟶ Z.object.V)
    (β : B.object.V ⟶ Z.object.V) :
    (inverseImageRanPullbackSndSpace α β).hom =
      yoneda.map (pullback.snd (inverseImageRanSchemeMap α)
        (inverseImageRanSchemeMap β)) ≫ B.chart.inv.hom := by
  show (AlgSpace.ofScheme.map (pullback.snd (inverseImageRanSchemeMap α)
      (inverseImageRanSchemeMap β))).hom ≫ B.chart.inv.hom = _
  rw [AlgSpace.ofScheme_map_hom]

/-- The chart pullback square of presheaves over the middle chart space is a pullback:
paste the scheme pullback square of chart schemes with the chart isomorphisms. -/
private theorem inverseImageRanChartPullbackIsPullback {XA XB XZ : SchPseudofunctor.{u}}
    {A : SchemeChartEtaleObjectData XA} {B : SchemeChartEtaleObjectData XB}
    {Z : SchemeChartEtaleObjectData XZ} (α : A.object.V ⟶ Z.object.V)
    (β : B.object.V ⟶ Z.object.V) :
    IsPullback (inverseImageRanPullbackFstSpace α β).hom
      (inverseImageRanPullbackSndSpace α β).hom α.hom β.hom := by
  have hAiso : IsIso A.chart.inv.hom :=
    ⟨⟨A.chart.hom.hom,
      congrArg (fun e : AlgSpace.ofScheme.obj A.U ⟶ AlgSpace.ofScheme.obj A.U => e.hom)
        A.chart.inv_hom_id,
      congrArg (fun e : A.object.V ⟶ A.object.V => e.hom) A.chart.hom_inv_id⟩⟩
  have hBiso : IsIso B.chart.inv.hom :=
    ⟨⟨B.chart.hom.hom,
      congrArg (fun e : AlgSpace.ofScheme.obj B.U ⟶ AlgSpace.ofScheme.obj B.U => e.hom)
        B.chart.inv_hom_id,
      congrArg (fun e : B.object.V ⟶ B.object.V => e.hom) B.chart.hom_inv_id⟩⟩
  have hZiso : IsIso Z.chart.inv.hom :=
    ⟨⟨Z.chart.hom.hom,
      congrArg (fun e : AlgSpace.ofScheme.obj Z.U ⟶ AlgSpace.ofScheme.obj Z.U => e.hom)
        Z.chart.inv_hom_id,
      congrArg (fun e : Z.object.V ⟶ Z.object.V => e.hom) Z.chart.hom_inv_id⟩⟩
  have hZhom : Z.chart.hom.hom ≫ Z.chart.inv.hom = 𝟙 _ :=
    congrArg (fun e : Z.object.V ⟶ Z.object.V => e.hom) Z.chart.hom_inv_id
  have hscheme : IsPullback
      (yoneda.map (pullback.fst (inverseImageRanSchemeMap α)
        (inverseImageRanSchemeMap β)))
      (yoneda.map (pullback.snd (inverseImageRanSchemeMap α)
        (inverseImageRanSchemeMap β)))
      (yoneda.map (inverseImageRanSchemeMap α))
      (yoneda.map (inverseImageRanSchemeMap β)) := by
    apply IsPullback.of_isLimit_cone
      (c := yoneda.mapCone (pullback.cone (inverseImageRanSchemeMap α)
        (inverseImageRanSchemeMap β)))
    exact isLimitOfPreserves yoneda (pullback.isLimit _ _)
  have tB : IsPullback (yoneda.map (inverseImageRanSchemeMap β)) B.chart.inv.hom
      Z.chart.inv.hom β.hom := by
    haveI := hBiso
    haveI := hZiso
    apply IsPullback.of_vert_isIso
    refine ⟨?_⟩
    rw [inverseImageRanSchemeMap_hom]
    simp only [Category.assoc, hZhom, Category.comp_id]
  have paste1 := hscheme.paste_vert tB
  have tA : IsPullback A.chart.inv.hom
      (yoneda.map (inverseImageRanSchemeMap α) ≫ Z.chart.inv.hom) α.hom
      (𝟙 Z.object.V.obj) := by
    haveI := hAiso
    apply IsPullback.of_horiz_isIso
    refine ⟨?_⟩
    rw [inverseImageRanSchemeMap_hom]
    simp only [Category.assoc, hZhom, Category.comp_id]
  have h := paste1.paste_horiz tA
  simpa only [Category.comp_id, inverseImageRanPullbackFstSpace_hom,
    inverseImageRanPullbackSndSpace_hom] using h

/-- The presheaf map of a composite of algebraic-space morphisms is the composite of
the presheaf maps. -/
private theorem inverseImageRanAlgSpaceCompHom {A B C : AlgSpace.{u}} (f : A ⟶ B)
    (g : B ⟶ C) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The presheaf maps of a chart isomorphism compose to the identity on the chart space. -/
private theorem inverseImageRanChartHomInvHom {X : SchPseudofunctor.{u}}
    (A : SchemeChartEtaleObjectData X) :
    A.chart.hom.hom ≫ A.chart.inv.hom = 𝟙 _ :=
  congrArg (fun e : A.object.V ⟶ A.object.V => e.hom) A.chart.hom_inv_id

/-- The presheaf maps of a chart isomorphism compose to the identity on the chart scheme. -/
private theorem inverseImageRanChartInvHomHom {X : SchPseudofunctor.{u}}
    (A : SchemeChartEtaleObjectData X) :
    A.chart.inv.hom ≫ A.chart.hom.hom = 𝟙 _ :=
  congrArg (fun e : AlgSpace.ofScheme.obj A.U ⟶ AlgSpace.ofScheme.obj A.U => e.hom)
    A.chart.inv_hom_id

/-- Scheme maps are determined by their algebraic-space maps. -/
private theorem inverseImageRanSchemeMapInj {S T : Scheme.{u}} {f g : S ⟶ T}
    (h : AlgSpace.ofScheme.map f = AlgSpace.ofScheme.map g) : f = g :=
  AlgSpace.ofScheme.map_injective h

/-- The chart pullback data over an algebraic space `X`: the scheme pullback of two
chart schemes over a third, as a scheme chart over `X` via the first chart. -/
private noncomputable def inverseImageRanPullbackChartData {X : AlgSpace.{u}}
    {W Y Z : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (g : W ⟶ Z) (f : Y ⟶ Z) :
    InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) :=
  ⟨etaleRestrict W.object
      (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom))
      (isEtaleSpaceHom_of_isPullback_fst _ _
        (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom)
        (inverseImageRanChartPullbackIsPullback (EtaleSiteHom.φ g.hom)
          (EtaleSiteHom.φ f.hom))
        (etaleSiteHom_isEtale (ofAlgSpace X) (algebraicSpace_isDeligneMumford X) f.hom)),
    inverseImageRanPullbackScheme (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom),
    Iso.refl _⟩

/-- Pullbacks in the site of scheme objects over an algebraic space: for two arrows
`g : W ⟶ Z` and `f : Y ⟶ Z` of scheme charts over `X`, there are arrows from the chart
pullback data to `W` and `Y` forming a pullback square in the scheme-object site,
with the chart-pullback projections as underlying maps. -/
private theorem inverseImageRanExistsIsPullbackChart {X : AlgSpace.{u}}
    {W Y Z : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (g : W ⟶ Z) (f : Y ⟶ Z) :
    ∃ (p₁ : inverseImageRanPullbackChartData g f ⟶ W)
      (p₂ : inverseImageRanPullbackChartData g f ⟶ Y),
      IsPullback p₁ p₂ g f ∧
      EtaleSiteHom.φ p₁.hom =
        inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom) ∧
      EtaleSiteHom.φ p₂.hom =
        inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom) := by
  have hDM : IsDeligneMumford (ofAlgSpace X) := algebraicSpace_isDeligneMumford X
  have hPB := inverseImageRanChartPullbackIsPullback (EtaleSiteHom.φ g.hom)
    (EtaleSiteHom.φ f.hom)
  have hfst : IsEtaleSpaceHom
      (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom)) :=
    isEtaleSpaceHom_of_isPullback_fst _ _
      (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom) hPB
      (etaleSiteHom_isEtale (ofAlgSpace X) hDM f.hom)
  let Pobj := etaleRestrict W.object
    (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom)) hfst
  let p₁ : inverseImageRanPullbackChartData g f ⟶ W := InducedCategory.homMk
    (etaleRestrictHom W.object
      (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom)) hfst)
  have hp₁φ : EtaleSiteHom.φ p₁.hom =
      inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom) :=
    etaleRestrictHom_φ _ _ _
  obtain ⟨p₂hom, hp₂φ, -⟩ := etaleSite_overLift
    (etaleRestrictHom W.object
      (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom)) hfst ≫
      g.hom) f.hom
    (inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom)) (by
      apply ObjectProperty.hom_ext
      show ((inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom)
          (EtaleSiteHom.φ f.hom)) ≫ EtaleSiteHom.φ f.hom).hom =
        ((EtaleSiteHom.φ
          (etaleRestrictHom W.object
            (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom)
              (EtaleSiteHom.φ f.hom)) hfst ≫ g.hom)).hom)
      rw [show EtaleSiteHom.φ
          (etaleRestrictHom W.object
            (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom)
              (EtaleSiteHom.φ f.hom)) hfst ≫ g.hom) =
        inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom)
          (EtaleSiteHom.φ f.hom) ≫ EtaleSiteHom.φ g.hom from by
        rw [EtaleSiteHom.comp_φ, etaleRestrictHom_φ]]
      exact hPB.w.symm)
  let p₂ : inverseImageRanPullbackChartData g f ⟶ Y := InducedCategory.homMk p₂hom
  have hp₂φ' : EtaleSiteHom.φ p₂.hom =
      inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom) :=
    hp₂φ
  have hw : p₁ ≫ g = p₂ ≫ f := by
    apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom]
    apply inverseImageChartProductSiteHom_eq_of_φ_eq
    rw [EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ, hp₁φ, hp₂φ']
    apply ObjectProperty.hom_ext
    exact hPB.w
  -- The pair map from a cone `s` to the chart pullback space.
  have hwsch : ∀ s : PullbackCone g f,
      inverseImageRanSchemeMap (EtaleSiteHom.φ s.fst.hom) ≫
          inverseImageRanSchemeMap (EtaleSiteHom.φ g.hom) =
        inverseImageRanSchemeMap (EtaleSiteHom.φ s.snd.hom) ≫
          inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom) :=
    fun s => by

      apply inverseImageRanSchemeMapInj
      have hφ : EtaleSiteHom.φ s.fst.hom ≫ EtaleSiteHom.φ g.hom =
          EtaleSiteHom.φ s.snd.hom ≫ EtaleSiteHom.φ f.hom := by
        have h := s.condition
        show EtaleSiteHom.φ (s.fst ≫ g).hom = EtaleSiteHom.φ (s.snd ≫ f).hom
        rw [show (s.fst ≫ g).hom = s.fst.hom ≫ g.hom from rfl,
          show (s.snd ≫ f).hom = s.snd.hom ≫ f.hom from rfl,
          EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ]
        exact congrArg (fun m : s.pt ⟶ Z => EtaleSiteHom.φ m.hom) h
      calc AlgSpace.ofScheme.map
            (inverseImageRanSchemeMap (EtaleSiteHom.φ s.fst.hom) ≫
              inverseImageRanSchemeMap (EtaleSiteHom.φ g.hom))
          = s.pt.chart.inv ≫ (EtaleSiteHom.φ s.fst.hom ≫ EtaleSiteHom.φ g.hom) ≫
              Z.chart.hom := by
            simp [inverseImageRanSchemeMap_map, Category.assoc]
        _ = s.pt.chart.inv ≫ (EtaleSiteHom.φ s.snd.hom ≫ EtaleSiteHom.φ f.hom) ≫
              Z.chart.hom := by rw [hφ]
        _ = AlgSpace.ofScheme.map
            (inverseImageRanSchemeMap (EtaleSiteHom.φ s.snd.hom) ≫
              inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom)) := by
            simp [inverseImageRanSchemeMap_map, Category.assoc]
  let φT : ∀ s : PullbackCone g f, s.pt.object.V ⟶
      AlgSpace.ofScheme.obj
        (inverseImageRanPullbackScheme (EtaleSiteHom.φ g.hom) (EtaleSiteHom.φ f.hom)) :=
    fun s => s.pt.chart.hom ≫ AlgSpace.ofScheme.map
      (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ s.fst.hom))
        (inverseImageRanSchemeMap (EtaleSiteHom.φ s.snd.hom)) (hwsch s))
  have hφT : ∀ s : PullbackCone g f,
      φT s ≫ inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom)
          (EtaleSiteHom.φ f.hom) = EtaleSiteHom.φ s.fst.hom ∧
        φT s ≫ inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom)
          (EtaleSiteHom.φ f.hom) = EtaleSiteHom.φ s.snd.hom := by
    intro s
    constructor
    · apply ObjectProperty.hom_ext
      calc (φT s ≫ inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom)
            (EtaleSiteHom.φ f.hom)).hom
          = s.pt.chart.hom.hom ≫ yoneda.map (pullback.lift
              (inverseImageRanSchemeMap (EtaleSiteHom.φ s.fst.hom))
              (inverseImageRanSchemeMap (EtaleSiteHom.φ s.snd.hom)) (hwsch s)) ≫
            yoneda.map (pullback.fst (inverseImageRanSchemeMap (EtaleSiteHom.φ g.hom))
              (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))) ≫ W.chart.inv.hom := by
            simp only [φT, inverseImageRanAlgSpaceCompHom,
              inverseImageRanPullbackFstSpace_hom, AlgSpace.ofScheme_map_hom,
              Category.assoc]
        _ = s.pt.chart.hom.hom ≫ yoneda.map
              (inverseImageRanSchemeMap (EtaleSiteHom.φ s.fst.hom)) ≫
              W.chart.inv.hom := by
            rw [← Category.assoc (yoneda.map (pullback.lift _ _ (hwsch s)))
              (yoneda.map (pullback.fst _ _)) W.chart.inv.hom, ← Functor.map_comp,
              pullback.lift_fst]
        _ = s.pt.chart.hom.hom ≫ s.pt.chart.inv.hom ≫ (EtaleSiteHom.φ s.fst.hom).hom ≫
              W.chart.hom.hom ≫ W.chart.inv.hom := by
            rw [inverseImageRanSchemeMap_hom]
            simp only [Category.assoc]
        _ = (EtaleSiteHom.φ s.fst.hom).hom := by
            rw [← Category.assoc s.pt.chart.hom.hom s.pt.chart.inv.hom
              ((EtaleSiteHom.φ s.fst.hom).hom ≫ W.chart.hom.hom ≫ W.chart.inv.hom),
              inverseImageRanChartHomInvHom, Category.id_comp,
              inverseImageRanChartHomInvHom, Category.comp_id]
    · apply ObjectProperty.hom_ext
      calc (φT s ≫ inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom)
            (EtaleSiteHom.φ f.hom)).hom
          = s.pt.chart.hom.hom ≫ yoneda.map (pullback.lift
              (inverseImageRanSchemeMap (EtaleSiteHom.φ s.fst.hom))
              (inverseImageRanSchemeMap (EtaleSiteHom.φ s.snd.hom)) (hwsch s)) ≫
            yoneda.map (pullback.snd (inverseImageRanSchemeMap (EtaleSiteHom.φ g.hom))
              (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))) ≫ Y.chart.inv.hom := by
            simp only [φT, inverseImageRanAlgSpaceCompHom,
              inverseImageRanPullbackSndSpace_hom, AlgSpace.ofScheme_map_hom,
              Category.assoc]
        _ = s.pt.chart.hom.hom ≫ yoneda.map
              (inverseImageRanSchemeMap (EtaleSiteHom.φ s.snd.hom)) ≫
              Y.chart.inv.hom := by
            rw [← Category.assoc (yoneda.map (pullback.lift _ _ (hwsch s)))
              (yoneda.map (pullback.snd _ _)) Y.chart.inv.hom, ← Functor.map_comp,
              pullback.lift_snd]
        _ = s.pt.chart.hom.hom ≫ s.pt.chart.inv.hom ≫ (EtaleSiteHom.φ s.snd.hom).hom ≫
              Y.chart.hom.hom ≫ Y.chart.inv.hom := by
            rw [inverseImageRanSchemeMap_hom]
            simp only [Category.assoc]
        _ = (EtaleSiteHom.φ s.snd.hom).hom := by
            rw [← Category.assoc s.pt.chart.hom.hom s.pt.chart.inv.hom
              ((EtaleSiteHom.φ s.snd.hom).hom ≫ Y.chart.hom.hom ≫ Y.chart.inv.hom),
              inverseImageRanChartHomInvHom, Category.id_comp,
              inverseImageRanChartHomInvHom, Category.comp_id]
  have hex : ∀ s : PullbackCone g f, ∃ k : s.pt.object ⟶ Pobj,
      EtaleSiteHom.φ k = φT s := by
    intro s
    obtain ⟨k, hk, -⟩ := etaleSite_overLift s.fst.hom p₁.hom (φT s) (by
      rw [hp₁φ]
      exact (hφT s).1)
    exact ⟨k, hk⟩
  choose k hk using hex
  refine ⟨p₁, p₂, ⟨⟨hw⟩, ⟨?_⟩⟩, hp₁φ, hp₂φ'⟩
  refine PullbackCone.IsLimit.mk hw (fun s => InducedCategory.homMk (k s)) (fun s => ?_)
    (fun s => ?_) (fun s m hm₁ hm₂ => ?_)
  · apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom, InducedCategory.homMk_hom]
    apply inverseImageChartProductSiteHom_eq_of_φ_eq
    rw [EtaleSiteHom.comp_φ, hk, hp₁φ]
    exact (hφT s).1
  · apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom, InducedCategory.homMk_hom]
    apply inverseImageChartProductSiteHom_eq_of_φ_eq
    rw [EtaleSiteHom.comp_φ, hk, hp₂φ']
    exact (hφT s).2
  · have hφm : EtaleSiteHom.φ m.hom = φT s := by
      apply ObjectProperty.hom_ext
      apply hPB.hom_ext
      · show (EtaleSiteHom.φ m.hom).hom ≫
            (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom)
              (EtaleSiteHom.φ f.hom)).hom =
          (φT s).hom ≫ (inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom)
              (EtaleSiteHom.φ f.hom)).hom
        have e1 : EtaleSiteHom.φ m.hom ≫
              inverseImageRanPullbackFstSpace (EtaleSiteHom.φ g.hom)
                (EtaleSiteHom.φ f.hom) = EtaleSiteHom.φ s.fst.hom := by
          rw [← hp₁φ, ← EtaleSiteHom.comp_φ]
          exact congrArg (fun n : s.pt ⟶ W => EtaleSiteHom.φ n.hom) hm₁
        rw [← (hφT s).1] at e1
        exact congrArg (fun e : s.pt.object.V ⟶ W.object.V => e.hom) e1
      · show (EtaleSiteHom.φ m.hom).hom ≫
            (inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom)
              (EtaleSiteHom.φ f.hom)).hom =
          (φT s).hom ≫ (inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom)
              (EtaleSiteHom.φ f.hom)).hom
        have e2 : EtaleSiteHom.φ m.hom ≫
              inverseImageRanPullbackSndSpace (EtaleSiteHom.φ g.hom)
                (EtaleSiteHom.φ f.hom) = EtaleSiteHom.φ s.snd.hom := by
          rw [← hp₂φ', ← EtaleSiteHom.comp_φ]
          exact congrArg (fun n : s.pt ⟶ Y => EtaleSiteHom.φ n.hom) hm₂
        rw [← (hφT s).2] at e2
        exact congrArg (fun e : s.pt.object.V ⟶ Y.object.V => e.hom) e2
    have hmk : m.hom = k s := by
      apply inverseImageChartProductSiteHom_eq_of_φ_eq
      rw [hφm, hk]
    apply InducedCategory.hom_ext
    exact hmk

/-- Two squares over a common square `D`, with source arrows from a common source
chart `W` from `W` to their source charts becoming equal over `D`, have a common
predecessor square over `W`: the square whose target chart is the chart pullback of
the two target charts over the target chart of `D`, with underlying map induced by
the scheme pullback lift. -/
private theorem inverseImageRanExistsCommonSquare {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {D E₁ E₂ : (inverseImageSquareCategory X₁ X₂ c).1}
    (h₁ : E₁ ⟶ D) (h₂ : E₂ ⟶ D)
    {W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    (a₁ : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj E₁)
    (a₂ : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj E₂)
    (ha : a₁ ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map h₁ =
      a₂ ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map h₂) :
    ∃ (Z : (inverseImageSquareCategory X₁ X₂ c).1) (z₁ : Z ⟶ E₁) (z₂ : Z ⟶ E₂)
      (hZ : (inverseImageSquareCategory X₁ X₂ c).2.1.obj Z = W),
      z₁ ≫ h₁ = z₂ ≫ h₂ ∧
      (inverseImageSquareCategory X₁ X₂ c).2.1.map z₁ = eqToHom hZ ≫ a₁ ∧
      (inverseImageSquareCategory X₁ X₂ c).2.1.map z₂ = eqToHom hZ ≫ a₂ := by
  obtain ⟨π₁, π₂, hPB2, hπ₁φ, hπ₂φ⟩ := inverseImageRanExistsIsPullbackChart
    ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁)
    ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂)
  have hw₁ : EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.1.map h₁).hom ≫
        D.obj.hom =
      E₁.obj.hom ≫
        EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom :=
    h₁.hom.w
  have hw₂ : EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.1.map h₂).hom ≫
        D.obj.hom =
      E₂.obj.hom ≫
        EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom :=
    h₂.hom.w
  have hwsch : inverseImageRanSchemeMap
        (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom) ≫
        inverseImageRanSchemeMap
          (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom) =
      inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom) ≫
        inverseImageRanSchemeMap
          (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom) := by
    apply inverseImageRanSchemeMapInj
    calc AlgSpace.ofScheme.map
          (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom) ≫
            inverseImageRanSchemeMap
              (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom))
        = W.chart.inv ≫ (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom ≫
            EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom) ≫
            ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).chart.hom := by
          simp [inverseImageRanSchemeMap_map, Category.assoc]
      _ = W.chart.inv ≫ (EtaleSiteHom.φ a₁.hom ≫
            EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.1.map h₁).hom ≫
            D.obj.hom) ≫
            ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).chart.hom := by
          rw [← hw₁]
      _ = W.chart.inv ≫ (EtaleSiteHom.φ a₂.hom ≫
            EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.1.map h₂).hom ≫
            D.obj.hom) ≫
            ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).chart.hom := by
          rw [← Category.assoc (EtaleSiteHom.φ a₁.hom)
              (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.1.map h₁).hom) D.obj.hom,
            ← Category.assoc (EtaleSiteHom.φ a₂.hom)
              (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.1.map h₂).hom) D.obj.hom,
            ← EtaleSiteHom.comp_φ, ← EtaleSiteHom.comp_φ]
          exact congrArg (fun t => W.chart.inv ≫
            (t ≫ D.obj.hom) ≫ ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).chart.hom)
            (congrArg (fun m => EtaleSiteHom.φ m.hom) ha)
      _ = W.chart.inv ≫ (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom ≫
            EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom) ≫
            ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).chart.hom := by
          rw [hw₂]
      _ = AlgSpace.ofScheme.map
          (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom) ≫
            inverseImageRanSchemeMap
              (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom)) := by
          simp [inverseImageRanSchemeMap_map, Category.assoc]
  let sZ : W.object.V ⟶
      (inverseImageRanPullbackChartData
        ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁)
        ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂)).object.V :=
    W.chart.hom ≫ AlgSpace.ofScheme.map
      (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
        (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch)
  have hsZ₁ : sZ ≫ EtaleSiteHom.φ π₁.hom = EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom := by
    rw [hπ₁φ]
    show (W.chart.hom ≫ AlgSpace.ofScheme.map
        (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
          (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch)) ≫
      inverseImageRanPullbackFstSpace
        (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom)
        (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom) =
      EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom
    calc (W.chart.hom ≫ AlgSpace.ofScheme.map
          (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
            (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch)) ≫
        inverseImageRanPullbackFstSpace
          (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom)
          (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom)
        = W.chart.hom ≫ (AlgSpace.ofScheme.map
            (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
              (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch) ≫
          AlgSpace.ofScheme.map
            (pullback.fst
              (inverseImageRanSchemeMap
                (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom))
              (inverseImageRanSchemeMap
                (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom)))) ≫
          ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₁).chart.inv := by
          simp only [inverseImageRanPullbackFstSpace, Category.assoc]
      _ = W.chart.hom ≫ AlgSpace.ofScheme.map
            (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
              (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch ≫
            pullback.fst
              (inverseImageRanSchemeMap
                (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom))
              (inverseImageRanSchemeMap
                (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom))) ≫
          ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₁).chart.inv := by
          rw [← Functor.map_comp]
      _ = W.chart.hom ≫ AlgSpace.ofScheme.map
            (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom)) ≫
          ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₁).chart.inv := by
          rw [pullback.lift_fst]
      _ = EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom := by
          rw [inverseImageRanSchemeMap_map,
            show ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₁).chart =
              E₁.obj.right.chart from rfl]
          simp [Category.assoc]
  have hsZ₂ : sZ ≫ EtaleSiteHom.φ π₂.hom = EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom := by
    rw [hπ₂φ]
    show (W.chart.hom ≫ AlgSpace.ofScheme.map
        (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
          (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch)) ≫
      inverseImageRanPullbackSndSpace
        (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom)
        (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom) =
      EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom
    calc (W.chart.hom ≫ AlgSpace.ofScheme.map
          (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
            (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch)) ≫
        inverseImageRanPullbackSndSpace
          (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom)
          (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom)
        = W.chart.hom ≫ (AlgSpace.ofScheme.map
            (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
              (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch) ≫
          AlgSpace.ofScheme.map
            (pullback.snd
              (inverseImageRanSchemeMap
                (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom))
              (inverseImageRanSchemeMap
                (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom)))) ≫
          ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₂).chart.inv := by
          simp only [inverseImageRanPullbackSndSpace, Category.assoc]
      _ = W.chart.hom ≫ AlgSpace.ofScheme.map
            (pullback.lift (inverseImageRanSchemeMap (EtaleSiteHom.φ a₁.hom ≫ E₁.obj.hom))
              (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) hwsch ≫
            pullback.snd
              (inverseImageRanSchemeMap
                (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom))
              (inverseImageRanSchemeMap
                (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom))) ≫
          ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₂).chart.inv := by
          rw [← Functor.map_comp]
      _ = W.chart.hom ≫ AlgSpace.ofScheme.map
            (inverseImageRanSchemeMap (EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom)) ≫
          ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₂).chart.inv := by
          rw [pullback.lift_snd]
      _ = EtaleSiteHom.φ a₂.hom ≫ E₂.obj.hom := by
          rw [inverseImageRanSchemeMap_map,
            show ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₂).chart =
              E₂.obj.right.chart from rfl]
          simp [Category.assoc]
  have hP2v : homOfStrongTrans
        (inverseImageRanPullbackChartData
          ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁)
          ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂)).object.v =
      (inverseImageRanPullbackFstSpace
        (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom)
        (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom)).hom ≫
        homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₁).object.v :=
    inverseImageRanEtaleRestrict_homOfStrongTrans
      ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₁).object
      (inverseImageRanPullbackFstSpace
        (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom)
        (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom))
      (isEtaleSpaceHom_of_isPullback_fst _ _ _ _
        (inverseImageRanChartPullbackIsPullback _ _)
        (etaleSiteHom_isEtale (ofAlgSpace X₂) (algebraicSpace_isDeligneMumford X₂)
          ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom))
  have hsZc : sZ.hom ≫ homOfStrongTrans
        (inverseImageRanPullbackChartData
          ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁)
          ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂)).object.v =
      homOfStrongTrans W.object.v ≫ c.hom := by
    have e1 : sZ.hom ≫ (inverseImageRanPullbackFstSpace
          (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁).hom)
          (EtaleSiteHom.φ ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂).hom)).hom =
        (EtaleSiteHom.φ a₁.hom).hom ≫ E₁.obj.hom.hom := by
      have hsZ₁' := hsZ₁
      rw [hπ₁φ] at hsZ₁'
      simp only [← inverseImageRanAlgSpaceCompHom]
      exact congrArg (fun e : W.object.V ⟶
        ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₁).object.V => e.hom) hsZ₁'
    calc sZ.hom ≫ homOfStrongTrans
          (inverseImageRanPullbackChartData
            ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₁)
            ((inverseImageSquareCategory X₁ X₂ c).2.2.map h₂)).object.v
        = (EtaleSiteHom.φ a₁.hom).hom ≫ E₁.obj.hom.hom ≫
            homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj E₁).object.v := by
          rw [hP2v, ← Category.assoc, e1, Category.assoc]
      _ = (EtaleSiteHom.φ a₁.hom).hom ≫
            homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.1.obj E₁).object.v ≫
            c.hom := by
          rw [inverseImageRanSquareHomComp c E₁]
      _ = homOfStrongTrans W.object.v ≫ c.hom := by
          rw [← Category.assoc, etaleSiteHom_φ_hom_comp]
  let z₁ : inverseImageSquareMk c W _ sZ hsZc ⟶ E₁ :=
    inverseImageSquareHomMk c a₁ π₁ hsZ₁.symm
  let z₂ : inverseImageSquareMk c W _ sZ hsZc ⟶ E₂ :=
    inverseImageSquareHomMk c a₂ π₂ hsZ₂.symm
  refine ⟨inverseImageSquareMk c W _ sZ hsZc, z₁, z₂,
    inverseImageSquareMk_fst c W _ sZ hsZc, ?_, ?_, ?_⟩
  · apply inverseImageSquareHom_ext c
    · rw [Functor.map_comp, Functor.map_comp, inverseImageSquareHomMk_fst_map,
        inverseImageSquareHomMk_fst_map, Category.assoc, Category.assoc, ha]
    · rw [Functor.map_comp, Functor.map_comp, inverseImageSquareHomMk_snd_map,
        inverseImageSquareHomMk_snd_map, Category.assoc, Category.assoc]
      congr 1
      exact hPB2.w
  · exact inverseImageSquareHomMk_fst_map c a₁ π₁ hsZ₁.symm
  · exact inverseImageSquareHomMk_fst_map c a₂ π₂ hsZ₂.symm

/-- The pullback chart over the source site for a square `D` and a target chart arrow
`f`: the chart pullback of the source chart of `D` and the domain chart of `f` over
the target chart of `D`, as a scheme chart over the source algebraic space. -/
private noncomputable def inverseImageRanPullbackChart {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D) :
    InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object) :=
  ⟨etaleRestrict
      ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object
      (inverseImageRanPullbackFstSpace D.obj.hom (EtaleSiteHom.φ f.hom))
      (isEtaleSpaceHom_of_isPullback_fst _ _ _ _
        (inverseImageRanChartPullbackIsPullback D.obj.hom (EtaleSiteHom.φ f.hom))
        (etaleSiteHom_isEtale (ofAlgSpace X₂) (algebraicSpace_isDeligneMumford X₂) f.hom)),
    inverseImageRanPullbackScheme D.obj.hom (EtaleSiteHom.φ f.hom), Iso.refl _⟩

/-- The arrow from the pullback chart over a square `D` for a target chart arrow `f`
to the source chart of `D`. -/
private noncomputable def inverseImageRanPullbackChartHom {X₁ X₂ : AlgSpace.{u}}
    (c : X₁ ⟶ X₂) (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D) :
    inverseImageRanPullbackChart c D f ⟶
      (inverseImageSquareCategory X₁ X₂ c).2.1.obj D :=
  InducedCategory.homMk (etaleRestrictHom
    ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object
    (inverseImageRanPullbackFstSpace D.obj.hom (EtaleSiteHom.φ f.hom))
    (isEtaleSpaceHom_of_isPullback_fst _ _ _ _
      (inverseImageRanChartPullbackIsPullback D.obj.hom (EtaleSiteHom.φ f.hom))
      (etaleSiteHom_isEtale (ofAlgSpace X₂) (algebraicSpace_isDeligneMumford X₂) f.hom)))

/-- The underlying algebraic-space map of the arrow from the pullback chart to the
source chart of `D` is the first chart-pullback projection. -/
private theorem inverseImageRanPullbackChartHom_φ {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D) :
    EtaleSiteHom.φ (inverseImageRanPullbackChartHom c D f).hom =
      inverseImageRanPullbackFstSpace D.obj.hom (EtaleSiteHom.φ f.hom) :=
  etaleRestrictHom_φ _ _ _

/-- The comap precoverage on the scheme-object site of an algebraic space is stable
under base change: pullback squares there are chart pullbacks up to isomorphism, and
points lift through the chart pullback presheaf square. -/
private theorem inverseImageRanComapIsStableUnderBaseChange {X : AlgSpace.{u}} :
    ((etalePrecoverage (ofAlgSpace X).toSchPseudofunctor).comap
      (inducedFunctor (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace X).toSchPseudofunctor => A.object))).IsStableUnderBaseChange := by
  refine ⟨?_⟩
  intro ι S Xs f hf Y0 g P p₁ p₂ hpb
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hf
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  dsimp only [etalePrecoverage, chartEtalePrecoverage] at hf ⊢
  obtain ⟨hfet, hfpts⟩ := hf
  refine ⟨?_, ?_⟩
  · intro W q hq
    rcases hq with ⟨i⟩
    exact etaleSiteHom_isEtale (ofAlgSpace X) (algebraicSpace_isDeligneMumford X) _
  · intro x
    obtain ⟨W0, fi, hfi, y, hy⟩ := hfpts (Points.map (EtaleSiteHom.φ g.hom).hom x)
    rcases hfi with ⟨i⟩
    obtain ⟨π₁', π₂', hchart, hπ₁φ, hπ₂φ⟩ := inverseImageRanExistsIsPullbackChart (f i) g
    have hPB' := inverseImageRanChartPullbackIsPullback (EtaleSiteHom.φ (f i).hom)
      (EtaleSiteHom.φ g.hom)
    obtain ⟨z', hz'⟩ := points_lift_of_presheaf_isPullback hPB'.flip x y hy.symm
    let hu : P i ≅ inverseImageRanPullbackChartData (f i) g :=
      @IsPullback.isoIsPullback (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) _ (P i) Y0 (Xs i) _ _ _ _ _ _ _ _ (hpb i) hchart.flip
    refine ⟨(P i).object, (p₁ i).hom, Presieve.ofArrows.mk i,
      Points.map (EtaleSiteHom.φ hu.inv.hom).hom z', ?_⟩
    rw [← pointsMap_comp]
    have hfac : (EtaleSiteHom.φ hu.inv.hom).hom ≫ (EtaleSiteHom.φ (p₁ i).hom).hom =
        (EtaleSiteHom.φ π₂'.hom).hom := by
      have h1 : EtaleSiteHom.φ hu.inv.hom ≫ EtaleSiteHom.φ (p₁ i).hom =
          EtaleSiteHom.φ π₂'.hom := by
        rw [← EtaleSiteHom.comp_φ]
        exact congrArg (fun m => EtaleSiteHom.φ m.hom)
          (@IsPullback.isoIsPullback_inv_fst (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) _ (P i) Y0 (Xs i) _ _ _ _ _ _ _ _ (hpb i) hchart.flip)
      simp only [← inverseImageRanAlgSpaceCompHom]
      exact congrArg (fun e : (inverseImageRanPullbackChartData (f i) g).object.V ⟶
        Y0.object.V => e.hom) h1
    rw [hfac, hπ₂φ]
    exact hz'

/-- The comap precoverage on the scheme-object site of an algebraic space has
pullbacks of covering arrows: they are the chart pullbacks in the site. -/
private theorem inverseImageRanComapHasPullbacks {X : AlgSpace.{u}} :
    ((etalePrecoverage (ofAlgSpace X).toSchPseudofunctor).comap
      (inducedFunctor (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace X).toSchPseudofunctor => A.object))).HasPullbacks := by
  refine ⟨?_⟩
  intro X' Y R f hR
  refine ⟨?_⟩
  intro Z h hh
  obtain ⟨p₁, p₂, hchart, -, -⟩ := inverseImageRanExistsIsPullbackChart h f
  exact hchart.hasPullback

/-- For a square `D` and a target chart arrow `f`, the chart pullback square over `D`
determined by `f`, with its arrow to `D`. -/
private theorem inverseImageRanExistsSquareOver {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D) :
    ∃ (E : (inverseImageSquareCategory X₁ X₂ c).1) (hE : E ⟶ D)
      (h1 : (inverseImageSquareCategory X₁ X₂ c).2.1.obj E =
        inverseImageRanPullbackChart c D f)
      (h2 : (inverseImageSquareCategory X₁ X₂ c).2.2.obj E = W),
      (inverseImageSquareCategory X₁ X₂ c).2.1.map hE =
        eqToHom h1 ≫ inverseImageRanPullbackChartHom c D f ∧
      (inverseImageSquareCategory X₁ X₂ c).2.2.map hE = eqToHom h2 ≫ f := by
  have h2full : W.chart.inv.hom ≫ homOfStrongTrans W.object.v =
      yoneda.map (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom)) ≫
        D.obj.right.chart.inv.hom ≫
        homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.v := by
    rw [inverseImageRanSchemeMap_hom,
      show ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).chart =
        D.obj.right.chart from rfl]
    simp only [Category.assoc]
    rw [← Category.assoc D.obj.right.chart.hom.hom D.obj.right.chart.inv.hom
        (homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.v),
      inverseImageRanChartHomInvHom, Category.id_comp, etaleSiteHom_φ_hom_comp]
  have h1 : D.obj.left.chart.inv.hom ≫ D.obj.hom.hom =
      yoneda.map (inverseImageRanSchemeMap D.obj.hom) ≫
        D.obj.right.chart.inv.hom := by
    rw [inverseImageRanSchemeMap_hom]
    simp only [Category.assoc]
    rw [inverseImageRanChartHomInvHom, Category.comp_id]
  have hsndc : (inverseImageRanPullbackSndSpace D.obj.hom
        (EtaleSiteHom.φ f.hom)).hom ≫ homOfStrongTrans W.object.v =
      homOfStrongTrans (inverseImageRanPullbackChart c D f).object.v ≫ c.hom := by
    calc (inverseImageRanPullbackSndSpace D.obj.hom (EtaleSiteHom.φ f.hom)).hom ≫
          homOfStrongTrans W.object.v
        = yoneda.map (pullback.snd (inverseImageRanSchemeMap D.obj.hom)
            (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))) ≫ W.chart.inv.hom ≫
            homOfStrongTrans W.object.v := by
          rw [inverseImageRanPullbackSndSpace_hom, Category.assoc]
      _ = yoneda.map (pullback.snd (inverseImageRanSchemeMap D.obj.hom)
            (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))) ≫
            yoneda.map (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom)) ≫
            D.obj.right.chart.inv.hom ≫
            homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.v := by
          rw [h2full]
      _ = yoneda.map (pullback.fst (inverseImageRanSchemeMap D.obj.hom)
            (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))) ≫
            yoneda.map (inverseImageRanSchemeMap D.obj.hom) ≫
            D.obj.right.chart.inv.hom ≫
            homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.v := by
          rw [← Category.assoc
            (yoneda.map (pullback.snd (inverseImageRanSchemeMap D.obj.hom)
              (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))))
            (yoneda.map (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom)))
            (D.obj.right.chart.inv.hom ≫
              homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.v),
            ← Functor.map_comp, ← pullback.condition, Functor.map_comp]
          simp only [Category.assoc]
      _ = yoneda.map (pullback.fst (inverseImageRanSchemeMap D.obj.hom)
            (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))) ≫
            D.obj.left.chart.inv.hom ≫
            D.obj.hom.hom ≫
            homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.v := by
          rw [← Category.assoc
            (yoneda.map (inverseImageRanSchemeMap D.obj.hom))
            (D.obj.right.chart.inv.hom)
            (homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.v),
            ← h1]
          simp only [Category.assoc]
      _ = (inverseImageRanPullbackFstSpace D.obj.hom (EtaleSiteHom.φ f.hom)).hom ≫
            homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v ≫
            c.hom := by
          rw [inverseImageRanPullbackFstSpace_hom, inverseImageRanSquareHomComp c D]
          simp only [Category.assoc]
      _ = homOfStrongTrans (inverseImageRanPullbackChart c D f).object.v ≫ c.hom := by
          show _ = homOfStrongTrans (etaleRestrict
            ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object
            (inverseImageRanPullbackFstSpace D.obj.hom (EtaleSiteHom.φ f.hom))
            (isEtaleSpaceHom_of_isPullback_fst _ _ _ _
              (inverseImageRanChartPullbackIsPullback D.obj.hom (EtaleSiteHom.φ f.hom))
              (etaleSiteHom_isEtale (ofAlgSpace X₂) (algebraicSpace_isDeligneMumford X₂)
                f.hom))).v ≫ c.hom
          rw [inverseImageRanEtaleRestrict_homOfStrongTrans, Category.assoc]
  have h2' : W.chart.inv.hom ≫ (EtaleSiteHom.φ f.hom).hom =
      yoneda.map (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom)) ≫
        D.obj.right.chart.inv.hom := by
    rw [inverseImageRanSchemeMap_hom,
      show ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).chart =
        D.obj.right.chart from rfl]
    simp [Category.assoc, inverseImageRanChartHomInvHom]
  have hwP : EtaleSiteHom.φ (inverseImageRanPullbackChartHom c D f).hom ≫ D.obj.hom =
      inverseImageRanPullbackSndSpace D.obj.hom (EtaleSiteHom.φ f.hom) ≫
        EtaleSiteHom.φ f.hom := by
    rw [inverseImageRanPullbackChartHom_φ]
    apply ObjectProperty.hom_ext
    calc (inverseImageRanPullbackFstSpace D.obj.hom (EtaleSiteHom.φ f.hom)).hom ≫
          D.obj.hom.hom
        = yoneda.map (pullback.fst (inverseImageRanSchemeMap D.obj.hom)
            (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))) ≫
            yoneda.map (inverseImageRanSchemeMap D.obj.hom) ≫
            D.obj.right.chart.inv.hom := by
          rw [inverseImageRanPullbackFstSpace_hom, Category.assoc, h1]
      _ = yoneda.map (pullback.snd (inverseImageRanSchemeMap D.obj.hom)
            (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))) ≫
            yoneda.map (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom)) ≫
            D.obj.right.chart.inv.hom := by
          rw [← Category.assoc
            (yoneda.map (pullback.fst (inverseImageRanSchemeMap D.obj.hom)
              (inverseImageRanSchemeMap (EtaleSiteHom.φ f.hom))))
            (yoneda.map (inverseImageRanSchemeMap D.obj.hom))
            (D.obj.right.chart.inv.hom),
            ← Functor.map_comp, pullback.condition, Functor.map_comp]
          simp only [Category.assoc]
      _ = (inverseImageRanPullbackSndSpace D.obj.hom (EtaleSiteHom.φ f.hom)).hom ≫
            (EtaleSiteHom.φ f.hom).hom := by
          rw [inverseImageRanPullbackSndSpace_hom, ← h2']
          simp only [Category.assoc]
  refine ⟨inverseImageSquareMk c (inverseImageRanPullbackChart c D f) W
    (inverseImageRanPullbackSndSpace D.obj.hom (EtaleSiteHom.φ f.hom)) hsndc,
    inverseImageSquareHomMk c (inverseImageRanPullbackChartHom c D f) f hwP,
    inverseImageSquareMk_fst c _ W _ hsndc,
    inverseImageSquareMk_snd c _ W _ hsndc, ?_, ?_⟩
  · exact inverseImageSquareHomMk_fst_map c _ f hwP
  · exact inverseImageSquareHomMk_snd_map c _ f hwP

/-- Points of the source chart of a square lift through the chart pullback square
determined by a target chart arrow, given a point of the target chart factoring
through the arrow. -/
private theorem inverseImageRanExistsPointLift {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D)
    (x : Points ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V.obj)
    (y : Points W.object.V.obj)
    (hy : Points.map (EtaleSiteHom.φ f.hom).hom y = Points.map D.obj.hom.hom x) :
    ∃ z : Points (inverseImageRanPullbackChart c D f).object.V.obj,
      Points.map (EtaleSiteHom.φ (inverseImageRanPullbackChartHom c D f).hom).hom z = x := by
  have hPB := inverseImageRanChartPullbackIsPullback D.obj.hom (EtaleSiteHom.φ f.hom)
  obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hPB x y hy.symm
  refine ⟨z, ?_⟩
  rw [inverseImageRanPullbackChartHom_φ]
  exact hz

/-- The pullback arrows over a square from a generating family of its target chart
are étale in the source étale site. -/
private theorem inverseImageRanOfArrowsEtale {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {R0 : Presieve ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D)}
    {W0 : AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor}
    (q : W0 ⟶ ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object)
    (hq : Presieve.ofArrows (fun i : Σ' (W : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
          A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D), R0 f =>
      (inverseImageRanPullbackChart c D i.2.1).object)
      (fun i : Σ' (W : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
          A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D), R0 f =>
      (inverseImageRanPullbackChartHom c D i.2.1).hom) q) :
    IsEtaleSpaceHom (EtaleSiteHom.φ q) := by
  rw [Presieve.ofArrows.eq_eqToHom_comp_hom_idx hq, EtaleSiteHom.comp_φ]
  apply isEtaleSpaceHom_comp
  · have hiso : IsIso (EtaleSiteHom.φ (eqToHom hq.obj_idx.symm)) :=
      ⟨⟨EtaleSiteHom.φ (eqToHom hq.obj_idx), by
        rw [← EtaleSiteHom.comp_φ]
        exact congrArg (fun m => EtaleSiteHom.φ m)
          (eqToHom_trans hq.obj_idx.symm hq.obj_idx), by
        rw [← EtaleSiteHom.comp_φ]
        exact congrArg (fun m => EtaleSiteHom.φ m)
          (eqToHom_trans hq.obj_idx hq.obj_idx.symm)⟩⟩
    exact iso_isEtaleSpaceHom
      ⟨EtaleSiteHom.φ (eqToHom hq.obj_idx.symm),
        EtaleSiteHom.φ (eqToHom hq.obj_idx), by
          rw [← EtaleSiteHom.comp_φ]
          exact congrArg (fun m => EtaleSiteHom.φ m)
            (eqToHom_trans hq.obj_idx.symm hq.obj_idx), by
          rw [← EtaleSiteHom.comp_φ]
          exact congrArg (fun m => EtaleSiteHom.φ m)
            (eqToHom_trans hq.obj_idx hq.obj_idx.symm)⟩
  · exact etaleSiteHom_isEtale (ofAlgSpace X₁) (algebraicSpace_isDeligneMumford X₁) _

/-- The pullback arrows over a square from a generating family of its target chart
are jointly surjective on points of the source chart. -/
private theorem inverseImageRanOfArrowsPoints {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {R0 : Presieve ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D)}
    (hR0pts : ∀ x : Points ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.V.obj,
      ∃ (W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
            A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D),
        R0 f ∧ ∃ y : Points W.object.V.obj,
          Points.map (EtaleSiteHom.φ f.hom).hom y = x)
    (x : Points ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V.obj) :
    ∃ (W0 : AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (q : W0 ⟶ ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object),
      Presieve.ofArrows (fun i : Σ' (W : InducedCategory
          (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
            A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D), R0 f =>
        (inverseImageRanPullbackChart c D i.2.1).object)
        (fun i : Σ' (W : InducedCategory
          (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
            A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D), R0 f =>
        (inverseImageRanPullbackChartHom c D i.2.1).hom) q ∧
        ∃ y : Points W0.V.obj, Points.map (EtaleSiteHom.φ q).hom y = x := by
  obtain ⟨W, f, hf, y, hy⟩ := hR0pts (Points.map D.obj.hom.hom x)
  obtain ⟨z, hz⟩ := inverseImageRanExistsPointLift c D f x y hy
  refine ⟨(inverseImageRanPullbackChart c D f).object,
    (inverseImageRanPullbackChartHom c D f).hom, ?_, z, ?_⟩
  · exact Presieve.ofArrows.mk' ⟨W, f, hf⟩ rfl (by simp)
  · exact hz

/-- The pullback arrows over a square from a generating family of its target chart
form a covering presieve of its source chart in the comap precoverage: they are
étale, and points of the source chart lift through the chart pullback squares. -/
private theorem inverseImageRanOfArrowsMemComap {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {R0 : Presieve ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D)}
    (hR0pts : ∀ x : Points ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.V.obj,
      ∃ (W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
            A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D),
        R0 f ∧ ∃ y : Points W.object.V.obj,
          Points.map (EtaleSiteHom.φ f.hom).hom y = x) :
    Presieve.ofArrows (fun i : Σ' (W : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
          A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D), R0 f =>
      inverseImageRanPullbackChart c D i.2.1)
      (fun i : Σ' (W : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
          A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D), R0 f =>
      inverseImageRanPullbackChartHom c D i.2.1) ∈
      (((etalePrecoverage (ofAlgSpace X₁).toSchPseudofunctor).comap
        (inducedFunctor (fun A : SchemeChartEtaleObjectData
          (ofAlgSpace X₁).toSchPseudofunctor => A.object))).coverings
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D)) := by
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  dsimp only [etalePrecoverage, chartEtalePrecoverage]
  exact ⟨fun {W} q hq => inverseImageRanOfArrowsEtale c D q hq,
    fun x => inverseImageRanOfArrowsPoints c D hR0pts x⟩

/-- Covers of the target chart of a square pull back to covers of its source chart:
for a square `D` and a covering sieve `T` of its target chart, the functor pushforward
along the first projection of the functor pullback along the second projection of `T`
is a covering sieve of the source chart of `D`. The pullback squares are the chart
pullbacks of the square's source chart along a generating family of the cover. -/
private theorem inverseImageRanFunctorPushforwardMem {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {T : Sieve ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D)}
    (hT : T ∈ schemeObjectSite (ofAlgSpace X₂).toSchPseudofunctor
      ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D)) :
    (T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).functorPushforward
        (inverseImageSquareCategory X₁ X₂ c).2.1 ∈
      schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D) := by
  haveI := inverseImageRanComapIsStableUnderBaseChange (X := X₂)
  haveI := inverseImageRanComapHasPullbacks (X := X₂)
  haveI := etalePrecoverage_stableComposition (ofAlgSpace X₂).toSchPseudofunctor
  haveI := etalePrecoverage_hasIsos (ofAlgSpace X₂).toSchPseudofunctor
  have hT' : T ∈ ((etalePrecoverage (ofAlgSpace X₂).toSchPseudofunctor).comap
      (inducedFunctor (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace X₂).toSchPseudofunctor => A.object))).toGrothendieck
      ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D) := hT
  obtain ⟨R0, hR0, hR0le⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hT'
  have hR0pts : ∀ x : Points ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.V.obj,
      ∃ (W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
            A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D),
        R0 f ∧ ∃ y : Points W.object.V.obj,
          Points.map (EtaleSiteHom.φ f.hom).hom y = x := by
    have h := hR0
    rw [Precoverage.mem_comap_iff] at h
    dsimp only [etalePrecoverage, chartEtalePrecoverage] at h
    obtain ⟨-, hpts⟩ := h
    intro x
    obtain ⟨W0, fi, hfi, y, hy⟩ := hpts x
    rw [Presieve.map_iff] at hfi
    obtain ⟨W, hW, f, hf, heq⟩ := hfi
    subst hW
    simp only [eqToHom_refl, Category.id_comp] at heq
    subst heq
    exact ⟨W, f, hf, y, hy⟩
  have hmem := inverseImageRanOfArrowsMemComap c D hR0pts
  have hgen : Sieve.generate (Presieve.ofArrows
      (fun i : Σ' (W : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
          A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D), R0 f =>
      inverseImageRanPullbackChart c D i.2.1)
      (fun i : Σ' (W : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
          A.object)) (f : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.2.obj D), R0 f =>
      inverseImageRanPullbackChartHom c D i.2.1)) ∈
      schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D) :=
    Precoverage.generate_mem_toGrothendieck hmem
  refine GrothendieckTopology.superset_covering _ ?_ hgen
  intro Z a ha
  obtain ⟨Y0, h, g, hg, rfl⟩ := ha
  rcases hg with ⟨i⟩
  obtain ⟨E, hE, hh1, hh2, hhE1, hhE2⟩ :=
    inverseImageRanExistsSquareOver c D i.2.1
  have hEmem : (T.functorPullback
      (inverseImageSquareCategory X₁ X₂ c).2.2).arrows hE := by
    rw [Sieve.functorPullback_arrows]
    show T.arrows ((inverseImageSquareCategory X₁ X₂ c).2.2.map hE)
    rw [hhE2]
    exact T.downward_closed (hR0le i.1 i.2.1 i.2.2) (eqToHom hh2)
  have hId : eqToHom hh1.symm ≫ eqToHom hh1 = 𝟙 _ := by
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  have hpfmem : ((T.functorPullback
        (inverseImageSquareCategory X₁ X₂ c).2.2).functorPushforward
        (inverseImageSquareCategory X₁ X₂ c).2.1).arrows
      (inverseImageRanPullbackChartHom c D i.2.1) :=
    ⟨E, hE, eqToHom hh1.symm, hEmem, by
      rw [hhE1, ← Category.assoc, hId, Category.id_comp]⟩
  exact Sieve.downward_closed _ hpfmem h

/-- The pullback along the second projection of a square of a covering sieve of its
target chart is a sheaf condition for every sheaf on the source site restricted along
the first projection: a compatible family over the pullback sieve descends to a
compatible family over its pushforward along the first projection, which is a covering
sieve of the source chart, where it amalgamates by the sheaf condition. -/
private theorem inverseImageRanIsSheafForPullback {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1)
    {T : Sieve ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D)}
    (hT : T ∈ schemeObjectSite (ofAlgSpace X₂).toSchPseudofunctor
      ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D))
    (ℱ : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) (Type (u + 1))) :
    Presieve.IsSheafFor ((inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙ ℱ.obj)
      (T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).arrows := by
  intro x hx
  have hSpCov : (T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).functorPushforward
        (inverseImageSquareCategory X₁ X₂ c).2.1 ∈
      schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D) :=
    inverseImageRanFunctorPushforwardMem c D hT
  have hexists : ∀ (W : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor =>
          A.object)) (a : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj D),
      ((T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).functorPushforward
        (inverseImageSquareCategory X₁ X₂ c).2.1).arrows a →
      ∃ (E : (inverseImageSquareCategory X₁ X₂ c).1) (h : E ⟶ D)
        (a' : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj E),
        ((T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).arrows h) ∧
        a = a' ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map h :=
    fun W a ha => ha
  choose E h a' hh heq using hexists
  have hwell : ∀ {W : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor =>
          A.object)} (a : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj D)
      (E₁ E₂ : (inverseImageSquareCategory X₁ X₂ c).1) (h₁ : E₁ ⟶ D) (h₂ : E₂ ⟶ D)
      (a₁' : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj E₁)
      (a₂' : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj E₂)
      (hh₁ : (T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).arrows h₁)
      (hh₂ : (T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).arrows h₂)
      (e₁ : a = a₁' ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map h₁)
      (e₂ : a = a₂' ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map h₂),
      ℱ.obj.map a₁'.op (x h₁ hh₁) = ℱ.obj.map a₂'.op (x h₂ hh₂) := by
    intro W a E₁ E₂ h₁ h₂ a₁' a₂' hh₁ hh₂ e₁ e₂
    obtain ⟨Z, z₁, z₂, hZ, hz12, hz1p, hz2p⟩ :=
      inverseImageRanExistsCommonSquare c h₁ h₂ a₁' a₂' (e₁.symm.trans e₂)
    subst hZ
    simp only [eqToHom_refl, Category.id_comp] at hz1p hz2p
    have hcomp := hx z₁ z₂ hh₁ hh₂ hz12
    simp [hz1p, hz2p] at hcomp
    exact hcomp
  let y : Presieve.FamilyOfElements ℱ.obj
      ((T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).functorPushforward
        (inverseImageSquareCategory X₁ X₂ c).2.1).arrows :=
    fun {W} (a : W ⟶ (inverseImageSquareCategory X₁ X₂ c).2.1.obj D)
      (ha : ((T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).functorPushforward
        (inverseImageSquareCategory X₁ X₂ c).2.1).arrows a) =>
      ℱ.obj.map (a' W a ha).op (x (h W a ha) (hh W a ha))
  have hycompat : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hg
    show ℱ.obj.map g₁.op (ℱ.obj.map (a' _ f₁ h₁).op (x (h _ f₁ h₁) (hh _ f₁ h₁))) =
      ℱ.obj.map g₂.op (ℱ.obj.map (a' _ f₂ h₂).op (x (h _ f₂ h₂) (hh _ f₂ h₂)))
    simp only [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp]
    exact hwell (g₁ ≫ f₁) (E _ f₁ h₁) (E _ f₂ h₂) (h _ f₁ h₁) (h _ f₂ h₂)
      (g₁ ≫ a' _ f₁ h₁) (g₂ ≫ a' _ f₂ h₂)
      (hh _ f₁ h₁) (hh _ f₂ h₂)
      (by rw [Category.assoc, ← heq _ f₁ h₁])
      (hg.trans (by rw [Category.assoc, ← heq _ f₂ h₂]))
  obtain ⟨t, ht, htuniq⟩ := ℱ.property.isSheafFor
    ((T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).functorPushforward
      (inverseImageSquareCategory X₁ X₂ c).2.1) hSpCov y hycompat
  refine ⟨t, ?_, ?_⟩
  · intro Y f hf
    have ha : ((T.functorPullback (inverseImageSquareCategory X₁ X₂ c).2.2).functorPushforward
        (inverseImageSquareCategory X₁ X₂ c).2.1).arrows
        ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) :=
      ⟨Y, f, 𝟙 _, hf, by simp⟩
    calc ((inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙ ℱ.obj).map f.op t
        = ℱ.obj.map (a' _ ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha).op
            (x (h _ ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha)
              (hh _ ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha)) :=
          ht ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha
      _ = x f hf := by
          have hw := hwell ((inverseImageSquareCategory X₁ X₂ c).2.1.map f)
            (E _ ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha) Y
            (h _ ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha) f
            (a' _ ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha) (𝟙 _)
            (hh _ ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha) hf
            (heq _ ((inverseImageSquareCategory X₁ X₂ c).2.1.map f) ha) (by simp)
          simpa using hw
  · intro t' ht'
    apply htuniq
    intro W a ha
    show ℱ.obj.map a.op t' =
      ℱ.obj.map (a' _ a ha).op (x (h _ a ha) (hh _ a ha))
    calc ℱ.obj.map a.op t'
        = ℱ.obj.map ((a' _ a ha ≫
            (inverseImageSquareCategory X₁ X₂ c).2.1.map (h _ a ha)).op) t' :=
          congrArg (fun u => ℱ.obj.map u.op t') (heq _ a ha)
      _ = ℱ.obj.map (a' _ a ha).op
            (x (h _ a ha) (hh _ a ha)) := by
          simp only [op_comp, Functor.map_comp, CategoryTheory.comp_apply]
          exact congrArg (fun v => ℱ.obj.map (a' _ a ha).op v)
            (ht' (h _ a ha) (hh _ a ha))

/-- The chart map of an object of the small étale site of an algebraic space is
étale. -/
private theorem inverseImageRanIsEtaleChartMap {X : AlgSpace.{u}}
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) :
    IsEtaleSpaceHom (ObjectProperty.homMk (homOfStrongTrans Q.v) : Q.V ⟶ X) := by
  have h1 : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.ofPresheafMap (homOfStrongTrans Q.v)) :=
    isRepresentableWith_of_iso (mapNatTransHomOfStrongTransIso Q.v).symm Q.isEtale
  exact (isEtaleSpaceHom_iff _).2 h1

/-- The fibre product in presheaves of algebraic spaces `X₁ → X₂ ← V.V` for a chart
`V` over `X₂`, as an algebraic space. -/
private noncomputable def inverseImageRanFiberProductAlgSpace {X₁ X₂ : AlgSpace.{u}}
    (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)) :
    AlgSpace.{u} :=
  ⟨pullback c.hom (homOfStrongTrans V.object.v),
    isAlgebraicSpace_pullback _ _ X₁.2 V.object.V.2 X₂.2⟩

/-- The first projection from the fibre product algebraic space to `X₁`. -/
private noncomputable def inverseImageRanFiberFst {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)) :
    inverseImageRanFiberProductAlgSpace c V ⟶ X₁ :=
  ObjectProperty.homMk (pullback.fst c.hom (homOfStrongTrans V.object.v))

/-- The second projection from the fibre product algebraic space to `V.V`. -/
private noncomputable def inverseImageRanFiberSnd {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)) :
    inverseImageRanFiberProductAlgSpace c V ⟶ V.object.V :=
  ObjectProperty.homMk (pullback.snd c.hom (homOfStrongTrans V.object.v))

/-- The first projection from the fibre product algebraic space is étale, as a base
change of the chart map of `V`. -/
private theorem inverseImageRanFiberFst_isEtale {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)) :
    IsEtaleSpaceHom (inverseImageRanFiberFst c V) :=
  isEtaleSpaceHom_of_isPullback_fst (inverseImageRanFiberFst c V)
    (inverseImageRanFiberSnd c V) c
    (ObjectProperty.homMk (homOfStrongTrans V.object.v) : V.object.V ⟶ X₂)
    (IsPullback.of_hasPullback _ _) (inverseImageRanIsEtaleChartMap V.object)

/-- The map from the chart space of a square's source chart to the fibre product
algebraic space over its target chart. -/
private noncomputable def inverseImageRanFiberLiftMap {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1) :
    ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V ⟶
      inverseImageRanFiberProductAlgSpace c
        ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D) :=
  ObjectProperty.homMk (pullback.lift (homOfStrongTrans
      ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v) D.obj.hom.hom
    (inverseImageRanSquareHomComp c D).symm)

/-- The map to the fibre product over a square is étale, by cancellation along the
first projection. -/
private theorem inverseImageRanFiberLiftMap_isEtale {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (D : (inverseImageSquareCategory X₁ X₂ c).1) :
    IsEtaleSpaceHom (inverseImageRanFiberLiftMap c D) := by
  apply isEtaleSpaceHom_of_comp _ (inverseImageRanFiberFst c _)
    (inverseImageRanFiberFst_isEtale c _)
  have hcomp : inverseImageRanFiberLiftMap c D ≫ inverseImageRanFiberFst c _ =
      (ObjectProperty.homMk (homOfStrongTrans
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v) :
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V ⟶ X₁) := by
    apply ObjectProperty.hom_ext
    show (pullback.lift _ _ _) ≫ pullback.fst c.hom (homOfStrongTrans _) =
      homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v
    exact pullback.lift_fst _ _ _
  rw [hcomp]
  exact inverseImageRanIsEtaleChartMap _

/-- An object of the small étale site of the fibre product algebraic space, from the
source chart of a square. -/
private noncomputable def inverseImageRanSquareEtaleObjectOverFiber {X₁ X₂ : AlgSpace.{u}}
    (c : X₁ ⟶ X₂) (D : (inverseImageSquareCategory X₁ X₂ c).1) :
    AlgebraicSpaceEtaleObject
      (ofAlgSpace (inverseImageRanFiberProductAlgSpace c
        ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D))).toSchPseudofunctor :=
  ⟨((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V,
    Pseudofunctor.ofPresheafMap (inverseImageRanFiberLiftMap c D).hom,
    (isEtaleSpaceHom_iff _).1 (inverseImageRanFiberLiftMap_isEtale c D)⟩

/-- The source chart of a square, regarded as a scheme chart over the fibre product
algebraic space over its target chart. -/
private noncomputable def inverseImageRanSquareChartOverFiber {X₁ X₂ : AlgSpace.{u}}
    (c : X₁ ⟶ X₂) (D : (inverseImageSquareCategory X₁ X₂ c).1) :
    SchemeChartEtaleObjectData
      (ofAlgSpace (inverseImageRanFiberProductAlgSpace c
        ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D))).toSchPseudofunctor :=
  ⟨inverseImageRanSquareEtaleObjectOverFiber c D,
    ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).U,
    ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).chart⟩

/-- The object of the small étale site over `X₁` obtained from a chart over the fibre
product by composing with the first projection. -/
private noncomputable def inverseImageRanFiberChartObj {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (B : AlgebraicSpaceEtaleObject
      (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor) :
    AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor :=
  ⟨B.V, Pseudofunctor.ofPresheafMap (homOfStrongTrans B.v ≫
      pullback.fst c.hom (homOfStrongTrans V.object.v)), by
    have h1 : IsRepresentableWith (HoldsViaSome @Etale)
        (Pseudofunctor.ofPresheafMap (homOfStrongTrans B.v)) :=
      isRepresentableWith_of_iso (mapNatTransHomOfStrongTransIso B.v).symm B.isEtale
    have h2 : IsRepresentableWith (HoldsViaSome @Etale)
        (Pseudofunctor.ofPresheafMap (pullback.fst c.hom (homOfStrongTrans V.object.v))) :=
      (isEtaleSpaceHom_iff _).1 (inverseImageRanFiberFst_isEtale c V)
    exact isRepresentableWith_of_iso
      (Pseudofunctor.ofPresheafMapComp _ _).symm
      (compositionRepresentableEtale _ _ h1 h2)⟩

/-- A scheme chart over the fibre product algebraic space, regarded as a scheme chart
over `X₁` via the first projection. -/
private noncomputable def inverseImageRanFiberChart {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (B : SchemeChartEtaleObjectData
      (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor) :
    InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object) :=
  ⟨inverseImageRanFiberChartObj c V B.object, B.U, B.chart⟩

/-- The second-projection map from a fibre chart to the target chart space. -/
private noncomputable def inverseImageRanFiberSndMap {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (B : SchemeChartEtaleObjectData
      (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor) :
    B.object.V ⟶ V.object.V :=
  ObjectProperty.homMk (homOfStrongTrans B.object.v) ≫ inverseImageRanFiberSnd c V

/-- The second-projection map from a fibre chart is over `c`. -/
private theorem inverseImageRanFiberSndMap_over {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (B : SchemeChartEtaleObjectData
      (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor) :
    (inverseImageRanFiberSndMap c V B).hom ≫ homOfStrongTrans V.object.v =
      homOfStrongTrans (inverseImageRanFiberChartObj c V B.object).v ≫ c.hom := by
  have hφ : (inverseImageRanFiberSndMap c V B).hom =
      homOfStrongTrans B.object.v ≫
        pullback.snd c.hom (homOfStrongTrans V.object.v) := rfl
  have hv : homOfStrongTrans (inverseImageRanFiberChartObj c V B.object).v =
      homOfStrongTrans B.object.v ≫
        pullback.fst c.hom (homOfStrongTrans V.object.v) := by
    change homOfStrongTrans (Pseudofunctor.ofPresheafMap
        (homOfStrongTrans B.object.v ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v))) = _
    ext s x
    rfl
  exact
    (congrArg (· ≫ homOfStrongTrans V.object.v) hφ).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (homOfStrongTrans B.object.v ≫ ·)
      (pullback.condition (f := c.hom)
        (g := homOfStrongTrans V.object.v)).symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
    congrArg (· ≫ c.hom) hv.symm

/-- Two strong transformations into a discrete presheaf pseudofunctor are equal when
their underlying presheaf maps are equal. -/
private theorem inverseImageRanStrongTrans_eq_of_hom {C : Type u} [Category.{v} C]
    {X Y : Cᵒᵖ ⥤ Type w}
    {η θ : (Pseudofunctor.ofPresheaf.{w + 1} X).StrongTrans
      (Pseudofunctor.ofPresheaf.{w + 1} Y)}
    (h : homOfStrongTrans η = homOfStrongTrans θ) : η = θ := by
  apply strongTrans_eq_of_pt
  intro T x
  have happ : (homOfStrongTrans η).app (Opposite.op T) x.down.as =
      (homOfStrongTrans θ).app (Opposite.op T) x.down.as :=
    congr_arg (fun f : X ⟶ Y => f.app (Opposite.op T) x.down.as) h
  rw [homOfStrongTrans_app, homOfStrongTrans_app] at happ
  have hx : (⟨⟨x.down.as⟩⟩ :
      (Pseudofunctor.ofPresheaf.{w + 1} X).obj ⟨Opposite.op T⟩) = x :=
    (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T)).left_inv x
  simpa [pt, hx] using happ

/-- The source chart of a square, together with a target-chart arrow to `V`, maps to
the fibre product `X₁ ×_{X₂} V`: the two legs are the structure map of the source and
the square's map followed by the target-chart arrow. -/
private theorem inverseImageRanOverFiberMap_leg {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V) :
    homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v ≫ c.hom =
      (D.obj.hom.hom ≫ (EtaleSiteHom.φ α.hom).hom) ≫ homOfStrongTrans V.object.v := by
  let S := (inverseImageSquareCategory X₁ X₂ c).2.1.obj D
  let T := (inverseImageSquareCategory X₁ X₂ c).2.2.obj D
  have hsquare : D.obj.hom.hom ≫ homOfStrongTrans T.object.v =
      homOfStrongTrans S.object.v ≫ c.hom :=
    inverseImageRanSquareHomComp c D
  have hα : homOfStrongTrans T.object.v =
      (EtaleSiteHom.φ α.hom).hom ≫ homOfStrongTrans V.object.v :=
    (etaleSiteHom_φ_hom_comp α.hom).symm
  calc homOfStrongTrans S.object.v ≫ c.hom
      = D.obj.hom.hom ≫ homOfStrongTrans T.object.v := hsquare.symm
    _ = D.obj.hom.hom ≫ ((EtaleSiteHom.φ α.hom).hom ≫ homOfStrongTrans V.object.v) :=
        congrArg (D.obj.hom.hom ≫ ·) hα
    _ = (D.obj.hom.hom ≫ (EtaleSiteHom.φ α.hom).hom) ≫ homOfStrongTrans V.object.v :=
        (Category.assoc D.obj.hom.hom (EtaleSiteHom.φ α.hom).hom
          (homOfStrongTrans V.object.v)).symm

/-- The map from the source chart space of a square to `X₁ ×_{X₂} V`, along a
target-chart arrow to `V`. -/
private noncomputable def inverseImageRanOverFiberMap {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V) :
    ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V ⟶
      inverseImageRanFiberProductAlgSpace c V :=
  ObjectProperty.homMk (pullback.lift
    (homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v)
    (D.obj.hom.hom ≫ (EtaleSiteHom.φ α.hom).hom)
    (inverseImageRanOverFiberMap_leg c α))

/-- The map from a square's source chart space to the fibre product over `V` is
étale, by cancellation along the first projection. -/
private theorem inverseImageRanOverFiberMap_isEtale {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V) :
    IsEtaleSpaceHom (inverseImageRanOverFiberMap c α) := by
  apply isEtaleSpaceHom_of_comp _ (inverseImageRanFiberFst c V)
    (inverseImageRanFiberFst_isEtale c V)
  have hcomp : inverseImageRanOverFiberMap c α ≫ inverseImageRanFiberFst c V =
      (ObjectProperty.homMk (homOfStrongTrans
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v) :
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V ⟶ X₁) := by
    apply ObjectProperty.hom_ext
    show (pullback.lift _ _ _) ≫ pullback.fst c.hom (homOfStrongTrans V.object.v) =
      homOfStrongTrans ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v
    exact pullback.lift_fst _ _ _
  rw [hcomp]
  exact inverseImageRanIsEtaleChartMap
    ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object

/-- The source chart of a square, regarded as a scheme chart over the fibre product
`X₁ ×_{X₂} V` via the target-chart arrow to `V`. -/
private noncomputable def inverseImageRanOverFiberChart {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V) :
    SchemeChartEtaleObjectData
      (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor :=
  ⟨⟨((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V,
      Pseudofunctor.ofPresheafMap (inverseImageRanOverFiberMap c α).hom,
      (isEtaleSpaceHom_iff _).1 (inverseImageRanOverFiberMap_isEtale c α)⟩,
    ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).U,
    ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).chart⟩

/-- The structure map of a fibre chart of a chart over the fibre product, followed
along a chart arrow into the source of a square, is the underlying map of that arrow
followed by the structure map of the source chart. -/
private theorem inverseImageRanCoverToSource_v {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V)
    (B : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object))
    (φ : B.object.V ⟶ ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V)
    (hφeq : homOfStrongTrans B.object.v =
      φ.hom ≫ (inverseImageRanOverFiberMap c α).hom) :
    (inverseImageRanFiberChart c V B).object.v =
      (Pseudofunctor.ofPresheafMap φ.hom ≫
        (((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v :
          (ofAlgSpace
            ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.V).toSchPseudofunctor ⟶
            (ofAlgSpace X₁).toSchPseudofunctor) :
        (ofAlgSpace (inverseImageRanFiberChart c V B).object.V).toSchPseudofunctor ⟶
          (ofAlgSpace X₁).toSchPseudofunctor) := by
  let S := (inverseImageSquareCategory X₁ X₂ c).2.1.obj D
  have hv : homOfStrongTrans (inverseImageRanFiberChart c V B).object.v =
      homOfStrongTrans B.object.v ≫
        pullback.fst c.hom (homOfStrongTrans V.object.v) := by
    change homOfStrongTrans (Pseudofunctor.ofPresheafMap
        (homOfStrongTrans B.object.v ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v))) = _
    ext s x
    rfl
  have hunit : homOfStrongTrans (Pseudofunctor.ofPresheafMap φ.hom) = φ.hom := by
    ext s x
    rfl
  have hright :=
    (homOfStrongTrans_functorial.2.1 (Pseudofunctor.ofPresheafMap φ.hom) S.object.v).trans
      (congrArg (· ≫ homOfStrongTrans S.object.v) hunit)
  have hfst : (inverseImageRanOverFiberMap c α).hom ≫
      pullback.fst c.hom (homOfStrongTrans V.object.v) =
      homOfStrongTrans S.object.v := by
    have hleg : inverseImageRanOverFiberMap c α ≫ inverseImageRanFiberFst c V =
        (ObjectProperty.homMk (homOfStrongTrans S.object.v) : S.object.V ⟶ X₁) := by
      apply ObjectProperty.hom_ext
      show (pullback.lift _ _ _) ≫ pullback.fst c.hom (homOfStrongTrans V.object.v) =
        homOfStrongTrans S.object.v
      exact pullback.lift_fst _ _ _
    have hcomp : (inverseImageRanOverFiberMap c α ≫ inverseImageRanFiberFst c V).hom =
        (inverseImageRanOverFiberMap c α).hom ≫ (inverseImageRanFiberFst c V).hom := rfl
    have hF : (inverseImageRanFiberFst c V).hom =
        pullback.fst c.hom (homOfStrongTrans V.object.v) := rfl
    have hMk : (ObjectProperty.homMk (homOfStrongTrans S.object.v) : S.object.V ⟶ X₁).hom =
        homOfStrongTrans S.object.v := rfl
    calc (inverseImageRanOverFiberMap c α).hom ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v)
        = (inverseImageRanOverFiberMap c α).hom ≫ (inverseImageRanFiberFst c V).hom :=
          congrArg ((inverseImageRanOverFiberMap c α).hom ≫ ·) hF.symm
      _ = (inverseImageRanOverFiberMap c α ≫ inverseImageRanFiberFst c V).hom := hcomp.symm
      _ = (ObjectProperty.homMk (homOfStrongTrans S.object.v) : S.object.V ⟶ X₁).hom :=
          congrArg (fun e : S.object.V ⟶ X₁ => e.hom) hleg
      _ = homOfStrongTrans S.object.v := hMk
  have hhom : homOfStrongTrans (inverseImageRanFiberChart c V B).object.v =
      φ.hom ≫ homOfStrongTrans S.object.v :=
    calc homOfStrongTrans (inverseImageRanFiberChart c V B).object.v
        = homOfStrongTrans B.object.v ≫
            pullback.fst c.hom (homOfStrongTrans V.object.v) := hv
      _ = (φ.hom ≫ (inverseImageRanOverFiberMap c α).hom) ≫
            pullback.fst c.hom (homOfStrongTrans V.object.v) :=
          congrArg (· ≫ pullback.fst c.hom (homOfStrongTrans V.object.v)) hφeq
      _ = φ.hom ≫ ((inverseImageRanOverFiberMap c α).hom ≫
            pullback.fst c.hom (homOfStrongTrans V.object.v)) :=
          Category.assoc _ _ _
      _ = φ.hom ≫ homOfStrongTrans S.object.v :=
          congrArg (φ.hom ≫ ·) hfst
  exact inverseImageRanStrongTrans_eq_of_hom (hhom.trans hright.symm)

/-- The structure presheaf map of a chart over the fibre product, followed along a
chart arrow into the source of a square, is that arrow's presheaf map followed by
the map from the source chart space into the fibre product. -/
private theorem inverseImageRanCoverToSource_φeq {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V)
    {B : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (f : B ⟶ inverseImageRanOverFiberChart c α) :
    homOfStrongTrans B.object.v =
      (EtaleSiteHom.φ f.hom).hom ≫ (inverseImageRanOverFiberMap c α).hom := by
  have hQ : homOfStrongTrans (inverseImageRanOverFiberChart c α).object.v =
      (inverseImageRanOverFiberMap c α).hom := by
    change homOfStrongTrans (Pseudofunctor.ofPresheafMap
        (inverseImageRanOverFiberMap c α).hom) = _
    ext s x
    rfl
  exact (etaleSiteHom_φ_hom_comp f.hom).symm.trans
    (congrArg ((EtaleSiteHom.φ f.hom).hom ≫ ·) hQ)

/-- A chart arrow over the fibre product, from `B` into the source of a square,
viewed as a chart arrow over `X₁` from the first-projection chart of `B` to that
source. -/
private noncomputable def inverseImageRanCoverToSource {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V)
    {B : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (f : B ⟶ inverseImageRanOverFiberChart c α) :
    inverseImageRanFiberChart c V B ⟶
      (inverseImageSquareCategory X₁ X₂ c).2.1.obj D :=
  let S := (inverseImageSquareCategory X₁ X₂ c).2.1.obj D
  let ψ : B.object.V ⟶ S.object.V := EtaleSiteHom.φ f.hom
  InducedCategory.homMk
    { φ := ψ
      iso := eqToIso (inverseImageRanCoverToSource_v c α B ψ
        (inverseImageRanCoverToSource_φeq c α f)) }

/-- The underlying étale-site map of `inverseImageRanCoverToSource` is the underlying
map of the chart arrow over the fibre product. -/
private theorem inverseImageRanCoverToSource_φ {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V)
    {B : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (f : B ⟶ inverseImageRanOverFiberChart c α) :
    EtaleSiteHom.φ (inverseImageRanCoverToSource c α f).hom = EtaleSiteHom.φ f.hom := by
  rfl

/-- The structure presheaf map of the first-projection chart of `B` is the underlying
presheaf map of a chart arrow `B ⟶ Q` followed by the structure presheaf map of the
source chart. -/
private theorem inverseImageRanCoverToSource_hom {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V)
    {B : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (f : B ⟶ inverseImageRanOverFiberChart c α) :
    homOfStrongTrans (inverseImageRanFiberChart c V B).object.v =
      (EtaleSiteHom.φ f.hom).hom ≫ homOfStrongTrans
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D).object.v := by
  let S := (inverseImageSquareCategory X₁ X₂ c).2.1.obj D
  let Q := inverseImageRanOverFiberChart c α
  let ψ : B.object.V ⟶ S.object.V := EtaleSiteHom.φ f.hom
  have hQ : homOfStrongTrans Q.object.v = (inverseImageRanOverFiberMap c α).hom := by
    change homOfStrongTrans (Pseudofunctor.ofPresheafMap
        (inverseImageRanOverFiberMap c α).hom) = _
    ext s x
    rfl
  have hφeq : homOfStrongTrans B.object.v =
      ψ.hom ≫ (inverseImageRanOverFiberMap c α).hom :=
    (etaleSiteHom_φ_hom_comp f.hom).symm.trans (congrArg (ψ.hom ≫ ·) hQ)
  have hv : homOfStrongTrans (inverseImageRanFiberChart c V B).object.v =
      homOfStrongTrans B.object.v ≫
        pullback.fst c.hom (homOfStrongTrans V.object.v) := by
    change homOfStrongTrans (Pseudofunctor.ofPresheafMap
        (homOfStrongTrans B.object.v ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v))) = _
    ext s x
    rfl
  have hfst : (inverseImageRanOverFiberMap c α).hom ≫
      pullback.fst c.hom (homOfStrongTrans V.object.v) =
      homOfStrongTrans S.object.v := by
    have hleg : inverseImageRanOverFiberMap c α ≫ inverseImageRanFiberFst c V =
        (ObjectProperty.homMk (homOfStrongTrans S.object.v) : S.object.V ⟶ X₁) := by
      apply ObjectProperty.hom_ext
      show (pullback.lift _ _ _) ≫ pullback.fst c.hom (homOfStrongTrans V.object.v) =
        homOfStrongTrans S.object.v
      exact pullback.lift_fst _ _ _
    have hcomp : (inverseImageRanOverFiberMap c α ≫ inverseImageRanFiberFst c V).hom =
        (inverseImageRanOverFiberMap c α).hom ≫ (inverseImageRanFiberFst c V).hom := rfl
    have hF : (inverseImageRanFiberFst c V).hom =
        pullback.fst c.hom (homOfStrongTrans V.object.v) := rfl
    have hMk : (ObjectProperty.homMk (homOfStrongTrans S.object.v) : S.object.V ⟶ X₁).hom =
        homOfStrongTrans S.object.v := rfl
    calc (inverseImageRanOverFiberMap c α).hom ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v)
        = (inverseImageRanOverFiberMap c α).hom ≫ (inverseImageRanFiberFst c V).hom :=
          congrArg ((inverseImageRanOverFiberMap c α).hom ≫ ·) hF.symm
      _ = (inverseImageRanOverFiberMap c α ≫ inverseImageRanFiberFst c V).hom := hcomp.symm
      _ = (ObjectProperty.homMk (homOfStrongTrans S.object.v) : S.object.V ⟶ X₁).hom :=
          congrArg (fun e : S.object.V ⟶ X₁ => e.hom) hleg
      _ = homOfStrongTrans S.object.v := hMk
  calc homOfStrongTrans (inverseImageRanFiberChart c V B).object.v
      = homOfStrongTrans B.object.v ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v) := hv
    _ = (ψ.hom ≫ (inverseImageRanOverFiberMap c α).hom) ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v) :=
        congrArg (· ≫ pullback.fst c.hom (homOfStrongTrans V.object.v)) hφeq
    _ = ψ.hom ≫ ((inverseImageRanOverFiberMap c α).hom ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v)) :=
        Category.assoc _ _ _
    _ = ψ.hom ≫ homOfStrongTrans S.object.v :=
        congrArg (ψ.hom ≫ ·) hfst

/-- The chart arrow `B ⟶ Q` and the square's own map, composed, still lie over `c`
when the source is rewritten as the first-projection chart of `B`. -/
private theorem inverseImageRanCoverSquare_over {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V)
    {B : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (f : B ⟶ inverseImageRanOverFiberChart c α) :
    (EtaleSiteHom.φ f.hom ≫ D.obj.hom).hom ≫ homOfStrongTrans
        ((inverseImageSquareCategory X₁ X₂ c).2.2.obj D).object.v =
      homOfStrongTrans (inverseImageRanFiberChart c V B).object.v ≫ c.hom := by
  let S := (inverseImageSquareCategory X₁ X₂ c).2.1.obj D
  let T := (inverseImageSquareCategory X₁ X₂ c).2.2.obj D
  let ψ : B.object.V ⟶ S.object.V := EtaleSiteHom.φ f.hom
  have hhom := inverseImageRanCoverToSource_hom c α f
  calc (ψ ≫ D.obj.hom).hom ≫ homOfStrongTrans T.object.v
      = (ψ.hom ≫ D.obj.hom.hom) ≫ homOfStrongTrans T.object.v := by
        rw [inverseImageRanAlgSpaceCompHom]
    _ = ψ.hom ≫ (D.obj.hom.hom ≫ homOfStrongTrans T.object.v) :=
        Category.assoc _ _ _
    _ = ψ.hom ≫ (homOfStrongTrans S.object.v ≫ c.hom) :=
        congrArg (ψ.hom ≫ ·) (inverseImageRanSquareHomComp c D)
    _ = (ψ.hom ≫ homOfStrongTrans S.object.v) ≫ c.hom :=
        (Category.assoc _ _ _).symm
    _ = homOfStrongTrans (inverseImageRanFiberChart c V B).object.v ≫ c.hom :=
        congrArg (· ≫ c.hom) hhom.symm

/-- The second-projection map of a chart `B` over the fibre product equals the
underlying map of a chart arrow `B ⟶ Q`, followed by the square's map and by the
target-chart arrow to `V`. -/
private theorem inverseImageRanCoverToFiberSnd {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {D : (inverseImageSquareCategory X₁ X₂ c).1}
    (α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V)
    {B : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (f : B ⟶ inverseImageRanOverFiberChart c α) :
    inverseImageRanFiberSndMap c V B =
      EtaleSiteHom.φ f.hom ≫ D.obj.hom ≫ EtaleSiteHom.φ α.hom := by
  let S := (inverseImageSquareCategory X₁ X₂ c).2.1.obj D
  let ψ : B.object.V ⟶ S.object.V := EtaleSiteHom.φ f.hom
  apply ObjectProperty.hom_ext
  have hφsnd : (inverseImageRanFiberSndMap c V B).hom =
      homOfStrongTrans B.object.v ≫
        pullback.snd c.hom (homOfStrongTrans V.object.v) := rfl
  have hB := inverseImageRanCoverToSource_φeq c α f
  have hmk : (inverseImageRanOverFiberMap c α).hom =
      pullback.lift (homOfStrongTrans S.object.v)
        (D.obj.hom.hom ≫ (EtaleSiteHom.φ α.hom).hom)
        (inverseImageRanOverFiberMap_leg c α) := rfl
  have hlift : (inverseImageRanOverFiberMap c α).hom ≫
      pullback.snd c.hom (homOfStrongTrans V.object.v) =
      D.obj.hom.hom ≫ (EtaleSiteHom.φ α.hom).hom := by
    rw [hmk]
    exact pullback.lift_snd _ _ _
  have hcomp : (ψ ≫ D.obj.hom ≫ EtaleSiteHom.φ α.hom).hom =
      ψ.hom ≫ D.obj.hom.hom ≫ (EtaleSiteHom.φ α.hom).hom := by
    rw [inverseImageRanAlgSpaceCompHom, inverseImageRanAlgSpaceCompHom]
  calc (inverseImageRanFiberSndMap c V B).hom
      = homOfStrongTrans B.object.v ≫
          pullback.snd c.hom (homOfStrongTrans V.object.v) := hφsnd
    _ = (ψ.hom ≫ (inverseImageRanOverFiberMap c α).hom) ≫
          pullback.snd c.hom (homOfStrongTrans V.object.v) :=
        congrArg (· ≫ pullback.snd c.hom (homOfStrongTrans V.object.v)) hB
    _ = ψ.hom ≫ ((inverseImageRanOverFiberMap c α).hom ≫
          pullback.snd c.hom (homOfStrongTrans V.object.v)) :=
        Category.assoc _ _ _
    _ = ψ.hom ≫ (D.obj.hom.hom ≫ (EtaleSiteHom.φ α.hom).hom) :=
        congrArg (ψ.hom ≫ ·) hlift
    _ = (ψ ≫ D.obj.hom ≫ EtaleSiteHom.φ α.hom).hom := hcomp.symm

/-- Compare the values of a section at two structured arrows by mapping both to
the arrow represented by a common predecessor of their underlying objects. -/
private theorem inverseImageRanSectionOfSpan
    {I : Type*} {C : Type*} {T : Type*} [Category I] [Category C] [Category T]
    (P : I ⥤ C) (Q : I ⥤ T) (F : Cᵒᵖ ⥤ Type*)
    {V : T} (j : StructuredArrow (Opposite.op V) Q.op)
    (s : (StructuredArrow.proj (Opposite.op V) Q.op ⋙ P.op ⋙ F).sections)
    {A : C} {E K : I} (g : A ⟶ P.obj j.right.unop)
    (m : E ⟶ j.right.unop) (σ : E ⟶ K)
    (pE : P.obj E = A) (pK : P.obj K = A)
    (qE : Q.obj E = Q.obj j.right.unop) (qK : Q.obj K = V)
    (pm : P.map m = eqToHom pE ≫ g)
    (qm : Q.map m = eqToHom qE ≫ 𝟙 _)
    (pσ : P.map σ = eqToHom pE ≫ 𝟙 A ≫ eqToHom pK.symm)
    (qσ : Q.map σ = eqToHom qE ≫ j.hom.unop ≫ eqToHom qK.symm) :
    F.map g.op (s.val j) =
      F.map (eqToHom pK.symm).op (s.val (StructuredArrow.mk (Y := Opposite.op K)
        (eqToHom (congrArg Opposite.op qK).symm))) := by
  let jE : StructuredArrow (Opposite.op V) Q.op :=
    StructuredArrow.mk (Y := Opposite.op E) (j.hom ≫ (eqToHom qE).op)
  let jK : StructuredArrow (Opposite.op V) Q.op :=
    StructuredArrow.mk (Y := Opposite.op K) (eqToHom (congrArg Opposite.op qK).symm)
  have hwj : j.hom ≫ (Q.map m).op = jE.hom :=
    congrArg (fun k : Q.obj E ⟶ Q.obj j.right.unop => j.hom ≫ k.op)
      (qm.trans (Category.comp_id _))
  have hwσ : jK.hom ≫ (Q.map σ).op = jE.hom := by
    rw [qσ]
    simp only [jK, jE, StructuredArrow.mk_hom_eq_self, op_comp, eqToHom_op,
      Quiver.Hom.op_unop, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  let φm : j ⟶ jE := StructuredArrow.homMk m.op hwj
  let φσ : jK ⟶ jE := StructuredArrow.homMk σ.op hwσ
  have hm : F.map (P.map m).op (s.val j) = s.val jE := s.property φm
  have hσ : F.map (P.map σ).op (s.val jK) = s.val jE := s.property φσ
  cases pE
  simp only [eqToHom_refl, Category.id_comp] at pm pσ
  rw [pm] at hm
  rw [pσ] at hσ
  exact hm.trans hσ.symm

/-- Restricting a diagram section along the source-chart arrow of a chart over the
fibre product yields the section's value on the fibre square of that chart. -/
private theorem inverseImageRanRestrictToFiberArrow {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (G : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) AddCommGrpCat.{u})
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    (j : StructuredArrow (Opposite.op V)
      (inverseImageSquareCategory X₁ X₂ c).2.2.op)
    {B : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (f : B ⟶ inverseImageRanOverFiberChart c j.hom.unop)
    (s : ((StructuredArrow.proj (Opposite.op V)
        (inverseImageSquareCategory X₁ X₂ c).2.2.op ⋙
        ((inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙
          (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u}).obj G)) ⋙ forget AddCommGrpCat.{u}).sections) :
    (forget AddCommGrpCat.{u}).map
        (((sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u}).obj G).map
          (inverseImageRanCoverToSource c j.hom.unop f).op)
        (s.val j) =
      (forget AddCommGrpCat.{u}).map
        (((sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u}).obj G).map
          (eqToHom (inverseImageSquareMk_fst c (inverseImageRanFiberChart c V B) V
            (inverseImageRanFiberSndMap c V B)
            (inverseImageRanFiberSndMap_over c V B)).symm).op)
        (s.val (StructuredArrow.mk
          (Y := Opposite.op (inverseImageSquareMk c (inverseImageRanFiberChart c V B) V
            (inverseImageRanFiberSndMap c V B) (inverseImageRanFiberSndMap_over c V B)))
          (eqToHom (congrArg Opposite.op (inverseImageSquareMk_snd c
            (inverseImageRanFiberChart c V B) V (inverseImageRanFiberSndMap c V B)
            (inverseImageRanFiberSndMap_over c V B))).symm))) := by
  let P := (inverseImageSquareCategory X₁ X₂ c).2.1
  let Q := (inverseImageSquareCategory X₁ X₂ c).2.2
  let D := j.right.unop
  let α : Q.obj D ⟶ V := j.hom.unop
  let A := inverseImageRanFiberChart c V B
  let g : A ⟶ P.obj D := inverseImageRanCoverToSource c α f
  let t := EtaleSiteHom.φ f.hom ≫ D.obj.hom
  have ht := inverseImageRanCoverSquare_over c α f
  let E := inverseImageSquareMk c A (Q.obj D) t ht
  let b := inverseImageRanFiberSndMap c V B
  have hb := inverseImageRanFiberSndMap_over c V B
  let K := inverseImageSquareMk c A V b hb
  have wm : EtaleSiteHom.φ g.hom ≫ D.obj.hom = t ≫ 𝟙 _ := by
    exact (congrArg (· ≫ D.obj.hom) (inverseImageRanCoverToSource_φ c α f)).trans
      (Category.comp_id t).symm
  have wσ : 𝟙 _ ≫ b = t ≫ EtaleSiteHom.φ α.hom := by
    exact (Category.id_comp b).trans ((inverseImageRanCoverToFiberSnd c α f).trans
      (Category.assoc _ _ _).symm)
  let m : E ⟶ D :=
    @inverseImageSquareHomMk X₁ X₂ c A (Q.obj D) t ht D g (𝟙 (Q.obj D)) wm
  let σ : E ⟶ K := inverseImageSquareHomMkBetween c (s := t) (s' := b)
    (h := ht) (h' := hb) (𝟙 A) α wσ
  let F := (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
    AddCommGrpCat.{u}).obj G ⋙ forget AddCommGrpCat.{u}
  exact inverseImageRanSectionOfSpan P Q F j s g m σ
    (inverseImageSquareMk_fst c A (Q.obj D) t ht)
    (inverseImageSquareMk_fst c A V b hb)
    (inverseImageSquareMk_snd c A (Q.obj D) t ht)
    (inverseImageSquareMk_snd c A V b hb)
    (@inverseImageSquareHomMk_fst_map X₁ X₂ c A (Q.obj D) t ht D g (𝟙 (Q.obj D)) wm)
    (@inverseImageSquareHomMk_snd_map X₁ X₂ c A (Q.obj D) t ht D g (𝟙 (Q.obj D)) wm)
    (inverseImageSquareHomMkBetween_fst_map c (s := t) (s' := b)
      (h := ht) (h' := hb) (𝟙 A) α wσ)
    (inverseImageSquareHomMkBetween_snd_map c (s := t) (s' := b)
      (h := ht) (h' := hb) (𝟙 A) α wσ)

/-- The structure map of the first-projection chart of `B`, for a chart arrow
`l : B ⟶ B'` over the fibre product, is the underlying map of `l` followed by the
structure map of the first-projection chart of `B'`. -/
private theorem inverseImageRanFiberChartMap_v {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    {B B' : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (l : B ⟶ B') :
    (inverseImageRanFiberChart c V B).object.v =
      (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ l.hom).hom ≫
        ((inverseImageRanFiberChart c V B').object.v :
          (ofAlgSpace (inverseImageRanFiberChart c V B').object.V).toSchPseudofunctor ⟶
            (ofAlgSpace X₁).toSchPseudofunctor) :
        (ofAlgSpace (inverseImageRanFiberChart c V B).object.V).toSchPseudofunctor ⟶
          (ofAlgSpace X₁).toSchPseudofunctor) := by
  have hv : ∀ E : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object),
      homOfStrongTrans (inverseImageRanFiberChart c V E).object.v =
        homOfStrongTrans E.object.v ≫ pullback.fst c.hom (homOfStrongTrans V.object.v) := by
    intro E
    change homOfStrongTrans (Pseudofunctor.ofPresheafMap
        (homOfStrongTrans E.object.v ≫
          pullback.fst c.hom (homOfStrongTrans V.object.v))) = _
    ext s x
    rfl
  have hunit : homOfStrongTrans (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ l.hom).hom) =
      (EtaleSiteHom.φ l.hom).hom := by
    ext s x
    rfl
  have hright :=
    (homOfStrongTrans_functorial.2.1
      (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ l.hom).hom)
      (inverseImageRanFiberChart c V B').object.v).trans
      (congrArg (· ≫ homOfStrongTrans (inverseImageRanFiberChart c V B').object.v) hunit)
  have hhom : homOfStrongTrans (inverseImageRanFiberChart c V B).object.v =
      (EtaleSiteHom.φ l.hom).hom ≫
        homOfStrongTrans (inverseImageRanFiberChart c V B').object.v := by
    rw [hv B, hv B', ← etaleSiteHom_φ_hom_comp l.hom, Category.assoc]
  exact inverseImageRanStrongTrans_eq_of_hom (hhom.trans hright.symm)

/-- A chart arrow over the fibre product, viewed as an arrow between the
first-projection charts over `X₁`. -/
private noncomputable def inverseImageRanFiberChartMap {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    {B B' : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (l : B ⟶ B') :
    inverseImageRanFiberChart c V B ⟶ inverseImageRanFiberChart c V B' :=
  let ψ : B.object.V ⟶ B'.object.V := EtaleSiteHom.φ l.hom
  InducedCategory.homMk
    { φ := ψ
      iso := eqToIso (inverseImageRanFiberChartMap_v c V l) }

/-- The second-projection maps of fibre charts are compatible with a chart arrow over
the fibre product. -/
private theorem inverseImageRanFiberChartMap_snd {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    {B B' : InducedCategory
      (AlgebraicSpaceEtaleObject
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace (inverseImageRanFiberProductAlgSpace c V)).toSchPseudofunctor =>
        A.object)}
    (l : B ⟶ B') :
    EtaleSiteHom.φ (inverseImageRanFiberChartMap c V l).hom ≫
        inverseImageRanFiberSndMap c V B' =
      inverseImageRanFiberSndMap c V B ≫ EtaleSiteHom.φ (𝟙 V : V ⟶ V).hom := by
  apply ObjectProperty.hom_ext
  have h1 : (inverseImageRanFiberSndMap c V B).hom =
      homOfStrongTrans B.object.v ≫
        pullback.snd c.hom (homOfStrongTrans V.object.v) := rfl
  have h2 : (inverseImageRanFiberSndMap c V B').hom =
      homOfStrongTrans B'.object.v ≫
        pullback.snd c.hom (homOfStrongTrans V.object.v) := rfl
  have hid : EtaleSiteHom.φ (𝟙 V : V ⟶ V).hom = 𝟙 V.object.V := rfl
  rw [hid, Category.comp_id, inverseImageRanAlgSpaceCompHom, h1, h2]
  change (EtaleSiteHom.φ l.hom).hom ≫ homOfStrongTrans B'.object.v ≫ _ = _
  rw [← Category.assoc, etaleSiteHom_φ_hom_comp l.hom]

/-- At each chart of `X₂`, sections of the pointwise diagram are a `u`-small type:
they inject into the product of values of `G` on a `u`-small cover-dense family of
charts of the fibre product `X₁ ×_{X₂} V`. `AddCommGrpCat.{u}` then has the limit. -/
private theorem inverseImageExactRan_pointwise (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) :
    ∀ G : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) AddCommGrpCat.{u},
      (inverseImageSquareCategory X₁ X₂ c).2.2.op.HasPointwiseRightKanExtension
        ((inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙
          (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u}).obj G) := by
  intro G Y
  let V := Y.unop
  let P := inverseImageRanFiberProductAlgSpace c V
  obtain ⟨ι, A, _hcov⟩ := schemeObjectSite_exists_small_coverDense_family P
  unfold Functor.HasPointwiseRightKanExtensionAt
  rw [AddCommGrpCat.hasLimit_iff_small_sections]
  let L := (inverseImageSquareCategory X₁ X₂ c).2.2.op
  let F := (inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙
    (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
      AddCommGrpCat.{u}).obj G
  let square : ι → (inverseImageSquareCategory X₁ X₂ c).1 := fun i =>
    inverseImageSquareMk c (inverseImageRanFiberChart c V (A i)) V
      (inverseImageRanFiberSndMap c V (A i))
      (inverseImageRanFiberSndMap_over c V (A i))
  let hsnd : ∀ i, (inverseImageSquareCategory X₁ X₂ c).2.2.obj (square i) = V :=
    fun i => inverseImageSquareMk_snd c (inverseImageRanFiberChart c V (A i)) V
      (inverseImageRanFiberSndMap c V (A i))
      (inverseImageRanFiberSndMap_over c V (A i))
  let arrow : ι → StructuredArrow Y L := fun i =>
    StructuredArrow.mk (Y := Opposite.op (square i))
      (eqToHom (congrArg Opposite.op (hsnd i)).symm)
  have hinj : Function.Injective
      (fun s : ((StructuredArrow.proj Y L ⋙ F) ⋙ forget AddCommGrpCat.{u}).sections =>
        fun i => s.val (arrow i)) := by
    intro s t hst
    rw [Functor.sections_ext_iff]
    intro j
    let D := j.right.unop
    let α : (inverseImageSquareCategory X₁ X₂ c).2.2.obj D ⟶ V := j.hom.unop
    let Q := inverseImageRanOverFiberChart c α
    haveI := inverseImageRanComapIsStableUnderBaseChange (X := P)
    haveI := inverseImageRanComapHasPullbacks (X := P)
    haveI := etalePrecoverage_stableComposition (ofAlgSpace P).toSchPseudofunctor
    haveI := etalePrecoverage_hasIsos (ofAlgSpace P).toSchPseudofunctor
    have hT' : Sieve.coverByImage (inducedFunctor A) Q ∈
        ((etalePrecoverage (ofAlgSpace P).toSchPseudofunctor).comap
          (inducedFunctor (fun A : SchemeChartEtaleObjectData
            (ofAlgSpace P).toSchPseudofunctor => A.object))).toGrothendieck Q :=
      _hcov.is_cover Q
    obtain ⟨R0, hR0, hR0le⟩ :=
      Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hT'
    have hR0pts : ∀ x : Points Q.object.V.obj,
        ∃ (W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace P).toSchPseudofunctor)
            (fun A : SchemeChartEtaleObjectData (ofAlgSpace P).toSchPseudofunctor =>
              A.object)) (f : W ⟶ Q),
          R0 f ∧ ∃ y : Points W.object.V.obj,
            Points.map (EtaleSiteHom.φ f.hom).hom y = x := by
      have h := hR0
      rw [Precoverage.mem_comap_iff] at h
      dsimp only [etalePrecoverage, chartEtalePrecoverage] at h
      obtain ⟨-, hpts⟩ := h
      intro x
      obtain ⟨W0, fi, hfi, y, hy⟩ := hpts x
      rw [Presieve.map_iff] at hfi
      obtain ⟨W, hW, f, hf, heq⟩ := hfi
      subst hW
      simp only [eqToHom_refl, Category.id_comp] at heq
      subst heq
      exact ⟨W, f, hf, y, hy⟩
    let R1 : Presieve ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D) :=
      Presieve.ofArrows
        (fun i : Σ' (W : InducedCategory
            (AlgebraicSpaceEtaleObject (ofAlgSpace P).toSchPseudofunctor)
            (fun A : SchemeChartEtaleObjectData (ofAlgSpace P).toSchPseudofunctor =>
              A.object)) (f : W ⟶ Q), R0 f =>
          inverseImageRanFiberChart c V i.1)
        (fun i : Σ' (W : InducedCategory
            (AlgebraicSpaceEtaleObject (ofAlgSpace P).toSchPseudofunctor)
            (fun A : SchemeChartEtaleObjectData (ofAlgSpace P).toSchPseudofunctor =>
              A.object)) (f : W ⟶ Q), R0 f =>
          inverseImageRanCoverToSource c α i.2.1)
    have hR1 : R1 ∈ ((etalePrecoverage (ofAlgSpace X₁).toSchPseudofunctor).comap
        (inducedFunctor (fun A : SchemeChartEtaleObjectData
          (ofAlgSpace X₁).toSchPseudofunctor => A.object))).coverings
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D) := by
      rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
      dsimp only [etalePrecoverage, chartEtalePrecoverage]
      refine ⟨fun {W} q _ =>
        etaleSiteHom_isEtale (ofAlgSpace X₁) (algebraicSpace_isDeligneMumford X₁) q,
        fun x => ?_⟩
      obtain ⟨W, f, hf, y, hy⟩ := hR0pts x
      exact ⟨(inverseImageRanFiberChart c V W).object,
        (inverseImageRanCoverToSource c α f).hom,
        Presieve.ofArrows.mk' ⟨W, f, hf⟩ rfl (by simp), y, hy⟩
    have hS : Sieve.generate R1 ∈ schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor
        ((inverseImageSquareCategory X₁ X₂ c).2.1.obj D) :=
      Precoverage.generate_mem_toGrothendieck hR1
    have hsheaf := GrothendieckTopology.HasSheafCompose.isSheaf
      (F := forget AddCommGrpCat.{u}) G.obj G.property
    have hsep := (((isSheaf_iff_isSheaf_of_type _ _).1 hsheaf) _ hS).isSeparatedFor
    have key : ∀ (W : InducedCategory
          (AlgebraicSpaceEtaleObject (ofAlgSpace P).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace P).toSchPseudofunctor =>
            A.object)) (f : W ⟶ Q), R0 f →
        (G.obj ⋙ forget AddCommGrpCat.{u}).map (inverseImageRanCoverToSource c α f).op
            (s.val j) =
          (G.obj ⋙ forget AddCommGrpCat.{u}).map (inverseImageRanCoverToSource c α f).op
            (t.val j) := by
      intro W f hf
      obtain ⟨⟨k, lift, map, _fac⟩⟩ := hR0le W f hf
      let σ := inverseImageSquareHomMkBetween c
        (s := inverseImageRanFiberSndMap c V W)
        (s' := inverseImageRanFiberSndMap c V (A k))
        (h := inverseImageRanFiberSndMap_over c V W)
        (h' := inverseImageRanFiberSndMap_over c V (A k))
        (inverseImageRanFiberChartMap c V lift) (𝟙 V)
        (inverseImageRanFiberChartMap_snd c V lift)
      have hσ := inverseImageSquareHomMkBetween_snd_map c
        (s := inverseImageRanFiberSndMap c V W)
        (s' := inverseImageRanFiberSndMap c V (A k))
        (h := inverseImageRanFiberSndMap_over c V W)
        (h' := inverseImageRanFiberSndMap_over c V (A k))
        (inverseImageRanFiberChartMap c V lift) (𝟙 V)
        (inverseImageRanFiberChartMap_snd c V lift)
      let aW : StructuredArrow Y L :=
        StructuredArrow.mk (Y := Opposite.op (inverseImageSquareMk c
          (inverseImageRanFiberChart c V W) V
          (inverseImageRanFiberSndMap c V W) (inverseImageRanFiberSndMap_over c V W)))
          (eqToHom (congrArg Opposite.op (inverseImageSquareMk_snd c
            (inverseImageRanFiberChart c V W) V (inverseImageRanFiberSndMap c V W)
            (inverseImageRanFiberSndMap_over c V W))).symm)
      have hw : (arrow k).hom ≫ L.map σ.op = aW.hom := by
        change (arrow k).hom ≫ ((inverseImageSquareCategory X₁ X₂ c).2.2.map σ).op = _
        rw [hσ]
        simp only [arrow, aW, StructuredArrow.mk_hom_eq_self, eqToHom_op,
          Category.id_comp, eqToHom_trans]
      let φa : arrow k ⟶ aW := StructuredArrow.homMk σ.op hw
      have hk : s.val (arrow k) = t.val (arrow k) := congrFun hst k
      have hW : s.val aW = t.val aW := by
        rw [← s.property φa, ← t.property φa, hk]
      have hrs := inverseImageRanRestrictToFiberArrow c G (V := V) j f s
      have hrt := inverseImageRanRestrictToFiberArrow c G (V := V) j f t
      refine hrs.trans (Eq.trans ?_ hrt.symm)
      exact congrArg _ hW
    refine hsep.ext (fun {Z} g hg => ?_)
    obtain ⟨Z', h, k, hk, rfl⟩ := hg
    rcases hk with ⟨i⟩
    have key' := key i.1 i.2.1 i.2.2
    rw [op_comp, Functor.map_comp, types_comp_apply, types_comp_apply]
    exact congrArg _ key'
  exact small_of_injective hinj

/-- The pointwise right Kan extension presheaf on the target étale site is a sheaf:
a cover of a target chart pulls back along each square, and sections of `G` glue
on the source. -/
private theorem inverseImageExactRan_sheaf (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂)
    [_hRan : ∀ G : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
        AddCommGrpCat.{u},
      (inverseImageSquareCategory X₁ X₂ c).2.2.op.HasPointwiseRightKanExtension
        ((inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙
          (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u}).obj G)]
    (G : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) AddCommGrpCat.{u}) :
    Presheaf.IsSheaf (schemeObjectSite (ofAlgSpace X₂).toSchPseudofunctor)
      ((inverseImageSquareCategory X₁ X₂ c).2.2.op.pointwiseRightKanExtension
        ((inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙
          (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u}).obj G)) := by
  classical
  let p1 := (inverseImageSquareCategory X₁ X₂ c).2.1
  let p2 := (inverseImageSquareCategory X₁ X₂ c).2.2
  let J2 := schemeObjectSite (ofAlgSpace X₂).toSchPseudofunctor
  let F := p1.op ⋙
    (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
      AddCommGrpCat.{u}).obj G
  let Ps : Set ((inverseImageSquareCategory X₁ X₂ c).1ᵒᵖ ⥤ Type u) :=
    Set.range (fun E : AddCommGrpCat.{u} => F ⋙ coyoneda.obj (Opposite.op E))
  let K := Sheaf.finestTopology Ps
  have hFK : Presheaf.IsSheaf K F := fun E =>
    Sheaf.sheaf_for_finestTopology Ps ⟨E, rfl⟩
  have hcov : ∀ {D : (inverseImageSquareCategory X₁ X₂ c).1} {T : Sieve (p2.obj D)},
      T ∈ J2 (p2.obj D) → T.functorPullback p2 ∈ K D := by
    intro D T hT
    apply Sheaf.mem_finestTopology_of_forall_isSheafFor
    rintro P ⟨E, rfl⟩ Y f
    have hpb : (T.functorPullback p2).pullback f =
        (T.pullback (p2.map f)).functorPullback p2 := by
      ext Z g
      show T.arrows (p2.map (g ≫ f)) ↔ T.arrows (p2.map g ≫ p2.map f)
      rw [Functor.map_comp]
    rw [hpb]
    let ℱ : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) (Type (u + 1)) :=
      ⟨G.obj ⋙ coyoneda.obj (Opposite.op E) ⋙ uliftFunctor.{u + 1},
        (isSheaf_iff_isSheaf_of_type _ _).2
          (Presieve.isSheaf_comp_uliftFunctor _ (G.property E))⟩
    have h := inverseImageRanIsSheafForPullback c Y (J2.pullback_stable (p2.map f) hT) ℱ
    have h' : Presieve.IsSheafFor ((F ⋙ coyoneda.obj (Opposite.op E)) ⋙ uliftFunctor.{u + 1})
        ((T.pullback (p2.map f)).functorPullback p2).arrows := h
    exact Presieve.isSheafFor_comp_uliftFunctor_iff.1 h'
  haveI : p2.IsCocontinuous K J2 := ⟨fun hT => hcov hT⟩
  rw [Presheaf.isSheaf_iff_multifork]
  intro X S
  exact ⟨RanIsSheafOfIsCocontinuous.isLimitMultifork hFK
    (p2.op.pointwiseRightKanExtensionIsPointwiseRightKanExtension F) S⟩

/-- Pointwise right Kan extension of a sheaf on the source étale site along the second
projection of `Sq(c)`, and the sheaf property of that presheaf. Merges the
`ran_pointwise` and `ran_sheaf` drafts of muse-1216-kx2v (assessment #713). Sections at
a target chart inject into a `u`-small product over a small cover-dense family of source
charts, and covers of the target pull back to each square's source, where sections glue. -/
@[blueprint "def.stack_layer.users.obstruction_theory.inverse_image_exact.ran"]
theorem inverseImageExactRan (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) :
    let B := inverseImageSquareCategory X₁ X₂ c
    let p1 := B.2.1
    let p2 := B.2.2
    let S1 := (ofAlgSpace X₁).toSchPseudofunctor
    let S2 := (ofAlgSpace X₂).toSchPseudofunctor
    let J1 := schemeObjectSite S1
    let J2 := schemeObjectSite S2
    let ι1 := sheafToPresheaf J1 AddCommGrpCat.{u}
    (∀ G : Sheaf J1 AddCommGrpCat.{u},
        p2.op.HasPointwiseRightKanExtension (p1.op ⋙ ι1.obj G)) ∧
      (∀ [_hRan : ∀ G : Sheaf J1 AddCommGrpCat.{u},
            p2.op.HasPointwiseRightKanExtension (p1.op ⋙ ι1.obj G)],
          ∀ G : Sheaf J1 AddCommGrpCat.{u},
            Presheaf.IsSheaf J2
              (p2.op.pointwiseRightKanExtension (p1.op ⋙ ι1.obj G))) := by
  refine ⟨inverseImageExactRan_pointwise X₁ X₂ c, ?_⟩
  intro _hRan G
  exact inverseImageExactRan_sheaf X₁ X₂ c G

/-- The pointwise right Kan extension presheaf on the target étale site is a sheaf also for
abelian groups of universe `u + 1`, for use in `canonical_cohomology_pullback.site_data`: a cover
of a target chart pulls back along each square, and sections of `G` glue on the source. -/
theorem inverseImageExactRan_sheaf_uplift (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂)
    [_hRan : ∀ G : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
        AddCommGrpCat.{u + 1},
      (inverseImageSquareCategory X₁ X₂ c).2.2.op.HasPointwiseRightKanExtension
        ((inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙
          (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u + 1}).obj G)]
    (G : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) AddCommGrpCat.{u + 1}) :
    Presheaf.IsSheaf (schemeObjectSite (ofAlgSpace X₂).toSchPseudofunctor)
      ((inverseImageSquareCategory X₁ X₂ c).2.2.op.pointwiseRightKanExtension
        ((inverseImageSquareCategory X₁ X₂ c).2.1.op ⋙
          (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u + 1}).obj G)) := by
  classical
  let p1 := (inverseImageSquareCategory X₁ X₂ c).2.1
  let p2 := (inverseImageSquareCategory X₁ X₂ c).2.2
  let J2 := schemeObjectSite (ofAlgSpace X₂).toSchPseudofunctor
  let F := p1.op ⋙
    (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}).obj G
  let Ps : Set ((inverseImageSquareCategory X₁ X₂ c).1ᵒᵖ ⥤ Type (u + 1)) :=
    Set.range (fun E : AddCommGrpCat.{u + 1} => F ⋙ coyoneda.obj (Opposite.op E))
  let K := Sheaf.finestTopology Ps
  have hFK : Presheaf.IsSheaf K F := fun E =>
    Sheaf.sheaf_for_finestTopology Ps ⟨E, rfl⟩
  have hcov : ∀ {D : (inverseImageSquareCategory X₁ X₂ c).1} {T : Sieve (p2.obj D)},
      T ∈ J2 (p2.obj D) → T.functorPullback p2 ∈ K D := by
    intro D T hT
    apply Sheaf.mem_finestTopology_of_forall_isSheafFor
    rintro P ⟨E, rfl⟩ Y f
    have hpb : (T.functorPullback p2).pullback f =
        (T.pullback (p2.map f)).functorPullback p2 := by
      ext Z g
      show T.arrows (p2.map (g ≫ f)) ↔ T.arrows (p2.map g ≫ p2.map f)
      rw [Functor.map_comp]
    rw [hpb]
    let ℱ : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) (Type (u + 1)) :=
      ⟨G.obj ⋙ coyoneda.obj (Opposite.op E),
        Presheaf.isSheaf_comp_of_isSheaf _ _ _ G.property⟩
    have h := inverseImageRanIsSheafForPullback c Y (J2.pullback_stable (p2.map f) hT) ℱ
    have h' : Presieve.IsSheafFor (F ⋙ coyoneda.obj (Opposite.op E))
        ((T.pullback (p2.map f)).functorPullback p2).arrows := h
    exact h'
  haveI : p2.IsCocontinuous K J2 := ⟨fun hT => hcov hT⟩
  rw [Presheaf.isSheaf_iff_multifork]
  intro X S
  exact ⟨RanIsSheafOfIsCocontinuous.isLimitMultifork hFK
    (p2.op.pointwiseRightKanExtensionIsPointwiseRightKanExtension F) S⟩

end HodgeAtoms.Stack
