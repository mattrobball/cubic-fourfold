module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_arrow
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_object_site_pushforward
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_pullback_covering
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The morphism of schemes induced by the chosen section pair over the target chart. -/
@[no_expose] def relativeChartMap {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (p : ((sectionPairFunctor f hY hX).obj W.object).obj.obj (op V.object)) :
    V.U ⟶ W.U :=
  AlgSpace.ofScheme.preimage (V.chart.inv ≫ p.1 ≫ W.chart.hom)

/-- The functor of points of `relativeChartMap` is the composite of the two chart
isomorphisms and the underlying algebraic-space morphism of the section pair. -/
theorem relativeChartMap_yonedaMap {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (p : ((sectionPairFunctor f hY hX).obj W.object).obj.obj (op V.object)) :
    yoneda.map (relativeChartMap f hX hY V W p) =
      (V.chart.inv.hom : yoneda.obj V.U ⟶ V.object.V.obj) ≫ p.1.hom ≫
        (W.chart.hom.hom : W.object.V.obj ⟶ yoneda.obj W.U) := by
  show yoneda.map (AlgSpace.ofScheme.preimage (V.chart.inv ≫ p.1 ≫ W.chart.hom)) = _
  rw [← AlgSpace.ofScheme_map_hom, Functor.map_preimage]
  rfl

set_option maxHeartbeats 800000 in
/-- Postcomposition with an étale object `(V, v)` takes scheme-charted étale objects of the
stack of the algebraic space `V` to étale objects of `X`. On a morphism of étale objects it
keeps the underlying map of algebraic spaces and sends each compatibility isomorphism to its
image under the component of `v`. -/
def relativeChartSiteFunctor {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object) ⥤
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor where
  obj := relativeChartSiteObject V
  map g :=
    EtaleSiteHom.ofComponents g.hom.φ
      (fun T x => (V.v.app ⟨T⟩).toFunctor.mapIso (g.hom.α T x))
      (private_decl% (relativeChartSiteArrow_naturality V g))
  map_id T := by
    refine EtaleSiteHom.ext_α rfl (fun S x => heq_of_eq ?_)
    have hα_of : ∀ {Y : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
        {A B : AlgebraicSpaceEtaleObject Y P} (k : EtaleSiteHom A B)
        (S : Scheme.{u}ᵒᵖ) (y : A.V.obj.obj S),
        (k.α S y).hom = (k.iso.hom.as.app ⟨S⟩).toNatTrans.app (ULift.up (Discrete.mk y)) :=
      fun k S y =>
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk y)))
          (Pseudofunctor.StrongTrans.isoApp_hom k.iso ⟨S⟩)
    let x' : T.object.V.obj.obj S := x
    let idT : EtaleSiteHom T.object T.object := 𝟙 T.object
    exact (hα_of (EtaleSiteHom.ofComponents
        (U := relativeChartSiteObject V T) (V := relativeChartSiteObject V T)
        idT.φ
        (fun S x => (V.v.app ⟨S⟩).toFunctor.mapIso (idT.α S x))
        (private_decl% (relativeChartSiteArrow_naturality V (𝟙 T)))) S x').trans <|
      (congrArg ((V.v.app ⟨S⟩).toFunctor.map) (hα_of idT S x')).trans <|
        (CategoryTheory.Functor.map_id _ _).trans
          (hα_of (𝟙 (relativeChartSiteObject V T)) S x').symm
  map_comp {T₁ T₂ T₃} g h := by
    refine EtaleSiteHom.ext_α rfl (fun S x => heq_of_eq ?_)
    have hα_of : ∀ {Y : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
        {A B : AlgebraicSpaceEtaleObject Y P} (k : EtaleSiteHom A B)
        (S : Scheme.{u}ᵒᵖ) (y : A.V.obj.obj S),
        (k.α S y).hom = (k.iso.hom.as.app ⟨S⟩).toNatTrans.app (ULift.up (Discrete.mk y)) :=
      fun k S y =>
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk y)))
          (Pseudofunctor.StrongTrans.isoApp_hom k.iso ⟨S⟩)
    let x' : T₁.object.V.obj.obj S := x
    let mg : relativeChartSiteObject V T₁ ⟶ relativeChartSiteObject V T₂ :=
      EtaleSiteHom.ofComponents g.hom.φ
        (fun S x => (V.v.app ⟨S⟩).toFunctor.mapIso (g.hom.α S x))
        (private_decl% (relativeChartSiteArrow_naturality V g))
    let mh : relativeChartSiteObject V T₂ ⟶ relativeChartSiteObject V T₃ :=
      EtaleSiteHom.ofComponents h.hom.φ
        (fun S x => (V.v.app ⟨S⟩).toFunctor.mapIso (h.hom.α S x))
        (private_decl% (relativeChartSiteArrow_naturality V h))
    let gh : EtaleSiteHom T₁.object T₃.object := g.hom ≫ h.hom
    let mgh : relativeChartSiteObject V T₁ ⟶ relativeChartSiteObject V T₃ :=
      EtaleSiteHom.ofComponents gh.φ
        (fun S x => (V.v.app ⟨S⟩).toFunctor.mapIso (gh.α S x))
        (private_decl% (relativeChartSiteArrow_naturality V (g ≫ h)))
    exact (hα_of mgh S x').trans <|
      (congrArg ((V.v.app ⟨S⟩).toFunctor.map) (hα_of gh S x')).trans <|
        (CategoryTheory.Functor.map_comp _ _ _).trans <|
          (congrArg₂ (· ≫ ·)
            (hα_of mg S x').symm
            (hα_of mh S ((EtaleSiteHom.φ g.hom).hom.app S x')).symm).trans
            (hα_of (mg ≫ mh) S x').symm

/-! The two covering conditions for the image of a one-hypercover are kept as separate
lemmas: level zero controls the covering family, and level one controls its pairwise
intersections. -/

/-- In the scheme-object site over the chart, the level-one sieve of a one-hypercover
contains an étale covering family: for a compatible pair of arrows in that site into two
level-zero objects, there is a presieve on the source whose image in the small étale site
of the chart's algebraic space is an étale covering presieve, and every arrow of the
presieve factors through a level-one object compatibly with the pair. -/
@[blueprint "relative_chart_site_sieve_one_family"]
private theorem schemeObjectSite_sieveOne_family {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)}
    (E : (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor).OneHypercover T)
    (i₁ i₂ : E.I₀)
    {B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)}
    (q₁ : B ⟶ E.X i₁) (q₂ : B ⟶ E.X i₂)
    (w : q₁ ≫ E.f i₁ = q₂ ≫ E.f i₂) :
    ∃ (Q : Presieve B),
      Presieve.map (inducedFunctor
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)) Q ∈
        etalePrecoverage (ofAlgSpace V.V).toSchPseudofunctor
          ((inducedFunctor
            (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)).obj B) ∧
      ∀ ⦃Z : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)⦄
        (a : Z ⟶ B), Q a →
        ∃ (j : E.I₁ i₁ i₂) (t : Z ⟶ E.Y j),
          a ≫ q₁ = t ≫ E.p₁ j ∧ a ≫ q₂ = t ≫ E.p₂ j := by
  let A := (ofAlgSpace V.V).toSchPseudofunctor
  let F := inducedFunctor (fun Q : SchemeChartEtaleObjectData A => Q.object)
  let S := E.toPreOneHypercover.sieve₁ q₁ q₂
  -- Push the covering sieve forward, then refine its covering presieve by scheme charts.
  have hS : S.functorPushforward F ∈ etaleTopology A (F.obj B) :=
    schemeObjectSite_pushforward V.V (E.mem₁ i₁ i₂ q₁ q₂ w)
  have hI₁ := etalePrecoverage_hasIsos A
  have hI₂ := etalePrecoverage_stableBaseChange A
  have hI₃ := etalePrecoverage_stableComposition A
  have hI₄ := etalePrecoverage_hasPullbacks A
  rw [etaleTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨R, hR, hRS⟩ := hS
  obtain ⟨Q, hQ, hQR⟩ := schemeChart_pullbackCovering A hR
  refine ⟨Q, hQ, ?_⟩
  intro Z a ha
  have hmem : (S.functorPushforward F) (F.map a) := by
    have hle : Sieve.generate R ≤ S.functorPushforward F := by
      rw [Sieve.generate_le_iff]
      exact hRS
    exact hle (F.map a) (hQR Z.object a.hom (Presieve.map.of ha))
  obtain ⟨Y, f, g, hf, hg⟩ := hmem
  have he : a = InducedCategory.homMk g ≫ f := by
    apply InducedCategory.hom_ext
    exact hg
  rw [he]
  exact S.downward_closed hf _

/-- A compatible pair of arrows in the stack site into the images of two level-zero objects
is represented, after an étale cover, by a scheme-charted object over the chart: there is a
scheme-charted object with a compatible pair of arrows into those level-zero objects and an
étale, points-surjective arrow from its image under postcomposition to the target, lying
over the pair of arrows. -/
@[blueprint "relative_chart_scheme_lift"]
private theorem relativeChartSiteFunctor_schemeLift {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)}
    (E : (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor).OneHypercover T)
    (i₁ i₂ : E.I₀) {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p₁ : W ⟶ (relativeChartSiteFunctor V).obj (E.X i₁))
    (p₂ : W ⟶ (relativeChartSiteFunctor V).obj (E.X i₂))
    (w : p₁ ≫ (relativeChartSiteFunctor V).map (E.f i₁) =
      p₂ ≫ (relativeChartSiteFunctor V).map (E.f i₂)) :
    ∃ (B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object))
      (q₁ : B ⟶ E.X i₁) (q₂ : B ⟶ E.X i₂),
      q₁ ≫ E.f i₁ = q₂ ≫ E.f i₂ ∧
      ∃ (s : (relativeChartSiteFunctor V).obj B ⟶ W),
        IsEtaleSpaceHom (EtaleSiteHom.φ s) ∧
        (∀ x : Points W.V.obj, ∃ y : Points ((relativeChartSiteFunctor V).obj B).V.obj,
          Points.map (EtaleSiteHom.φ s).hom y = x) ∧
        s ≫ p₁ = (relativeChartSiteFunctor V).map q₁ ∧
        s ≫ p₂ = (relativeChartSiteFunctor V).map q₂ := by
  have hw : (EtaleSiteHom.φ p₁) ≫ (E.f i₁).hom.φ =
      (EtaleSiteHom.φ p₂) ≫ (E.f i₂).hom.φ :=
    congrArg EtaleSiteHom.φ w
  have hcover : ∃ (U : Scheme.{u}) (s : AlgSpace.ofScheme.obj U ⟶ W.V),
      IsEtaleSpaceHom s ∧ Function.Surjective (Points.map s.hom) := by
    obtain ⟨U, a, ha⟩ := W.V.property.exists_etaleAtlas
    let s : AlgSpace.ofScheme.obj U ⟶ W.V := ObjectProperty.homMk a
    refine ⟨U, s, isEtaleSpaceHom_of_etaleAtlas s ha, ?_⟩
    exact points_map_comp_etaleAtlas_surjective
      (𝟙 (yoneda.obj U)) (by
        refine ⟨⟨U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
        simpa using (inferInstance : Surjective (𝟙 U))) a ha
  obtain ⟨U, s, hs, hsurj⟩ := hcover
  have hp : IsEtaleSpaceHom (EtaleSiteHom.φ p₁) :=
    isEtaleSpaceHom_of_stackMaps_repEtale _ _ _ (EtaleSiteHom.iso p₁) W.isEtale
      ((relativeChartSiteFunctor V).obj (E.X i₁)).isEtale
  -- Use the first leg to make the atlas a chart over V, then lift the second leg.
  let b : AlgSpace.ofScheme.obj U ⟶ (E.X i₁).object.V := s ≫ EtaleSiteHom.φ p₁
  let A := (ofAlgSpace V.V).toSchPseudofunctor
  let C : AlgebraicSpaceEtaleObject A :=
    { V := AlgSpace.ofScheme.obj U
      v := (HodgeAtoms.Stack.ofPresheafHom b.hom).vcomp (E.X i₁).object.v
      isEtale := compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff b).1 (isEtaleSpaceHom_comp _ _ hs hp)) (E.X i₁).object.isEtale }
  let B : InducedCategory (AlgebraicSpaceEtaleObject A)
      (fun Q : SchemeChartEtaleObjectData A => Q.object) :=
    (⟨C, U, Iso.refl _⟩ : SchemeChartEtaleObjectData A)
  let q₁ : B ⟶ E.X i₁ := InducedCategory.homMk (⟨b, Iso.refl _⟩ : EtaleSiteHom C (E.X i₁).object)
  obtain ⟨g, hg, hgf⟩ := etaleSite_overLift (q₁.hom ≫ (E.f i₁).hom) (E.f i₂).hom
    (s ≫ EtaleSiteHom.φ p₂) (by
      show (s ≫ EtaleSiteHom.φ p₂) ≫ (E.f i₂).hom.φ =
        (s ≫ EtaleSiteHom.φ p₁) ≫ (E.f i₁).hom.φ
      erw [Category.assoc, Category.assoc, hw])
  let q₂ : B ⟶ E.X i₂ := InducedCategory.homMk g
  have hq : q₁ ≫ E.f i₁ = q₂ ≫ E.f i₂ := InducedCategory.hom_ext hgf.symm
  let F := relativeChartSiteFunctor V
  obtain ⟨t, ht, ht₁⟩ := etaleSite_overLift (F.map q₁) p₁ s rfl
  refine ⟨B, q₁, q₂, hq, t, ?_, ?_, ht₁, ?_⟩
  · rw [ht]
    exact hs
  · rw [ht]
    exact hsurj
  · have hcomp : (t ≫ p₂) ≫ F.map (E.f i₂) = F.map q₂ ≫ F.map (E.f i₂) := by
      rw [Category.assoc, ← w, ← Category.assoc, ht₁, ← Functor.map_comp, hq, Functor.map_comp]
    have hφ : EtaleSiteHom.φ (t ≫ p₂) = EtaleSiteHom.φ (F.map q₂) := by
      show EtaleSiteHom.φ t ≫ EtaleSiteHom.φ p₂ = EtaleSiteHom.φ g
      exact (congrArg (· ≫ EtaleSiteHom.φ p₂) ht).trans hg.symm
    -- Once the underlying maps agree, the common final component is an isomorphism
    -- and cancels pointwise.
    have cancel : ∀ {D G H : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (a b : D ⟶ G) (c : G ⟶ H), EtaleSiteHom.φ a = EtaleSiteHom.φ b →
        a ≫ c = b ≫ c → a = b := by
      rintro D G H ⟨φ, α⟩ ⟨ψ, β⟩ c h e
      change φ = ψ at h
      subst ψ
      refine EtaleSiteHom.ext_α rfl (fun S x => heq_of_eq ?_)
      have congr : ∀ {f g : D ⟶ H}, f = g →
          HEq (EtaleSiteHom.α f S x) (EtaleSiteHom.α g S x) := by
        rintro f _ rfl
        rfl
      have hhe := congr e
      have he := eq_of_heq hhe
      have hi := (etaleSiteHom_α_comp (⟨φ, α⟩ : EtaleSiteHom D G) c S x).symm.trans
        (he.trans (etaleSiteHom_α_comp (⟨φ, β⟩ : EtaleSiteHom D G) c S x))
      exact (cancel_mono (EtaleSiteHom.α c S (φ.hom.app S x)).hom).mp
        (congrArg Iso.hom hi)
    exact cancel _ _ _ hφ hcomp

/-- Postcomposition with a chart takes the level-zero covering sieve of a one-hypercover in the
scheme-object site to a covering sieve in the stack étale topology. -/
@[blueprint "stack_relative_differential_etale_chart_slice_level_zero"]
private theorem relativeChartSiteFunctor_preserves_sieve₀ {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)}
    (E : (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor).OneHypercover T) :
    (E.toPreOneHypercover.map (relativeChartSiteFunctor V)).sieve₀ ∈
      etaleTopology X.toSchPseudofunctor ((relativeChartSiteFunctor V).obj T) := by
  let A := (ofAlgSpace V.V).toSchPseudofunctor
  let F := relativeChartSiteFunctor V
  let F₀ := inducedFunctor (fun Q : SchemeChartEtaleObjectData A => Q.object)
  -- The level-zero covering sieve pushes forward to a covering sieve of the étale topology of
  -- the algebraic space V.V, and contains an étale covering presieve, which refines to a
  -- presieve of scheme-chart arrows.
  have hH : E.toPreOneHypercover.sieve₀.functorPushforward F₀ ∈ etaleTopology A (F₀.obj T) :=
    schemeObjectSite_pushforward V.V E.mem₀
  have hI₁ := etalePrecoverage_hasIsos A
  have hI₂ := etalePrecoverage_stableBaseChange A
  have hI₃ := etalePrecoverage_stableComposition A
  have hI₄ := etalePrecoverage_hasPullbacks A
  rw [etaleTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hH
  obtain ⟨R, hR, hRS⟩ := hH
  -- R : an étale covering presieve of F₀.obj T = T.object, contained in the pushforward sieve.
  obtain ⟨Q, hQ, hQS⟩ := schemeChart_pullbackCovering A hR
  -- hQ : Q.map F₀ ∈ etalePrecoverage A (T.object); hQS : Q.map F₀ ≤ (Sieve.generate R).arrows
  have hQmem : ∀ ⦃B : InducedCategory (AlgebraicSpaceEtaleObject A)
      (fun Q' : SchemeChartEtaleObjectData A => Q'.object)⦄ (h₀ : B ⟶ T), Q h₀ →
      (Q.map F₀) h₀.hom := by
    intro B h₀ hQ₀
    exact Presieve.map.of hQ₀
  -- The images under F of the scheme-chart arrows in Q form an étale covering presieve.
  have hPmem : ∀ ⦃B : InducedCategory (AlgebraicSpaceEtaleObject A)
      (fun Q' : SchemeChartEtaleObjectData A => Q'.object)⦄ (h₀ : B ⟶ T), Q h₀ →
      IsEtaleSpaceHom (EtaleSiteHom.φ (F.map h₀)) := by
    intro B h₀ hQ₀
    exact (etalePrecoverage_mem_iff ..).mp hQ |>.1 _ (hQmem h₀ hQ₀)
  have hPsurj : ∀ x : Points (F.obj T).V.obj, ∃ (B : InducedCategory (AlgebraicSpaceEtaleObject A)
        (fun Q' : SchemeChartEtaleObjectData A => Q'.object)) (h₀ : B ⟶ T), Q h₀ ∧
      ∃ y : Points (F.obj B).V.obj, Points.map (EtaleSiteHom.φ (F.map h₀)).hom y = x := by
    intro x
    obtain ⟨W'', k, hk, y, hy⟩ := (etalePrecoverage_mem_iff ..).mp hQ |>.2 x
    cases hk
    rename_i B h₀ hQ₀
    exact ⟨B, h₀, hQ₀, y, hy⟩
  -- Every image arrow factors through the image of a level-zero arrow of E.
  have hIn : ∀ ⦃B : InducedCategory (AlgebraicSpaceEtaleObject A)
      (fun Q' : SchemeChartEtaleObjectData A => Q'.object)⦄ (h₀ : B ⟶ T), Q h₀ →
      ∃ (i : E.I₀) (u : F.obj B ⟶ F.obj (E.X i)), F.map h₀ = u ≫ F.map (E.f i) := by
    intro B h₀ hQ₀
    have h₀gen := hQS B.object h₀.hom (hQmem h₀ hQ₀)
    obtain ⟨Y, u, k, hRk, huk⟩ := h₀gen
    obtain ⟨W', h₁, β, hE₁, hkf⟩ := hRS Y k hRk
    obtain ⟨i, v, hv₁⟩ :=
      (Sieve.mem_ofArrows_iff (Y := fun i : E.I₀ => E.X i) (f := E.f) h₁).mp hE₁
    refine ⟨i, F.map (InducedCategory.homMk (u ≫ β ≫ v.hom)), ?_⟩
    have hw : h₀ = InducedCategory.homMk (u ≫ β ≫ v.hom) ≫ E.f i := by
      apply InducedCategory.hom_ext
      show h₀.hom = (u ≫ β ≫ v.hom) ≫ (E.f i).hom
      rw [← huk, hkf]
      have h₁h : F₀.map h₁ = v.hom ≫ (E.f i).hom := by
        rw [hv₁]
        rfl
      rw [h₁h]
      simp only [Category.assoc]
    rw [hw, Functor.map_comp]
  -- The presieve of F-images of Q covers, and is contained in the level-zero image sieve.
  refine (etaleTopology X.toSchPseudofunctor).superset_covering
    (S := Sieve.generate (Q.map F)) ?_ ?_
  · rw [Sieve.generate_le_iff]
    intro B' h₀ hQ₀
    cases hQ₀
    rename_i B h₀' hQ₀'
    obtain ⟨i, u, hu⟩ := hIn h₀' hQ₀'
    exact (Sieve.mem_ofArrows_iff (Y := fun i : E.I₀ => F.obj (E.X i))
      (f := fun i : E.I₀ => F.map (E.f i)) (F.map h₀')).mpr ⟨i, u, hu⟩
  · refine Precoverage.generate_mem_toGrothendieck ?_
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · intro W' g hg
      cases hg
      rename_i B h₀ hQ₀
      exact hPmem h₀ hQ₀
    · intro x
      obtain ⟨B, h₀, hQ₀, y, hy⟩ := hPsurj x
      exact ⟨F.obj B, F.map h₀, Presieve.map.of hQ₀, y, hy⟩


/-- Postcomposition with a chart takes the level-one intersection sieve of a one-hypercover in
the scheme-object site to a covering sieve in the stack étale topology. -/
@[blueprint "stack_relative_differential_etale_chart_slice_level_one"]
private theorem relativeChartSiteFunctor_preserves_sieve₁ {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)}
    (E : (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor).OneHypercover T)
    (i₁ i₂ : E.I₀) {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p₁ : W ⟶ (relativeChartSiteFunctor V).obj (E.X i₁))
    (p₂ : W ⟶ (relativeChartSiteFunctor V).obj (E.X i₂))
    (w : p₁ ≫ (relativeChartSiteFunctor V).map (E.f i₁) =
      p₂ ≫ (relativeChartSiteFunctor V).map (E.f i₂)) :
    (E.toPreOneHypercover.map (relativeChartSiteFunctor V)).sieve₁ p₁ p₂ ∈
      etaleTopology X.toSchPseudofunctor W := by
  obtain ⟨B, q₁, q₂, wq, s, hsEt, hsSurj, hs₁, hs₂⟩ :=
    relativeChartSiteFunctor_schemeLift V E i₁ i₂ p₁ p₂ w
  obtain ⟨Q, hQcover, hQfac⟩ := schemeObjectSite_sieveOne_family V E i₁ i₂ q₁ q₂ wq
  have hQet : ∀ ⦃Z' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)⦄
      (a : Z' ⟶ B), Q a →
      IsEtaleSpaceHom (EtaleSiteHom.φ ((relativeChartSiteFunctor V).map a)) := by
    intro Z' a ha
    exact (etalePrecoverage_mem_iff _).mp hQcover |>.1 _ (Presieve.map.of ha)
  have hid : ∀ U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      IsEtaleSpaceHom (EtaleSiteHom.φ (𝟙 U)) := fun U =>
    (etalePrecoverage_mem_iff _).mp
      ((etalePrecoverage_hasIsos X.toSchPseudofunctor).mem_coverings_of_isIso (𝟙 U)) |>.1 _
        (by simp)
  let R : Presieve W := fun {Z} g => ∃ (Z' : InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object))
      (a : Z' ⟶ B) (e : Z ⟶ (relativeChartSiteFunctor V).obj Z'), Q a ∧
      IsEtaleSpaceHom (EtaleSiteHom.φ e) ∧ g = e ≫ (relativeChartSiteFunctor V).map a ≫ s
  have hRcover : R ∈ etalePrecoverage X.toSchPseudofunctor W := by
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · intro Z g hg
      obtain ⟨Z', a, e, ha, heEt, rfl⟩ := hg
      exact isEtaleSpaceHom_comp _ _ heEt (isEtaleSpaceHom_comp _ _ (hQet a ha) hsEt)
    · intro x
      obtain ⟨y, hy⟩ := hsSurj x
      obtain ⟨Z0, f0, hf0, y0, hy0⟩ := (etalePrecoverage_mem_iff _).mp hQcover |>.2 y
      cases hf0
      rename_i Z' a ha
      refine ⟨(relativeChartSiteFunctor V).obj Z',
        𝟙 _ ≫ (relativeChartSiteFunctor V).map a ≫ s,
        ⟨Z', a, 𝟙 _, ha, hid _, rfl⟩, y0, ?_⟩
      simp only [Category.id_comp]
      refine (pointsMap_comp _ _ y0).trans ?_
      exact (congrArg (Points.map (EtaleSiteHom.φ s).hom) hy0).trans hy
  refine (etaleTopology X.toSchPseudofunctor).superset_covering (S := Sieve.generate R) ?_ ?_
  · rw [Sieve.generate_le_iff]
    intro Z g hg
    obtain ⟨Z', a, e, ha, _, rfl⟩ := hg
    obtain ⟨j, t, ht₁, ht₂⟩ := hQfac a ha
    refine ⟨j, e ≫ (relativeChartSiteFunctor V).map t, ?_, ?_⟩
    · calc (e ≫ (relativeChartSiteFunctor V).map a ≫ s) ≫ p₁
          = e ≫ (relativeChartSiteFunctor V).map a ≫ s ≫ p₁ := by
            rw [Category.assoc, Category.assoc]
        _ = e ≫ (relativeChartSiteFunctor V).map a ≫ (relativeChartSiteFunctor V).map q₁ := by
            rw [hs₁]
        _ = e ≫ (relativeChartSiteFunctor V).map (a ≫ q₁) := by rw [← Functor.map_comp]
        _ = e ≫ (relativeChartSiteFunctor V).map (t ≫ E.p₁ j) := by rw [ht₁]
        _ = (e ≫ (relativeChartSiteFunctor V).map t) ≫ (relativeChartSiteFunctor V).map (E.p₁ j) := by
            rw [Functor.map_comp, ← Category.assoc]
    · calc (e ≫ (relativeChartSiteFunctor V).map a ≫ s) ≫ p₂
          = e ≫ (relativeChartSiteFunctor V).map a ≫ s ≫ p₂ := by
            rw [Category.assoc, Category.assoc]
        _ = e ≫ (relativeChartSiteFunctor V).map a ≫ (relativeChartSiteFunctor V).map q₂ := by
            rw [hs₂]
        _ = e ≫ (relativeChartSiteFunctor V).map (a ≫ q₂) := by rw [← Functor.map_comp]
        _ = e ≫ (relativeChartSiteFunctor V).map (t ≫ E.p₂ j) := by rw [ht₂]
        _ = (e ≫ (relativeChartSiteFunctor V).map t) ≫ (relativeChartSiteFunctor V).map (E.p₂ j) := by
            rw [Functor.map_comp, ← Category.assoc]
  · exact Precoverage.generate_mem_toGrothendieck hRcover

/-- The map from the chart's small étale site to the stack's site is continuous. -/
@[blueprint "stack_relative_differential_etale_chart_slice"]
theorem relativeChartSiteFunctor_continuous {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (relativeChartSiteFunctor V).IsContinuous
      (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) := by
  letI : Functor.PreservesOneHypercovers (relativeChartSiteFunctor V)
      (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) := by
    intro T E
    exact {
      mem₀ := relativeChartSiteFunctor_preserves_sieve₀ V E
      mem₁ := relativeChartSiteFunctor_preserves_sieve₁ V E
    }
  exact Functor.isContinuous_of_preservesOneHypercovers
    (relativeChartSiteFunctor V)
    (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
    (etaleTopology X.toSchPseudofunctor)


/-- Restriction of a stack module to the small étale site of a chart, in its scheme-object
presentation, with the scalars identified using the structure-sheaf unit. -/
def relativeChartRestriction {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩ := by
  letI := relativeChartSiteFunctor_continuous V
  let F := relativeChartSiteFunctor V
  let η := toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)
  exact SheafOfModules.pushforward (F := F)
    ⟨{ app := fun U => by
         exact (forget₂ CommRingCat RingCat).map (η.app (F.op.obj U))
       naturality := fun U W g => by
         exact (CategoryTheory.Functor.whiskerRight η
           (forget₂ CommRingCat RingCat)).naturality (F.op.map g) }⟩

end HodgeAtoms.Stack
