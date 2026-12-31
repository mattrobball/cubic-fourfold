module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.leftStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.atlasTriangle

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

attribute [local instance] CategoryTheory.uliftCategory

section ArbitrarySource

variable {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
set_option quotPrecheck false in
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
set_option hygiene false in
set_option quotPrecheck false in
local notation "ObjectAug" W:arg => relativeCechEtaleObjectAugmentation hS f hf a W
set_option quotPrecheck false in
local notation "pasteLiftComparison(" g ", " k ", " e ", " ψ ", " w ")" =>
  (e ≪≫ whiskerLeftIso (SpaceMap (g).hom) ψ ≪≫
    (associator (SpaceMap (g).hom) (SpaceMap (k).hom) w).symm ≪≫
    whiskerRightIso
      (show SpaceMap ((g).hom ≫ (k).hom) ≅ SpaceMap (g).hom ≫ SpaceMap (k).hom from
        Pseudofunctor.ofPresheafMapComp (g).hom (k).hom).symm w)

set_option quotPrecheck false in
local notation "SquareProjection" p:arg U:arg =>
  (show (SimplicialSpaceEtaleSite.pullbackObj p U).obj.left ⟶ (U).obj.left from
    ObjectProperty.homMk (pullback.snd ((p).app (U).obj.right).hom (U).obj.hom.hom))

local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "J" => etaleTopology X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "ε" => relativeCotangentAugmentation hS f hf a hX

set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t') Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DA" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
set_option hygiene false in
set_option quotPrecheck false in
local notation "TotalSite" => SimplicialSpaceEtaleSite DA
set_option hygiene false in
set_option quotPrecheck false in
local notation "AugAm" => relativeCechSourceAugmentation_ofModels f' t' Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "ObjectAugAm" W:arg => relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm W
set_option hygiene false in
set_option quotPrecheck false in
local notation "DMTotalSite" => SimplicialSpaceEtaleSite DM
set_option hygiene false in
set_option quotPrecheck false in
local notation "DMTotalTopology" => SimplicialSpaceEtaleSite.topology DM

set_option quotPrecheck false in
local notation "EtaleYoneda" => yoneda ⋙ presheafToSheaf J (Type _)
set_option quotPrecheck false in
local notation "UnprimedLifts" => EtaleYoneda ⋙ (ε).geometric.L
local notation "UnprimedStructure" => structureSheafCommRing X.toSchPseudofunctor

set_option quotPrecheck false in
local notation "LeftGeneratorAm(" π ", " r ", " V ", " U ", " k ")" =>
  (let g := (Ringed (π)).geometric
   let A := (UnprimedLifts).obj (V)
   (g.L.obj A).obj.map (r).op
     ((g.adj.unit.app A).hom.app (op (U))
       ((relativeCechLiftIdentification hS f hf a hX (V)).inv.app (op (U)) (k))))
set_option quotPrecheck false in
local notation "FunctionSection(" V ", " s ")" =>
  ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op (V)) (s))
set_option quotPrecheck false in
local notation "FunctionProbe(" V ", " s ")" =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj (V))
    ((sheafCompose J (forget CommRingCat)).obj UnprimedStructure)).symm
      (yonedaEquiv.symm (FunctionSection(V, s)))
set_option quotPrecheck false in
local notation "PullbackProbe(" g ", " W ", " V ", " z ", " s ")" =>
  (((g).L.map (FunctionProbe(V, s))).hom.app (op (W)) (z))
set_option quotPrecheck false in
local notation "PullbackFunction(" W ", " m ", " s ")" =>
  ((toSheafify DMTotalTopology (SimplicialSpaceEtaleSite.structurePresheaf DM ⋙
    commRingUniverseLift.{0,_})).app (op (W)) (ULift.up (globalFunctionsMap (m).hom (s))))

/-- The ringed comparison between the two composites of the augmentation with
the two diagram-map ringed morphisms from an arbitrary represented source:
both composites identify, on sheafified representables, with the same
twisted lifts, and the structure maps agree on the generators given by those
lifts. The geometric component sends a generator from the first composite to
the corresponding generator from the second whenever the two restricted
twisted pullback lifts agree. -/
theorem relativeCechDoubleCoverAugmentation_ofModels_ringedIso_explicit {π₁ π₂ : DM ⟶ DA}
    (b₁ : U' ⟶ (schemeStack a.U).toSchPseudofunctor) (e₁ : b₁ ≫ a.map ≅ t' ≫ h)
    (v₁ : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π₁
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e₁ (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (b₂ : U' ⟶ (schemeStack a.U).toSchPseudofunctor) (e₂ : b₂ ≫ a.map ≅ t' ≫ h)
    (v₂ : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π₂
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e₂ (Fin (j.unop.len + 1)) ⟨V⟩ x) n W) :
    ∃ e : Sheaf.RingedToposMorphism.Iso ((ε).comp (Ringed π₁)) ((ε).comp (Ringed π₂)),
      ∀ {W : DMTotalSite} {V : Etale} {U₁ : TotalSite}
          {k₁ : relativeCechEtaleLift hS f hf a U₁ V}
          {r₁ : W ⟶ SimplicialSpaceEtaleSite.pullbackObj π₁ U₁}
          {U₂ : TotalSite} {k₂ : relativeCechEtaleLift hS f hf a U₂ V}
          {r₂ : W ⟶ SimplicialSpaceEtaleSite.pullbackObj π₂ U₂},
        restrictTwistedAm f' h' t' Am eAm r₁
            (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b₁ e₁ π₁ v₁ U₁ V k₁) =
          restrictTwistedAm f' h' t' Am eAm r₂
            (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b₂ e₂ π₂ v₂ U₂ V k₂) →
        (e.toGeometricIso.alpha.hom.app ((EtaleYoneda).obj V)).hom.app (op W)
          (LeftGeneratorAm(π₁, r₁, V, U₁, k₁)) = LeftGeneratorAm(π₂, r₂, V, U₂, k₂) := by
  obtain ⟨T, i, hi, hj⟩ := relativeCechTwistedLiftSheavesAm hX f' h' t' Am eAm
  obtain ⟨L1, hl1⟩ := relativeCechSquareTwistedLift_leftIso_ofModels hX hS f hf a f' h h' comm t' Am eAm b₁ e₁ v₁ T i hi hj
  obtain ⟨L2, hl2⟩ := relativeCechSquareTwistedLift_leftIso_ofModels hX hS f hf a f' h h' comm t' Am eAm b₂ e₂ v₂ T i hi hj
  let β : (yoneda ⋙ (presheafToSheaf J (Type (u + 1))) ⋙ ((ε).comp (Ringed π₁)).geometric.L) ≅
      (yoneda ⋙ (presheafToSheaf J (Type (u + 1))) ⋙ ((ε).comp (Ringed π₂)).geometric.L) := L1 ≪≫ L2.symm
  obtain ⟨α, hα⟩ := geometric_of_representables_ofModels hX hS f hf a f' t' Am eAm β
  have halpha : ∀ {W : DMTotalSite} {V : Etale} {U₁ : TotalSite}
      {k₁ : relativeCechEtaleLift hS f hf a U₁ V} {r₁ : W ⟶ SimplicialSpaceEtaleSite.pullbackObj π₁ U₁}
      {U₂ : TotalSite} {k₂ : relativeCechEtaleLift hS f hf a U₂ V}
      {r₂ : W ⟶ SimplicialSpaceEtaleSite.pullbackObj π₂ U₂},
      restrictTwistedAm f' h' t' Am eAm r₁
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b₁ e₁ π₁ v₁ U₁ V k₁) =
        restrictTwistedAm f' h' t' Am eAm r₂
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b₂ e₂ π₂ v₂ U₂ V k₂) →
      (α.alpha.hom.app ((EtaleYoneda).obj V)).hom.app (op W)
        (LeftGeneratorAm(π₁, r₁, V, U₁, k₁)) = LeftGeneratorAm(π₂, r₂, V, U₂, k₂) := by
    intro W V U₁ k₁ r₁ U₂ k₂ r₂ ht
    have hαV : (α.alpha.hom.app ((EtaleYoneda).obj V)).hom.app (op W)
        (LeftGeneratorAm(π₁, r₁, V, U₁, k₁)) =
        (β.hom.app V).hom.app (op W) (LeftGeneratorAm(π₁, r₁, V, U₁, k₁)) :=
      congrArg (fun m => m.hom.app (op W) (LeftGeneratorAm(π₁, r₁, V, U₁, k₁))) (hα V)
    rw [hαV]
    have hL : ∀ {π : DM ⟶ DA} {b : U' ⟶ (schemeStack a.U).toSchPseudofunctor}
        {e : b ≫ a.map ≅ t' ≫ h}
        {v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
          relativeCechSquareSourceHasPointsAt
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
            (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
              comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W}
        {L : (EtaleYoneda ⋙ ((ε).comp (Ringed π)).geometric.L) ≅ T}
        {hl : ∀ (V : Etale) (U : TotalSite) (k : relativeCechEtaleLift hS f hf a U V),
          let ν := ((Ringed π).geometric.adj.homEquiv _ _) (L.hom.app V)
          i V (SimplicialSpaceEtaleSite.pullbackObj π U)
            (ν.hom.app (op U) ((relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k)) =
            relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k}
        {U : TotalSite} {k : relativeCechEtaleLift hS f hf a U V}
        {r : W ⟶ SimplicialSpaceEtaleSite.pullbackObj π U},
        i V W ((L.hom.app V).hom.app (op W) (LeftGeneratorAm(π, r, V, U, k))) =
          restrictTwistedAm f' h' t' Am eAm r
            (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) := by
      intro π b e v L hl U k r
      let g := (Ringed π).geometric
      let A₀ := (UnprimedLifts).obj V
      let x := (relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k
      let x₀ := (g.adj.unit.app A₀).hom.app (op U) x
      let P := SimplicialSpaceEtaleSite.pullbackObj π U
      have hu : ((g.adj.homEquiv A₀ (T.obj V)) (L.hom.app V)).hom.app (op U) x =
          (L.hom.app V).hom.app (op P) x₀ :=
        congrArg (fun (m : A₀ ⟶ g.R.obj (T.obj V)) => m.hom.app (op U) x)
          (g.adj.homEquiv_unit A₀ (T.obj V) (L.hom.app V))
      have hunit : i V P ((L.hom.app V).hom.app (op P) x₀) =
          relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k :=
        (congrArg (i V P) hu.symm).trans (hl V U k)
      have hnat : (L.hom.app V).hom.app (op W) (LeftGeneratorAm(π, r, V, U, k)) =
          (T.obj V).obj.map r.op ((L.hom.app V).hom.app (op P) x₀) :=
        (L.hom.app V).hom.naturality_apply r.op x₀
      exact (congrArg (i V W) hnat).trans ((hi V r _).trans
        (congrArg (fun a => restrictTwistedAm f' h' t' Am eAm r a) hunit))
    have h1 := hL (π := π₁) (b := b₁) (e := e₁) (v := v₁) (L := L1) (hl := hl1) (U := U₁) (k := k₁) (r := r₁)
    have h2 := hL (π := π₂) (b := b₂) (e := e₂) (v := v₂) (L := L2) (hl := hl2) (U := U₂) (k := k₂) (r := r₂)
    have hLL : (L1.hom.app V).hom.app (op W) (LeftGeneratorAm(π₁, r₁, V, U₁, k₁)) =
        (L2.hom.app V).hom.app (op W) (LeftGeneratorAm(π₂, r₂, V, U₂, k₂)) :=
      (i V W).injective ((h1.trans ht).trans h2.symm)
    have hβ : (β.hom.app V).hom.app (op W) (LeftGeneratorAm(π₁, r₁, V, U₁, k₁)) =
        LeftGeneratorAm(π₂, r₂, V, U₂, k₂) := by
      have hcomp : (β.hom.app V).hom.app (op W) (LeftGeneratorAm(π₁, r₁, V, U₁, k₁)) =
          (L2.inv.app V).hom.app (op W) ((L1.hom.app V).hom.app (op W) (LeftGeneratorAm(π₁, r₁, V, U₁, k₁))) := rfl
      rw [hcomp, hLL]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (Iso.hom_inv_id_app L2 V)) (op W)) _
    exact hβ
  refine ⟨⟨α, ?_⟩, fun ht => halpha ht⟩
  let F₁ := (ε).comp (Ringed π₁)
  let F₂ := (ε).comp (Ringed π₂)
  let A := structureSheafCommRing X.toSchPseudofunctor
  let c := (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison α).hom.app A ≫ F₂.structureMap
  have hc : c = F₁.structureMap := by
    apply InducedCategory.hom_ext
    apply NatTrans.ext
    funext W
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    let W₀ := W.unop
    obtain ⟨S, hS₀, hgen⟩ := ringedGenerators_ofModels hX hS f hf a f' h h' comm t' Am eAm b₁ e₁ v₁ W₀ y
    let B := (sheafCompose DMTotalTopology (forget CommRingCat.{u + 1})).obj
      (SimplicialSpaceEtaleSite.structureSheaf DM)
    have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1 B.property).isSeparated S hS₀
    apply hsep.ext
    intro Z j hj
    obtain ⟨U, r, V, k, t, s, hm, hs⟩ := hgen j hj
    obtain ⟨B2, γ2, A2, aat2, s2, ha2, hs2, hcov2⟩ := simplicialSpaceEtaleSite_atlasTriangle (DM) π₂ Z
    obtain ⟨U2, k2, r2, hk2⟩ := relativeCechSquareAtlasGeneration_ofModels hX hS f hf a f' h h' comm t' Am eAm b₂ e₂ v₂
      V B2 _ γ2.hom.right A2 aat2 ha2 s2 hs2 (restrictTwistedAm f' h' t' Am eAm γ2 t)
    refine (c.hom.naturality_apply j.op y).symm.trans
      ((?_ : c.hom.app (op Z) _ = F₁.structureMap.hom.app (op Z) _).trans
        (F₁.structureMap.hom.naturality_apply j.op y))
    rw [← hs]
    have hsep2 := ((isSheaf_iff_isSheaf_of_type _ _).1 B.property).isSeparated _ hcov2
    apply hsep2.ext
    rintro B' g ⟨Y, h₀, g', hg', rfl⟩
    cases hg'
    have ht : restrictTwistedAm f' h' t' Am eAm ((h₀ ≫ γ2) ≫ r)
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b₁ e₁ π₁ v₁ U V k) =
        restrictTwistedAm f' h' t' Am eAm (h₀ ≫ r2)
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b₂ e₂ π₂ v₂ U2 V k2) := by
      rw [twistedRestrictionComp_am f' h' t' Am eAm (h₀ ≫ γ2) r,
        twistedRestrictionComp_am f' h' t' Am eAm h₀ γ2, hm,
        twistedRestrictionComp_am f' h' t' Am eAm h₀ r2, hk2]
    have hcompare : (α.alpha.hom.app ((EtaleYoneda).obj V)).hom.app (op B')
        (LeftGeneratorAm(π₁, (h₀ ≫ γ2) ≫ r, V, U, k)) = LeftGeneratorAm(π₂, h₀ ≫ r2, V, U2, k2) :=
      halpha ht
    refine (c.hom.naturality_apply (h₀ ≫ γ2).op _).symm.trans
      ((?_ : c.hom.app (op B') _ = F₁.structureMap.hom.app (op B') _).trans
        (F₁.structureMap.hom.naturality_apply (h₀ ≫ γ2).op _))
    have hnat := ((((ε).comp (Ringed π₁)).geometric.L.map (FunctionProbe(V, s))).hom.naturality_apply
      (h₀ ≫ γ2).op (LeftGeneratorAm(π₁, r, V, U, k))).symm
    first
      | refine (congrArg (ConcreteCategory.hom (c.hom.app (op B'))) hnat).trans
          ((?_ : c.hom.app (op B') _ = F₁.structureMap.hom.app (op B') _).trans
            (congrArg (ConcreteCategory.hom (F₁.structureMap.hom.app (op B'))) hnat.symm))
      | erw [hnat]
    have hz : (((ε).comp (Ringed π₁)).geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.map (h₀ ≫ γ2).op
          (LeftGeneratorAm(π₁, r, V, U, k)) = LeftGeneratorAm(π₁, (h₀ ≫ γ2) ≫ r, V, U, k) :=
      (CategoryTheory.Functor.map_comp_apply _
        r.op (h₀ ≫ γ2).op _).symm
    first
      | rw [hz]
      | erw [hz]
    change ((ε).comp (Ringed π₂)).structureMap.hom.app (op B')
        (((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison α).hom.app
          UnprimedStructure).hom.app (op B') (PullbackProbe(((ε).comp (Ringed π₁)).geometric, B', V,
            LeftGeneratorAm(π₁, (h₀ ≫ γ2) ≫ r, V, U, k), s))) =
      ((ε).comp (Ringed π₁)).structureMap.hom.app (op B')
        (PullbackProbe(((ε).comp (Ringed π₁)).geometric, B', V,
            LeftGeneratorAm(π₁, (h₀ ≫ γ2) ≫ r, V, U, k), s))
    have hcmp := (relativeCechSquareAugmentation_ringedEvaluation_compare_am hX hS f hf a f' t' Am eAm α B' V
      (LeftGeneratorAm(π₁, (h₀ ≫ γ2) ≫ r, V, U, k)) s).trans
      (congrArg (fun z => PullbackProbe(((ε).comp (Ringed π₂)).geometric, B', V, z, s)) hcompare)
    have hF2 := relativeCechSquareAugmentation_leftStructure_app_ofModels hX hS f hf a f' h h' comm t' Am eAm b₂ e₂ v₂
      U2 B' (h₀ ≫ r2) V k2 s
    have hF1 := relativeCechSquareAugmentation_leftStructure_app_ofModels hX hS f hf a f' h h' comm t' Am eAm b₁ e₁ v₁
      U B' ((h₀ ≫ γ2) ≫ r) V k s
    exact (congrArg (ConcreteCategory.hom (((ε).comp (Ringed π₂)).structureMap.hom.app (op B'))) hcmp).trans
      (hF2.trans ((congrArg (fun φ : B'.obj.left ⟶ V.V => PullbackFunction(B', φ, s))
        (congrArg Sigma.fst ht.symm)).trans hF1.symm))
  exact hc

/-- The ringed comparison between the two composites of the augmentation with
the two diagram-map ringed morphisms from an arbitrary represented source:
both composites identify, on sheafified representables, with the same
twisted lifts, and the structure maps agree on the generators given by those
lifts. -/
theorem relativeCechDoubleCoverAugmentation_ofModels_ringedIso {π₁ π₂ : DM ⟶ DA}
    (b₁ : U' ⟶ (schemeStack a.U).toSchPseudofunctor) (e₁ : b₁ ≫ a.map ≅ t' ≫ h)
    (v₁ : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π₁
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e₁ (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (b₂ : U' ⟶ (schemeStack a.U).toSchPseudofunctor) (e₂ : b₂ ≫ a.map ≅ t' ≫ h)
    (v₂ : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π₂
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e₂ (Fin (j.unop.len + 1)) ⟨V⟩ x) n W) :
    Nonempty (Sheaf.RingedToposMorphism.Iso ((ε).comp (Ringed π₁)) ((ε).comp (Ringed π₂))) := by
  obtain ⟨e, -⟩ := relativeCechDoubleCoverAugmentation_ofModels_ringedIso_explicit hX hS f hf a f' h h' comm t' Am eAm b₁ e₁ v₁ b₂ e₂ v₂
  exact ⟨e⟩

end ArbitrarySource

end HodgeAtoms.Stack
