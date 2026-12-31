module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.pullbackLiftEqualize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.twistedLiftPresheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.atlasTriangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import StacksFrontier.CategoryTheory.Sites.JointlyLocallySurjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sheafPullbackTransposeIsIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_equalizer_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareLocalFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareAtlasTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_section_pair_fibre_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareLiftPasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareTwistedSheaves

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
local notation "DegreeCellAm(" p ", " θ ", " m ", " ρ ")" =>
  (let g := (DM).map (ρ)
   let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm (ρ)).symm h' ≪≫
     associator (SpaceMap g.hom) (AugAm (m)) h'
   pasteLiftComparison(g, (p).app (m), e₁, ((θ) (m)).symm, (Aug (m))))

set_option quotPrecheck false in
local notation "ChartCellAm(" B ", " c ", " g ", " m ")" =>
  (associator (SpaceMap (B).obj.hom.hom) (AugAm (B).obj.right) h' ≪≫
    whiskerLeftIso (SpaceMap (B).obj.hom.hom) (c) ≪≫
    (associator (SpaceMap (B).obj.hom.hom) (SpaceMap (g).hom) (Aug (m))).symm)

set_option quotPrecheck false in
local notation "TwCellAm(" r ", " W ")" =>
  (whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm (r)) h' ≪≫
    associator (SpaceMap (r).hom.left.hom) (ObjectAugAm (W)) h')

set_option quotPrecheck false in
local notation "TwistedSectionsAm" T:arg =>
  (∀ (V : Etale) (W : DMTotalSite), (((T).obj V).obj.obj (op W)) ≃ TwistedLiftAm f' h' t' Am eAm W V)

set_option quotPrecheck false in
local notation "TwistedRestrictionAm" T:arg i:arg =>
  (∀ (V : Etale) {W₁ W₂ : DMTotalSite} (r : W₁ ⟶ W₂)
    (x : ((T).obj V).obj.obj (op W₂)),
    (i) V W₁ (((T).obj V).obj.map r.op x) = restrictTwistedAm f' h' t' Am eAm r ((i) V W₂ x))

set_option quotPrecheck false in
local notation "TwistedPostcompositionAm" T:arg i:arg =>
  (∀ {V₁ V₂ : Etale} (k : V₁ ⟶ V₂) (W : DMTotalSite)
    (x : ((T).obj V₁).obj.obj (op W)),
    let n := W.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((DM).obj n)).toSchPseudofunctor :=
      ⟨W.obj.left, SpaceMap W.obj.hom.hom, (isEtaleSpaceHom_iff _).1 W.property⟩
    let c := associator (SpaceMap W.obj.hom.hom) (AugAm n) h'
    let y := (i) V₁ W x
    let z := (sectionPairPostcomposition (AugAm n ≫ h') k hX
      (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨y.1, y.2.symm ≪≫ c⟩
    (i) V₂ W (((T).map k).hom.app (op W) x) = ⟨z.1, c ≪≫ z.2.symm⟩)
set_option backward.isDefEq.respectTransparency false in
include hX in
/-- Every twisted lift on an arbitrary-model chart `B` whose degree map to a
target atlas chart factors through an étale scheme atlas is the restriction of
the pullback lift of some unprimed étale lift along an arrow into its pullback chart. -/
theorem relativeCechSquareAtlasGeneration_ofModels_degree {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (V : Etale) (B : DMTotalSite) (m : SemiSimplexCategoryᵒᵖ) (ρ : B.obj.right ⟶ m)
    (A : Scheme.{u}) (aat : yoneda.obj A ⟶ ((DA).obj m).obj)
    (ha : EtaleAtlas aat) (j : B.obj.left ⟶ AlgSpace.ofScheme.obj A)
    (hj : j.hom ≫ aat = B.obj.hom.hom ≫ (((DM).map ρ) ≫ (π.app m)).hom)
    (x : TwistedLiftAm f' h' t' Am eAm B V) :
    ∃ (U : TotalSite) (k : relativeCechEtaleLift hS f hf a U V) (r : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U),
      restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) = x ∧
      U.obj.right = m := by
  let Y := (DA).obj m
  let Z := (DM).obj B.obj.right
  let hZ := algebraicSpace_isDeligneMumford Z
  let W : AlgebraicSpaceEtaleObject (ofAlgSpace Z).toSchPseudofunctor :=
      ⟨B.obj.left, SpaceMap B.obj.hom.hom, (isEtaleSpaceHom_iff _).1 B.property⟩
  let θ := relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
  let g := (DM).map ρ ≫ π.app m
  let c := DegreeCellAm(π, θ, m, ρ)
  let d := ChartCellAm(B, c, g, m)
  let hY := algebraicSpace_isDeligneMumford Y
  let atlasHom : AlgSpace.ofScheme.obj A ⟶ Y := ObjectProperty.homMk aat
  have hπ := (isEtaleSpaceHom_iff atlasHom).mp (isEtaleSpaceHom_of_etaleAtlas atlasHom ha)
  let G₀ : (ofAlgSpace Z).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor := SpaceMap g.hom
  obtain ⟨U', s', hs⟩ := etaleSectionPair_fibreChart (Y := ofAlgSpace Y) (Z := ofAlgSpace Z)
    (Aug m) G₀ hX hY hZ V A (SpaceMap aat) hπ
  obtain ⟨φ, hφ, eU, -⟩ := (algebraicSpace_etaleSite_comparison Y).1 U'
  let U : TotalSite := ⟨⟨U'.V, m, φ⟩, hφ⟩
  have h₀ : SpaceMap j.hom ≫ SpaceMap aat ≅ W.v ≫ G₀ :=
    Pseudofunctor.ofPresheafMapCompIsoOfEq hj
  let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace Y).toSchPseudofunctor :=
      ⟨U.obj.left, SpaceMap U.obj.hom.hom, (isEtaleSpaceHom_iff _).1 U.property⟩
  obtain ⟨flip, he⟩ := pairPasting hX (Y := ofAlgSpace Y) (Z := ofAlgSpace Z)
    (Aug m) G₀ hY hZ V U₀ W d
  obtain ⟨s, t, ht⟩ := standardFibrePair hX (Y := ofAlgSpace Y) (Z := ofAlgSpace Z)
    (Aug m) G₀ hY hZ V U' U₀ eU W s'
    (fun y => hs W y ⟨⟨j, h₀⟩⟩) (flip x)
  let ψ : B.obj.left ⟶ U.obj.left := t.1
  let τ : W.v ≫ G₀ ≅ SpaceMap ψ.hom ≫ U₀.v := t.2.symm
  let l : U.obj.left ⟶ V.V := s.1
  let E₂ : U₀.v ≫ Aug m ≅ SpaceMap l.hom ≫ V.v := s.2.symm
  have hx := flip.injective ((he s t).trans ht)
  let w := B.obj.hom.hom ≫ ((DM).map ρ).hom
  have hw : w ≫ (π.app m).hom = ψ.hom ≫ φ.hom := by
    ext T y
    exact Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
      ((τ.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩)
  let r : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U := ObjectProperty.homMk
    { left := ObjectProperty.homMk (pullback.lift w ψ.hom hw)
      right := ρ
      w := by
        rw [Functor.id_map]
        exact ObjectProperty.hom_ext _ (pullback.lift_fst _ _ _) }
  have hr : r.hom.left ≫ SquareProjection π U = ψ := by
    apply ObjectProperty.hom_ext
    exact pullback.lift_snd w ψ.hom hw
  let k : relativeCechEtaleLift hS f hf a U V := ⟨l, E₂⟩
  refine ⟨U, k, r, ?_, rfl⟩
  exact (relativeCechSquarePullbackPair_ofModels hS f hf a f' h h' comm t' Am eAm b e v V B U r k ψ τ hr).trans hx

set_option backward.isDefEq.respectTransparency false in
include hX in
/-- Every twisted lift on an arbitrary-model chart `B` whose degree map to a
target atlas chart factors through an étale scheme atlas is the restriction of
the pullback lift of some unprimed étale lift along an arrow into its pullback chart. -/
theorem relativeCechSquareAtlasGeneration_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (V : Etale) (B : DMTotalSite) (m : SemiSimplexCategoryᵒᵖ) (ρ : B.obj.right ⟶ m)
    (A : Scheme.{u}) (aat : yoneda.obj A ⟶ ((DA).obj m).obj)
    (ha : EtaleAtlas aat) (j : B.obj.left ⟶ AlgSpace.ofScheme.obj A)
    (hj : j.hom ≫ aat = B.obj.hom.hom ≫ (((DM).map ρ) ≫ (π.app m)).hom)
    (x : TwistedLiftAm f' h' t' Am eAm B V) :
    ∃ (U : TotalSite) (k : relativeCechEtaleLift hS f hf a U V) (r : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U),
      restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) = x := by
  obtain ⟨U, k, r, hk, -⟩ := relativeCechSquareAtlasGeneration_ofModels_degree hX hS f hf a f' h h' comm t' Am eAm b e v V B m ρ A aat ha j hj x
  exact ⟨U, k, r, hk⟩

set_option quotPrecheck false in
local notation "EtaleYoneda" => yoneda ⋙ presheafToSheaf J (Type _)
set_option quotPrecheck false in
local notation "UnprimedLifts" => EtaleYoneda ⋙ (ε).geometric.L
set_option quotPrecheck false in
set_option hygiene false in
local notation "LeftUnitAgreesAm(" π ", " v ", " i ", " ν ")" =>
  (∀ (V : Etale) (U : TotalSite) (k : relativeCechEtaleLift hS f hf a U V),
      (i) V (SimplicialSpaceEtaleSite.pullbackObj (π) U)
        (((ν).app V).hom.app (op U)
          ((relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k)) =
        relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k)

set_option backward.isDefEq.respectTransparency false in
/-- For a family `T` of sheaves on the arbitrary-model total site identified with
twisted lifts compatibly with restriction, and a map `ν` from unprimed lifts whose
unit agrees with the pullback lifts, the transpose of `ν` along the ringed
morphism of `π` is invertible. -/
theorem relativeCechSquareTwistedLift_transpose_isIso_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (T : Etale ⥤ Sheaf DMTotalTopology (Type (u + 1))) (i : TwistedSectionsAm T)
    (hi : TwistedRestrictionAm T i)
    (ν : UnprimedLifts ⟶ T ⋙ (Ringed π).geometric.R) (hν : LeftUnitAgreesAm(π, v, i, ν))
    (V : Etale) :
    IsIso (((Ringed π).geometric.adj.homEquiv ((UnprimedLifts).obj V) (T.obj V)).symm
      (ν.app V)) := by
  let L := relativeCechLiftIdentification hS f hf a hX V
  let u := SimplicialSpaceEtaleSite.pullbackFunctor π
  have hu := SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism π
  have := hu.1
  have := hu.2
  have formula (U : TotalSite) (B : DMTotalSite)
      (r : B ⟶ SimplicialSpaceEtaleSite.pullbackObj π U)
      (k : relativeCechEtaleLift hS f hf a U V) :
      i V B ((T.obj V).obj.map r.op ((ν.app V).hom.app (op U) (L.inv.app (op U) k))) =
        restrictTwistedAm f' h' t' Am eAm r
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) :=
    (hi V r _).trans (congrArg (fun t =>
      restrictTwistedAm f' h' t' Am eAm r t) (hν V U k))
  refine HodgeAtoms.sheafPullback_transpose_isIso_of_local u _ DMTotalTopology
    ((UnprimedLifts).obj V) (T.obj V) (ν.app V) ?_ ?_
  · intro W t
    obtain ⟨B, γ, A, aat, s, ha, hs, hcov⟩ :=
      simplicialSpaceEtaleSite_atlasTriangle DM π W
    obtain ⟨U, k, r, hk⟩ := relativeCechSquareAtlasGeneration_ofModels hX hS f hf a f' h h' comm t' Am eAm b e v V B W.obj.right γ.hom.right A aat ha s hs (i V B ((T.obj V).obj.map γ.op t))
    have hB := (i V B).injective ((formula U B r k).trans hk)
    refine ⟨_, hcov, ?_⟩
    intro B₀ g hg
    obtain ⟨⟨⟩, j, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ g).mp hg
    refine ⟨U, j ≫ r, L.inv.app (op U) k, ?_⟩
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    exact congrArg ((T.obj V).obj.map j.op) hB
  · intro U y₁ y₂ B r hr
    let k := L.hom.app (op U) y₁
    let l := L.hom.app (op U) y₂
    have hky : L.inv.app (op U) k = y₁ :=
      ConcreteCategory.congr_hom (Iso.hom_inv_id_app L (op U)) y₁
    have hly : L.inv.app (op U) l = y₂ :=
      ConcreteCategory.congr_hom (Iso.hom_inv_id_app L (op U)) y₂
    let action := fun y => i V B ((T.obj V).obj.map r.op ((ν.app V).hom.app (op U) y))
    have hkl := (formula U B r k).symm.trans ((congrArg action hky).trans
      ((congrArg (i V B) hr).trans ((congrArg action hly.symm).trans (formula U B r l))))
    obtain ⟨U₀, j, r₀, hj, heq⟩ := pullbackLiftEqualize_ofModels
      hS f hf a f' h h' comm t' Am eAm b e v r k l hkl
    refine ⟨⊤, (DMTotalTopology).top_mem _, ?_⟩
    intro B₀ g _
    refine ⟨U₀, j, g ≫ r₀, (Category.assoc _ _ _).trans (congrArg (g ≫ ·) hj), ?_⟩
    let res := ((UnprimedLifts).obj V).obj.map j.op
    exact (congrArg res hky.symm).trans ((L.inv.naturality_apply j.op k).symm.trans
      ((congrArg (L.inv.app (op U₀)) heq).trans
        ((L.inv.naturality_apply j.op l).trans (congrArg res hly))))

end ArbitrarySource

end HodgeAtoms.Stack
