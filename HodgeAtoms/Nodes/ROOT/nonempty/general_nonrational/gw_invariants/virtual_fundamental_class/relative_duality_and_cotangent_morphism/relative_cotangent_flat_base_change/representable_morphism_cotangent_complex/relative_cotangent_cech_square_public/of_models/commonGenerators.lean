module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.twistedLiftUnit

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
/-- A natural isomorphism between the inverse images of two composite geometric
morphisms on sheafified étale representables extends to an invertible
2-morphism of the geometric morphisms, with the prescribed components on
sheafified representables. -/
theorem geometric_of_representables_ofModels {π₁ π₂ : DM ⟶ DA}
    (β : (yoneda ⋙ (presheafToSheaf J (Type (u + 1))) ⋙
          ((ε).comp (Ringed π₁)).geometric.L) ≅
        (yoneda ⋙ (presheafToSheaf J (Type (u + 1))) ⋙
          ((ε).comp (Ringed π₂)).geometric.L)) :
    ∃ α : GeometricMorphism.Iso ((ε).comp (Ringed π₁)).geometric
        ((ε).comp (Ringed π₂)).geometric,
      ∀ V : Etale, α.alpha.hom.app
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) = β.hom.app V := by
  let F₁ := ((ε).comp (Ringed π₁)).geometric
  let F₂ := ((ε).comp (Ringed π₂)).geometric
  let S := presheafToSheaf J (Type (u + 1))
  have ha : ∃ a : F₁.L ≅ F₂.L, ∀ V : Etale, a.hom.app (S.obj (yoneda.obj V)) =
      β.hom.app V := by
    let G₁ := S ⋙ F₁.L
    let G₂ := S ⋙ F₂.L
    have : PreservesColimitsOfSize.{u + 1, u + 1} G₁ :=
      ((sheafificationAdjunction J (Type (u + 1))).comp F₁.adj).leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{u + 1, u + 1} G₂ :=
      ((sheafificationAdjunction J (Type (u + 1))).comp F₂.adj).leftAdjoint_preservesColimits
    let P := Etaleᵒᵖ ⥤ Type (u + 1)
    let Y : Etale ⥤ P := uliftYoneda.{u + 1, u + 1}
    let i : Y ≅ yoneda := uliftYonedaIsoYoneda.{u + 1, u + 1} (C := Etale)
    let i₁ := Functor.isoWhiskerRight i G₁
    let i₂ := Functor.isoWhiskerRight i G₂
    have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} i₁
    have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} i₂
    let γ : G₁ ≅ G₂ := G₁.leftKanExtensionUniqueOfIso i₁.inv β G₂ i₂.inv
    have hγhom : γ.hom = G₁.descOfIsLeftKanExtension i₁.inv G₂ (β.hom ≫ i₂.inv) :=
      Functor.leftKanExtensionUniqueOfIso_hom G₁ i₁.inv β G₂ i₂.inv
    have hγ (V : Etale) : γ.hom.app (yoneda.obj V) = β.hom.app V := by
      have hfac := G₁.descOfIsLeftKanExtension_fac_app i₁.inv G₂ (β.hom ≫ i₂.inv) V
      have hn := γ.hom.naturality (i.inv.app V)
      change i₁.inv.app V ≫ γ.hom.app (Y.obj V) =
        γ.hom.app (yoneda.obj V) ≫ i₂.inv.app V at hn
      have hc : γ.hom.app (yoneda.obj V) ≫ i₂.inv.app V =
          β.hom.app V ≫ i₂.inv.app V := hn.symm.trans (by
        rw [hγhom]
        exact hfac)
      have hpost (m : G₁.obj (yoneda.obj V) ⟶ G₂.obj (yoneda.obj V)) :
          (m ≫ i₂.inv.app V) ≫ i₂.hom.app V = m :=
        (Category.assoc m (i₂.inv.app V) (i₂.hom.app V)).trans
          ((congrArg (m ≫ ·) (Iso.inv_hom_id_app i₂ V)).trans (Category.comp_id m))
      exact (hpost (γ.hom.app (yoneda.obj V))).symm.trans
        ((congrArg (· ≫ i₂.hom.app V) hc).trans (hpost (β.hom.app V)))
    let Q := Sheaf J (Type (u + 1))
    let D' := DM
    let E := Sheaf (SimplicialSpaceEtaleSite.topology D') (Type (u + 1))
    let descent := Localization.fullyFaithfulWhiskeringLeft (C := P) (D := Q) S
      (GrothendieckTopology.W J (A := Type (u + 1))) E
    let a : F₁.L ≅ F₂.L := descent.preimageIso γ
    have ha : Functor.whiskerLeft S a.hom = γ.hom := by
      change Functor.whiskerLeft S (descent.preimageIso γ).hom = γ.hom
      rw [Functor.FullyFaithful.preimageIso_hom descent γ]
      exact descent.map_preimage γ.hom
    exact ⟨a, fun V => (NatTrans.congr_app ha (yoneda.obj V)).trans (hγ V)⟩
  obtain ⟨a, ha⟩ := ha
  refine ⟨Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a, ?_⟩
  intro V
  rw [(Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections a).1]
  exact ha V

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

set_option backward.isDefEq.respectTransparency false in
/-- Local generation for the left composite inverse image on sheafified
representables, for an arbitrary represented source: a section locally is a
left generator from a pullback-chart lift, with its twisted lift. -/
theorem commonGenerators_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (V : Etale) (W : DMTotalSite)
    (z : (((ε).comp (Ringed π)).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op W)) :
    ∃ S ∈ DMTotalTopology W, ∀ ⦃W₀ : DMTotalSite⦄ (j : W₀ ⟶ W), S j →
      ∃ (U : TotalSite) (r : W₀ ⟶ SimplicialSpaceEtaleSite.pullbackObj π U)
        (k : relativeCechEtaleLift hS f hf a U V) (t : TwistedLiftAm f' h' t' Am eAm W₀ V),
        restrictTwistedAm f' h' t' Am eAm r
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) = t ∧
        LeftGeneratorAm(π, r, V, U, k) =
          (((ε).comp (Ringed π)).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
            (yoneda.obj V))).obj.map j.op z := by
  obtain ⟨T, i, hi, hj⟩ := relativeCechTwistedLiftSheavesAm hX f' h' t' Am eAm
  obtain ⟨L, hl⟩ := relativeCechSquareTwistedLift_leftIso_ofModels hX hS f hf a f' h h' comm t' Am eAm b e v T i hi hj
  let tW := (L.hom.app V).hom.app (op W) z
  obtain ⟨B, γ, A, aat, s, ha, hs, hcov⟩ := simplicialSpaceEtaleSite_atlasTriangle (DM) π W
  obtain ⟨U, k, r, hk⟩ := relativeCechSquareAtlasGeneration_ofModels hX hS f hf a f' h h' comm t' Am eAm b e v
    V B W.obj.right γ.hom.right A aat ha s hs (i V B ((T.obj V).obj.map γ.op tW))
  let g := (Ringed π).geometric
  let x := (relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k
  let x₀ := (g.adj.unit.app ((UnprimedLifts).obj V)).hom.app (op U) x
  let P := SimplicialSpaceEtaleSite.pullbackObj π U
  have hunit : i V P ((L.hom.app V).hom.app (op P) x₀) =
      relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k := by
    let A₀ := (UnprimedLifts).obj V
    have hu : ((g.adj.homEquiv A₀ (T.obj V)) (L.hom.app V)).hom.app (op U) x =
        (L.hom.app V).hom.app (op P) x₀ :=
      congrArg (fun (m : A₀ ⟶ g.R.obj (T.obj V)) => m.hom.app (op U) x)
        (g.adj.homEquiv_unit A₀ (T.obj V) (L.hom.app V))
    exact (congrArg (i V P) hu.symm).trans (hl V U k)
  have hB : (T.obj V).obj.map r.op ((L.hom.app V).hom.app (op P) x₀) =
      (T.obj V).obj.map γ.op tW :=
    (i V B).injective ((hi V r _).trans
      ((congrArg (fun a => restrictTwistedAm f' h' t' Am eAm r a) hunit).trans hk))
  refine ⟨Sieve.ofArrows (fun _ : Unit => B) (fun _ => γ), hcov, ?_⟩
  intro W₀ j hj
  obtain ⟨⟨⟩, d, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ j).mp hj
  have he : (T.obj V).obj.map (d ≫ r).op ((L.hom.app V).hom.app (op P) x₀) =
      (T.obj V).obj.map (d ≫ γ).op tW := by
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    exact congrArg ((T.obj V).obj.map d.op) hB
  refine ⟨U, d ≫ r, k,
    restrictTwistedAm f' h' t' Am eAm (d ≫ r)
      (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k), rfl, ?_⟩
  let eL := (((sheafToPresheaf DMTotalTopology (Type (u + 1))).mapIso
    (L.app V)).app (op W₀)).toEquiv
  exact eL.injective (((L.hom.app V).hom.naturality_apply (d ≫ r).op x₀).trans
    (he.trans ((L.hom.app V).hom.naturality_apply (d ≫ γ).op z).symm))

end ArbitrarySource

end HodgeAtoms.Stack
