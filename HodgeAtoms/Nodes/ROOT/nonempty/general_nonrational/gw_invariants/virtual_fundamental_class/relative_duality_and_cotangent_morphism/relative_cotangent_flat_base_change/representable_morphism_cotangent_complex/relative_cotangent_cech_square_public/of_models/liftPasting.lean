module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.chartPaste

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

attribute [local instance] CategoryTheory.uliftCategory

section ArbitrarySource

variable {X S X' S' : StackInGroupoids.{u}}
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

set_option backward.isDefEq.respectTransparency false in
/-- On an arrow `r` into a pullback chart whose chart map is `φ` with cell `τ`,
the pasted chart comparison equals the degree cell followed by `τ`. -/
private theorem chartPairBridge_ofModels
    (π : DM ⟶ DA)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅ AugAm n ≫ h')
    (B : DMTotalSite) (U : TotalSite) (r : B ⟶ (SimplicialSpaceEtaleSite.pullbackObj π U))
    (φ : B.obj.left ⟶ U.obj.left)
    (τ : SpaceMap B.obj.hom.hom ≫ SpaceMap ((DM).map r.hom.right ≫ π.app U.obj.right).hom ≅
      SpaceMap φ.hom ≫ SpaceMap U.obj.hom.hom)
    (hr : r.hom.left ≫ SquareProjection π U = φ) :
    let c := DegreeCellAm(π, θ, U.obj.right, r.hom.right)
    let d := ChartCellAm(B, c, ((DM).map r.hom.right ≫ π.app U.obj.right), U.obj.right)
    let E := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U
    (⟨r.hom.left ≫ SquareProjection π U, pasteLiftComparison(r.hom.left, (SquareProjection π U),
      TwCellAm(r, ((SimplicialSpaceEtaleSite.pullbackObj π U))), E, (ObjectAug U))⟩ :
      Σ φ : B.obj.left ⟶ U.obj.left, ObjectAugAm B ≫ h' ≅ SpaceMap φ.hom ≫ ObjectAug U) =
    ⟨φ, d ≪≫ whiskerRightIso τ (Aug U.obj.right) ≪≫
      associator (SpaceMap φ.hom) (SpaceMap U.obj.hom.hom) (Aug U.obj.right)⟩ := by
  intro c d E
  refine relativeCechAugmentationSigma_ext
    (B₀ := fun φ : B.obj.left ⟶ U.obj.left => SpaceMap φ.hom ≫ ObjectAug U) _ _ hr ?_
  intro T x
  refine (relativeCechArbitraryChartLeftPaste_heq_ofModels hS f hf a f' h' t' Am eAm π θ r T x).trans ?_
  let y := ((SpaceMap B.obj.hom.hom).app T).toFunctor.obj x
  have trim : ∀ {i j : (ofAlgSpace ((DA).obj U.obj.right)).toSchPseudofunctor.obj T}
      (l : i ⟶ j) {a₀ : X.toSchPseudofunctor.obj T}
      (w : a₀ ⟶ ((Aug U.obj.right).app T).toFunctor.obj i),
      HEq w (w ≫ ((Aug U.obj.right).app T).toFunctor.map l) := by
    intro i j l a₀ w
    obtain rfl : i = j := IsDiscrete.eq_of_hom l
    rw [show l = 𝟙 i from Subsingleton.elim _ _, CategoryTheory.Functor.map_id, Category.comp_id]
  refine (trim ((τ.hom.as.app T).toNatTrans.app x) ((c.hom.as.app T).toNatTrans.app y)).trans
    (heq_of_eq ?_)
  let g₀ := SpaceMap ((DM).map r.hom.right ≫ π.app U.obj.right).hom
  let f₀ := Aug U.obj.right
  let a₀ := associator (SpaceMap B.obj.hom.hom) (AugAm B.obj.right) h'
  let a₁ := associator (SpaceMap B.obj.hom.hom) g₀ f₀
  let a₂ := associator (SpaceMap φ.hom) (SpaceMap U.obj.hom.hom) f₀
  have ha₀ : (a₀.hom.as.app T).toNatTrans.app x = 𝟙 _ := by
    dsimp only [a₀]
    erw [Cat.associator_hom_app]
    rfl
  have ha₁ : (a₁.inv.as.app T).toNatTrans.app x = 𝟙 _ := by
    dsimp only [a₁]
    erw [Cat.associator_inv_app]
    rfl
  have ha₂ : (a₂.hom.as.app T).toNatTrans.app x = 𝟙 _ := by
    dsimp only [a₂]
    erw [Cat.associator_hom_app]
    rfl
  change _ = ((a₀.hom.as.app T).toNatTrans.app x ≫
    (c.hom.as.app T).toNatTrans.app y ≫ (a₁.inv.as.app T).toNatTrans.app x) ≫
    (f₀.app T).toFunctor.map ((τ.hom.as.app T).toNatTrans.app x) ≫
    (a₂.hom.as.app T).toNatTrans.app x
  erw [ha₀, ha₁, ha₂, Category.id_comp, Category.comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the arbitrary-model pullback lift of `k` along an arrow `r` into a
pullback chart, whose chart map factors as `ψ` with cell `τ`, gives the lift
`ψ ≫ k.liftedMap` with the pasted comparison. -/
theorem relativeCechSquarePullbackPair_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (V : Etale) (B : DMTotalSite) (U : TotalSite) (r : B ⟶ (SimplicialSpaceEtaleSite.pullbackObj π U))
    (k : relativeCechEtaleLift hS f hf a U V)
    (ψ : B.obj.left ⟶ U.obj.left)
    (τ : SpaceMap B.obj.hom.hom ≫ SpaceMap ((DM).map r.hom.right ≫ π.app U.obj.right).hom ≅
      SpaceMap ψ.hom ≫ SpaceMap U.obj.hom.hom)
    (hr : r.hom.left ≫ SquareProjection π U = ψ) :
    let θ := relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
    let c := DegreeCellAm(π, θ, U.obj.right, r.hom.right)
    let g := (DM).map r.hom.right ≫ π.app U.obj.right
    let d := ChartCellAm(B, c, g, U.obj.right)
    let E₁ := d ≪≫ whiskerRightIso τ (Aug U.obj.right) ≪≫
      associator (SpaceMap ψ.hom) (SpaceMap U.obj.hom.hom) (Aug U.obj.right)
    restrictTwistedAm f' h' t' Am eAm r (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k) =
      ⟨ψ ≫ k.liftedMap, pasteLiftComparison(ψ, k.liftedMap, E₁, k.comparison, V.v)⟩ := by
  intro θ c g d E₁
  let E₂ := k.comparison
  let post := fun w : Σ φ : B.obj.left ⟶ U.obj.left,
      ObjectAugAm B ≫ h' ≅ SpaceMap φ.hom ≫ ObjectAug U =>
    (⟨w.1 ≫ k.liftedMap, pasteLiftComparison(w.1, k.liftedMap, w.2, E₂, V.v)⟩ : TwistedLiftAm f' h' t' Am eAm B V)
  have hb := chartPairBridge_ofModels hS f hf a f' h' t' Am eAm π θ B U r ψ τ hr
  refine Eq.trans ?_ (congrArg post hb)
  rw [relativeCechSquarePullbackLift_ofModels_eq]
  let πproj := SquareProjection π U
  let E := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U
  let E₀ := TwCellAm(r, ((SimplicialSpaceEtaleSite.pullbackObj π U)))
  refine relativeCechAugmentationSigma_ext
    (B₀ := fun φ : B.obj.left ⟶ V.V => SpaceMap φ.hom ≫ V.v) _ _
    (Category.assoc r.hom.left πproj k.liftedMap).symm ?_
  intro W x
  apply heq_of_eq
  let y := ((SpaceMap r.hom.left.hom).app W).toFunctor.obj x
  let w := ((SpaceMap πproj.hom).app W).toFunctor.obj y
  refine (pasteLiftComparison_app r.hom.left (πproj ≫ k.liftedMap) E₀
    (pasteLiftComparison(πproj, k.liftedMap, E, E₂, V.v)) W x).trans ?_
  refine (congrArg (((E₀.hom.as.app W).toNatTrans.app x) ≫ ·)
    (pasteLiftComparison_app πproj k.liftedMap E E₂ W y)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (E₂.hom.as.app W).toNatTrans.app w)
      (pasteLiftComparison_app r.hom.left πproj E₀ E W x).symm).trans
        (pasteLiftComparison_app (r.hom.left ≫ πproj) k.liftedMap
          (pasteLiftComparison(r.hom.left, πproj, E₀, E, (ObjectAug U))) E₂ W x).symm)

end ArbitrarySource

end HodgeAtoms.Stack
