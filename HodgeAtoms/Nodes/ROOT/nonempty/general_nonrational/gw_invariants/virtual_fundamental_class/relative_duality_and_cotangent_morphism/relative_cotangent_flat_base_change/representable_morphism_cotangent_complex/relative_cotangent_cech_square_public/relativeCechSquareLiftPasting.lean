module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI
section Square

variable {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    (b : a'.U ⟶ a.U)
    (e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "F" => (relativeCechDiagramMap f a.map
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.2))
set_option quotPrecheck false in
local notation "F'" => (relativeCechDiagramMap f' a'.map
  (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)
  (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).2.2))
local notation "ε" => relativeCotangentAugmentation hS f hf a hX
local notation "ε'" => relativeCotangentAugmentation hS' f' hf' a' hX'
local notation "η" => inducedEtaleRingedToposMorphism h' hX hX'

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
local notation "Aug'" => relativeCechSourceAugmentation hS' f' hf' a'
local notation "ObjectAug" => relativeCechEtaleObjectAugmentation hS f hf a
local notation "ObjectAug'" => relativeCechEtaleObjectAugmentation hS' f' hf' a'

local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "J'" => etaleTopology X'.toSchPseudofunctor
local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Etale'" => AlgebraicSpaceEtaleObject X'.toSchPseudofunctor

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

section AugmentationComparison

set_option quotPrecheck false in
local notation "UnprimedDiagram" => strictifyRepresentedDiagram
    (relativeCechDiagram f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)

set_option quotPrecheck false in
local notation "PrimedDiagram" => strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)

set_option quotPrecheck false in
local notation "DegreeAugmentationPasting(" p ", " θ ", " i ", " j ", " ρ ")" =>
  (let g := (PrimedDiagram).map (ρ)
   let k := (UnprimedDiagram).map (ρ)
   let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality hS' f' hf' a' (ρ)).symm h' ≪≫
     associator (SpaceMap g.hom) (Aug' j) h'
   (⟨g ≫ (p).app j, pasteLiftComparison(g, (p).app j, e₁, ((θ) j).symm, (Aug j))⟩ :
      Σ φ : (PrimedDiagram).obj i ⟶ (UnprimedDiagram).obj j,
        Aug' i ≫ h' ≅ SpaceMap φ.hom ≫ Aug j) =
    ⟨(p).app i ≫ k, pasteLiftComparison((p).app i, k, ((θ) i).symm,
      (relativeCechSourceAugmentationNaturality hS f hf a (ρ)).symm, (Aug j))⟩)

set_option quotPrecheck false in
local notation "TotalSite" => SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
    (relativeCechDiagram f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))

set_option quotPrecheck false in
local notation "PrimedTotalSite" => SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2))

set_option quotPrecheck false in
local notation "PrimedTotalTopology" => SimplicialSpaceEtaleSite.topology
  (strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2))

set_option quotPrecheck false in
local notation "EtaleYoneda" => yoneda ⋙ presheafToSheaf J (Type _)
set_option quotPrecheck false in
local notation "UnprimedLifts" => EtaleYoneda ⋙ (ε).geometric.L
set_option quotPrecheck false in
local notation "PrimedInverseImage" => EtaleYoneda ⋙ ((η).comp (ε')).geometric.L

set_option quotPrecheck false in
local notation "TwistedLift" W:arg target:arg =>
  (Σ φ : (W).obj.left ⟶ (target).V, ObjectAug' (W) ≫ h' ≅ SpaceMap φ.hom ≫ (target).v)

set_option quotPrecheck false in
local notation "restrictTwisted" r:arg W:arg k:arg =>
  relativeCechEtaleLiftRestrict hS' f' hf' a' (r)
    (whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' (r)) h' ≪≫
      associator (SpaceMap (InducedCategory.Hom.hom (r)).left.hom) (ObjectAug' (W)) h') (k)

set_option quotPrecheck false in
local notation "SquareLift(" v ", " U ", " V ", " k ")" =>
  (relativeCechSquarePullbackLift hS hS' f f' hf hf' h h' comm a a' b e (v) (U) (V) (k))
set_option quotPrecheck false in
local notation "PB" p:arg U:arg => SimplicialSpaceEtaleSite.pullbackObj (p) (U)

set_option quotPrecheck false in
local notation "DegreeCell(" p ", " θ ", " m ", " ρ ")" =>
  (let g := (PrimedDiagram).map (ρ)
   let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality hS' f' hf' a' (ρ)).symm h' ≪≫
     associator (SpaceMap g.hom) (Aug' (m)) h'
   pasteLiftComparison(g, (p).app (m), e₁, ((θ) (m)).symm, (Aug (m))))

set_option quotPrecheck false in
local notation "ChartCell(" B ", " c ", " g ", " m ")" =>
  (associator (SpaceMap (B).obj.hom.hom) (Aug' (B).obj.right) h' ≪≫
    whiskerLeftIso (SpaceMap (B).obj.hom.hom) (c) ≪≫
    (associator (SpaceMap (B).obj.hom.hom) (SpaceMap (g).hom) (Aug (m))).symm)

set_option quotPrecheck false in
local notation "TwCell(" r ", " W ")" =>
  (whiskerRightIso (relativeCechEtaleAugmentationNaturality hS' f' hf' a' (r)) h' ≪≫
    associator (SpaceMap (r).hom.left.hom) (ObjectAug' (W)) h')

set_option backward.isDefEq.respectTransparency false in
private theorem chartPairBridge
    (p : PrimedDiagram ⟶ UnprimedDiagram)
    (θ : ∀ n, SpaceMap (p.app n).hom ≫ Aug n ≅ Aug' n ≫ h')
    (B : PrimedTotalSite) (U : TotalSite) (r : B ⟶ PB p U)
    (φ : B.obj.left ⟶ U.obj.left)
    (τ : SpaceMap B.obj.hom.hom ≫ SpaceMap ((PrimedDiagram).map r.hom.right ≫ p.app U.obj.right).hom ≅
      SpaceMap φ.hom ≫ SpaceMap U.obj.hom.hom)
    (hr : r.hom.left ≫ SquareProjection p U = φ) :
    let c := DegreeCell(p, θ, U.obj.right, r.hom.right)
    let d := ChartCell(B, c, ((PrimedDiagram).map r.hom.right ≫ p.app U.obj.right), U.obj.right)
    let E := relativeCechObjectAugmentationIso hS hS' f f' hf hf' h' a a' p θ U
    (⟨r.hom.left ≫ SquareProjection p U, pasteLiftComparison(r.hom.left, (SquareProjection p U),
      TwCell(r, (PB p U)), E, (ObjectAug U))⟩ :
      Σ φ : B.obj.left ⟶ U.obj.left, ObjectAug' B ≫ h' ≅ SpaceMap φ.hom ≫ ObjectAug U) =
    ⟨φ, d ≪≫ whiskerRightIso τ (Aug U.obj.right) ≪≫
      associator (SpaceMap φ.hom) (SpaceMap U.obj.hom.hom) (Aug U.obj.right)⟩ := by
  intro c d E
  refine relativeCechAugmentationSigma_ext
    (B₀ := fun φ : B.obj.left ⟶ U.obj.left => SpaceMap φ.hom ≫ ObjectAug U) _ _ hr ?_
  intro T x
  refine (relativeCechArbitraryChartLeftPaste_heq hS hS' f f' hf hf' h' a a' p θ r T x).trans ?_
  let y := ((SpaceMap B.obj.hom.hom).app T).toFunctor.obj x
  have trim : ∀ {i j : (ofAlgSpace ((UnprimedDiagram).obj U.obj.right)).toSchPseudofunctor.obj T}
      (l : i ⟶ j) {a₀ : X.toSchPseudofunctor.obj T}
      (w : a₀ ⟶ ((Aug U.obj.right).app T).toFunctor.obj i),
      HEq w (w ≫ ((Aug U.obj.right).app T).toFunctor.map l) := by
    intro i j l a₀ w
    obtain rfl : i = j := IsDiscrete.eq_of_hom l
    rw [show l = 𝟙 i from Subsingleton.elim _ _, CategoryTheory.Functor.map_id, Category.comp_id]
  refine (trim ((τ.hom.as.app T).toNatTrans.app x) ((c.hom.as.app T).toNatTrans.app y)).trans
    (heq_of_eq ?_)
  let g₀ := SpaceMap ((PrimedDiagram).map r.hom.right ≫ p.app U.obj.right).hom
  let f₀ := Aug U.obj.right
  let a₀ := associator (SpaceMap B.obj.hom.hom) (Aug' B.obj.right) h'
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
theorem relativeCechSquarePullbackPair {p : _} {q : _}
    (v : relativeCechSquareHasPoints hS hS' f f' hf hf' h h' comm a a' b e p q)
    (V : Etale) (B : PrimedTotalSite) (U : TotalSite) (r : B ⟶ PB p U)
    (k : relativeCechEtaleLift hS f hf a U V)
    (ψ : B.obj.left ⟶ U.obj.left)
    (τ : SpaceMap B.obj.hom.hom ≫ SpaceMap ((PrimedDiagram).map r.hom.right ≫ p.app U.obj.right).hom ≅
      SpaceMap ψ.hom ≫ SpaceMap U.obj.hom.hom)
    (hr : r.hom.left ≫ SquareProjection p U = ψ) :
    let θ := relativeCechSquareAugmentationIso hS hS' f f' hf hf' h h' comm a a' b e
      (fun n W => ((relativeCechSquareHasPoints_iff.mp v) n W).1)
    let c := DegreeCell(p, θ, U.obj.right, r.hom.right)
    let g := (PrimedDiagram).map r.hom.right ≫ p.app U.obj.right
    let d := ChartCell(B, c, g, U.obj.right)
    let E₁ := d ≪≫ whiskerRightIso τ (Aug U.obj.right) ≪≫
      associator (SpaceMap ψ.hom) (SpaceMap U.obj.hom.hom) (Aug U.obj.right)
    restrictTwisted r (PB p U) SquareLift(v, U, V, k) =
      ⟨ψ ≫ k.liftedMap, pasteLiftComparison(ψ, k.liftedMap, E₁, k.comparison, V.v)⟩ := by
  intro θ c g d E₁
  let E₂ := k.comparison
  let post := fun w : Σ φ : B.obj.left ⟶ U.obj.left,
      ObjectAug' B ≫ h' ≅ SpaceMap φ.hom ≫ ObjectAug U =>
    (⟨w.1 ≫ k.liftedMap, pasteLiftComparison(w.1, k.liftedMap, w.2, E₂, V.v)⟩ : TwistedLift B V)
  have hb := chartPairBridge hS hS' f f' hf hf' h' a a' p θ B U r ψ τ hr
  refine Eq.trans ?_ (congrArg post hb)
  rw [relativeCechSquarePullbackLift_eq]
  let π := SquareProjection p U
  let E := relativeCechObjectAugmentationIso hS hS' f f' hf hf' h' a a' p θ U
  let E₀ := TwCell(r, (PB p U))
  refine relativeCechAugmentationSigma_ext
    (B₀ := fun φ : B.obj.left ⟶ V.V => SpaceMap φ.hom ≫ V.v) _ _
    (Category.assoc r.hom.left π k.liftedMap).symm ?_
  intro W x
  apply heq_of_eq
  let y := ((SpaceMap r.hom.left.hom).app W).toFunctor.obj x
  let w := ((SpaceMap π.hom).app W).toFunctor.obj y
  refine (pasteLiftComparison_app r.hom.left (π ≫ k.liftedMap) E₀
    (pasteLiftComparison(π, k.liftedMap, E, E₂, V.v)) W x).trans ?_
  refine (congrArg (((E₀.hom.as.app W).toNatTrans.app x) ≫ ·)
    (pasteLiftComparison_app π k.liftedMap E E₂ W y)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (E₂.hom.as.app W).toNatTrans.app w)
      (pasteLiftComparison_app r.hom.left π E₀ E W x).symm).trans
        (pasteLiftComparison_app (r.hom.left ≫ π) k.liftedMap
          (pasteLiftComparison(r.hom.left, π, E₀, E, (ObjectAug U))) E₂ W x).symm)

end AugmentationComparison
end Square

end HodgeAtoms.Stack
