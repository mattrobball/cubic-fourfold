module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.etaleObjectAugmentation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

attribute [local instance] CategoryTheory.uliftCategory

variable {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (a : SmoothAtlas S.toSchPseudofunctor)

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
local notation "ObjectAug" => relativeCechEtaleObjectAugmentation hS f hf a

set_option quotPrecheck false in
local notation "pasteLiftComparison(" g ", " k ", " e ", " ψ ", " w ")" =>
  (e ≪≫ whiskerLeftIso (SpaceMap (g).hom) ψ ≪≫
    (associator (SpaceMap (g).hom) (SpaceMap (k).hom) w).symm ≪≫
    whiskerRightIso
      (show SpaceMap ((g).hom ≫ (k).hom) ≅ SpaceMap (g).hom ≫ SpaceMap (k).hom from
        Pseudofunctor.ofPresheafMapComp (g).hom (k).hom).symm w)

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
local notation "DegreeAugmentationPastingAm(" π ", " θ ", " i ", " j ", " ρ ")" =>
  (let g := (DM).map (ρ)
   let k := (DA).map (ρ)
   let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm (ρ)).symm h' ≪≫
     associator (SpaceMap g.hom) (relativeCechSourceAugmentation_ofModels f' t' Am eAm j) h'
   (⟨g ≫ (π).app j, pasteLiftComparison(g, (π).app j, e₁, ((θ) j).symm, (Aug j))⟩ :
      Σ φ : (DM).obj i ⟶ (DA).obj j,
        relativeCechSourceAugmentation_ofModels f' t' Am eAm i ≫ h' ≅ SpaceMap φ.hom ≫ Aug j) =
    ⟨(π).app i ≫ k, pasteLiftComparison((π).app i, k, ((θ) i).symm,
      (relativeCechSourceAugmentationNaturality hS f hf a (ρ)).symm, (Aug j))⟩)

/-- A source augmentation comparison works for an arbitrary represented model
family on the primed side. The right-hand augmentation is the inverse of the
chosen model equivalence followed by the first projection of its relative Čech
level. -/
def relativeCechSquareAugmentationIso_ofModels
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (π : DM ⟶ DA)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (n : SemiSimplexCategoryᵒᵖ) :
    HodgeAtoms.Stack.ofPresheafHom (π.app n).hom ≫ Aug n ≅
      relativeCechSourceAugmentation_ofModels f' t' Am eAm n ≫ h' := by
  let A := (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
  let A' := eAm n
  let I := Fin (n.unop.len + 1)
  let l := relativeCechSquareLevelMap comm e I
  let w := A'.inv ≫ l.1 ≫ A.hom
  have hp : (π.app n).hom = homOfStrongTrans w := by
    ext W x
    let x' := (A'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
    let y := (l.1.app ⟨W⟩).toFunctor.obj x'
    have δ := (relativeCechSquareLevelMap_point comm e I ⟨W⟩ x').some
    let unit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.unit ⟨W⟩)
    exact eq_of_isomorphic_model_points A W _ _ ((v n W x).some ≪≫ δ.symm ≪≫ unit.app y)
  let P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
    (relativeCechPowerHom I a.map)
  let P' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f' ≫ relativeCechPowerDiagonal I S'.toSchPseudofunctor)
    (relativeCechPowerHom I t')
  change HodgeAtoms.Stack.ofPresheafHom (π.app n).hom ≫ (A.inv ≫ P) ≅
    (A'.inv ≫ P') ≫ h'
  let pIso : HodgeAtoms.Stack.ofPresheafHom (π.app n).hom ≅ w :=
    eqToIso (congrArg (fun k => HodgeAtoms.Stack.ofPresheafHom k) hp) ≪≫
      mapNatTransHomOfStrongTransIso w
  exact whiskerRightIso pIso (A.inv ≫ P) ≪≫
    associator A'.inv (l.1 ≫ A.hom) (A.inv ≫ P) ≪≫
    whiskerLeftIso A'.inv
      (associator l.1 A.hom (A.inv ≫ P) ≪≫
        whiskerLeftIso l.1 ((associator A.hom A.inv P).symm ≪≫
          whiskerRightIso A.unit.symm P ≪≫ leftUnitor P) ≪≫ l.2.1) ≪≫
    (associator A'.inv P' h').symm


set_option backward.isDefEq.respectTransparency false in
/-- On an étale object the arbitrary-model augmentation square is obtained by
composing the levelwise square with the defining isomorphism of the
pulled-back object. -/
def relativeCechObjectAugmentationIso_ofModels
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))
    (π : DM ⟶ DA)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅
      relativeCechSourceAugmentation_ofModels f' t' Am eAm n ≫ h') (U : TotalSite) :
    relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm
        (SimplicialSpaceEtaleSite.pullbackObj π U) ≫ h' ≅
      SpaceMap (pullback.snd (π.app U.obj.right).hom U.obj.hom.hom) ≫
        relativeCechEtaleObjectAugmentation hS f hf a U := by
  let n := U.obj.right
  let l := CategoryTheory.Limits.pullback.fst (π.app U.obj.right).hom U.obj.hom.hom
  let πproj := (pullback.snd (π.app U.obj.right).hom U.obj.hom.hom)
  have hpb : l ≫ (π.app n).hom = πproj ≫ U.obj.hom.hom := pullback.condition
  let c : SpaceMap l ≫ SpaceMap (π.app n).hom ≅ SpaceMap πproj ≫ SpaceMap U.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp l (π.app n).hom).symm ≪≫
      eqToIso (congrArg (fun k => SpaceMap k) hpb) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp πproj U.obj.hom.hom
  exact associator (SpaceMap l) (relativeCechSourceAugmentation_ofModels f' t' Am eAm n) h' ≪≫
    whiskerLeftIso (SpaceMap l) (θ n).symm ≪≫
    (associator (SpaceMap l) (SpaceMap (π.app n).hom) (Aug n)).symm ≪≫
    whiskerRightIso c (Aug n) ≪≫ associator (SpaceMap πproj) (SpaceMap U.obj.hom.hom) (Aug n)


/-- The hom component of `relativeCechObjectAugmentationIso_ofModels` at a
point is the whisker composite of the levelwise comparison inverse with the
defining pullback cell, evaluated at that point. -/
theorem relativeCechObjectAugmentationIso_ofModels_hom_app
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))
    (π : DM ⟶ DA)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅
      relativeCechSourceAugmentation_ofModels f' t' Am eAm n ≫ h') (U : TotalSite)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((ofAlgSpace (SimplicialSpaceEtaleSite.pullbackObj π U).obj.left).toSchPseudofunctor).obj W) :
    (((relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U).hom.as.app W).toNatTrans.app x) =
      let n := U.obj.right
      let l := CategoryTheory.Limits.pullback.fst (π.app U.obj.right).hom U.obj.hom.hom
      let πproj := pullback.snd (π.app U.obj.right).hom U.obj.hom.hom
      let c : SpaceMap l ≫ SpaceMap (π.app n).hom ≅ SpaceMap πproj ≫ SpaceMap U.obj.hom.hom :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp l (π.app n).hom).symm ≪≫
          eqToIso (congrArg (fun k => SpaceMap k) pullback.condition) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp πproj U.obj.hom.hom
      (((associator (SpaceMap l) (relativeCechSourceAugmentation_ofModels f' t' Am eAm n) h' ≪≫
        whiskerLeftIso (SpaceMap l) (θ n).symm ≪≫
        (associator (SpaceMap l) (SpaceMap (π.app n).hom) (Aug n)).symm ≪≫
        whiskerRightIso c (Aug n) ≪≫
        associator (SpaceMap πproj) (SpaceMap U.obj.hom.hom) (Aug n)).hom.as.app W).toNatTrans.app x) := by
  simp only [relativeCechObjectAugmentationIso_ofModels]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- Given point-compatible diagram maps from an arbitrary represented source,
a lift over an unprimed étale object yields a map from its diagram pullback
to the same étale target over `X`. The map precomposes with the pullback
projection, and the displayed isomorphism uses the square's augmentation
comparison and the original lift comparison. -/
def relativeCechSquarePullbackLift_ofModels
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (π : DM ⟶ DA)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (U : TotalSite) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (k : relativeCechEtaleLift hS f hf a U V) :
    Σ φ : (SimplicialSpaceEtaleSite.pullbackObj π U).obj.left ⟶ V.V,
      relativeCechEtaleObjectAugmentation_ofModels f' t' Am eAm
          (SimplicialSpaceEtaleSite.pullbackObj π U) ≫ h' ≅
        SpaceMap φ.hom ≫ V.v := by
  let πproj : (SimplicialSpaceEtaleSite.pullbackObj π U).obj.left ⟶ U.obj.left :=
    ObjectProperty.homMk (pullback.snd (π.app U.obj.right).hom U.obj.hom.hom)
  refine ⟨πproj ≫ k.liftedMap, ?_⟩
  exact relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π
      (relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v) U ≪≫
    whiskerLeftIso (SpaceMap πproj.hom) k.comparison ≪≫
    (associator (SpaceMap πproj.hom) (SpaceMap k.liftedMap.hom) V.v).symm ≪≫
    whiskerRightIso (show HodgeAtoms.Stack.ofPresheafHom (πproj.hom ≫ k.liftedMap.hom) ≅
              HodgeAtoms.Stack.ofPresheafHom πproj.hom ≫ HodgeAtoms.Stack.ofPresheafHom k.liftedMap.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} πproj.hom k.liftedMap.hom).symm V.v


/-- The pullback lift of a point-compatible pair is the pair formed by
precomposing the lift map with the pullback projection and pasting the object
augmentation comparison with the lift comparison. -/
theorem relativeCechSquarePullbackLift_ofModels_eq
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (π : DM ⟶ DA)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (U : TotalSite) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (k : relativeCechEtaleLift hS f hf a U V) :
    relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k =
      let πproj : (SimplicialSpaceEtaleSite.pullbackObj π U).obj.left ⟶ U.obj.left :=
        ObjectProperty.homMk (pullback.snd (π.app U.obj.right).hom U.obj.hom.hom)
      ⟨πproj ≫ k.liftedMap,
        relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π
          (relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v) U ≪≫
        whiskerLeftIso (SpaceMap πproj.hom) k.comparison ≪≫
        (associator (SpaceMap πproj.hom) (SpaceMap k.liftedMap.hom) V.v).symm ≪≫
        whiskerRightIso (show HodgeAtoms.Stack.ofPresheafHom (πproj.hom ≫ k.liftedMap.hom) ≅
              HodgeAtoms.Stack.ofPresheafHom πproj.hom ≫ HodgeAtoms.Stack.ofPresheafHom k.liftedMap.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} πproj.hom k.liftedMap.hom).symm V.v⟩ := by
  simp only [relativeCechSquarePullbackLift_ofModels]


/-- The first component of the arbitrary-model pullback lift is the lift map
precomposed with the pullback projection. -/
theorem relativeCechSquarePullbackLift_ofModels_fst
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (π : DM ⟶ DA)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (U : TotalSite) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (k : relativeCechEtaleLift hS f hf a U V) :
    (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k).1 =
      ObjectProperty.homMk (pullback.snd (π.app U.obj.right).hom U.obj.hom.hom) ≫ k.liftedMap := by
  simp only [relativeCechSquarePullbackLift_ofModels]


set_option backward.isDefEq.respectTransparency false in
/-- Pointwise inverse arbitrary-model augmentation comparison: at a point of
the primed strictified source diagram, the inverse of
`relativeCechSquareAugmentationIso_ofModels` is the first-projection
comparison of the level map, followed by the source projection of the unit
comparison, followed by the source projection of a model fibre morphism
induced by point-compatibility. -/
theorem relativeCechSquareAugmentationIso_inv_app_aux_ofModels
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))
    {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (n : SemiSimplexCategoryᵒᵖ) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (pt : ((ofAlgSpace ((DM).obj n)).toSchPseudofunctor).obj W) :
    ∃ πinv : (((eAm n).inv ≫
          ((relativeCechSquareLevelMap comm e (Fin (n.unop.len + 1))).1) ≫
          ((relativeCechAlgebraicSpaceModels hS f hf a n).1.2.hom)).app W).toFunctor.obj pt ⟶
        ((SpaceMap (π.app n).hom).app W).toFunctor.obj pt,
      (((relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v n).symm.hom.as.app W).toNatTrans.app pt) =
        ((((relativeCechSquareLevelMap comm e (Fin (n.unop.len + 1))).2.1).inv.as.app W).toNatTrans.app
          (((eAm n).inv.app W).toFunctor.obj pt)) ≫
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)).app W).toFunctor.map
          ((((relativeCechAlgebraicSpaceModels hS f hf a n).1.2).unit.hom.as.app W).toNatTrans.app
            ((((relativeCechSquareLevelMap comm e (Fin (n.unop.len + 1))).1.app W).toFunctor.obj
              (((eAm n).inv.app W).toFunctor.obj pt)))) ≫
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)).app W).toFunctor.map
          ((((relativeCechAlgebraicSpaceModels hS f hf a n).1.2).inv.app W).toFunctor.map πinv) := by
    let A' := fun n => eAm n
    let A := fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
    let P' : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f' ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S'.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) t')
    let P : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)
    let l : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n =>
      relativeCechSquareLevelMap comm e (Fin (n.unop.len + 1))
    have hp : ∀ n, (π.app n).hom = homOfStrongTrans
        ((A' n).inv ≫ ((l n).1) ≫ ((A n).hom)) := by
      intro n
      ext W₁ x₁
      let x'₁ := (((A' n).inv.app ⟨W₁⟩).toFunctor.obj ⟨⟨x₁⟩⟩)
      let y₁ := ((((l n).1).app ⟨W₁⟩).toFunctor.obj x'₁)
      have δ₁ := (relativeCechSquareLevelMap_point comm e
        (Fin (n.unop.len + 1)) ⟨W₁⟩ x'₁).some
      let unit₁ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((A n).unit) ⟨W₁⟩)
      exact eq_of_isomorphic_model_points (A n) W₁ _ _ ((v n W₁ x₁).some ≪≫ δ₁.symm ≪≫ unit₁.app y₁)
    let π₀ : ∀ n, SpaceMap (π.app n).hom ≅ (A' n).inv ≫ ((l n).1) ≫ ((A n).hom) :=
      fun n => eqToIso (congrArg (fun m => SpaceMap m) (hp n)) ≪≫
        mapNatTransHomOfStrongTransIso ((A' n).inv ≫ ((l n).1) ≫ ((A n).hom))
    have hThetaInvApp :
        ∀ {A₀ B₀ : Scheme.{u}ᵒᵖ ⥤ Type u}
          {F₀ G₀ : SchPseudofunctor.{u}}
          (e₀ : Bicategory.Equivalence F₀ (Pseudofunctor.ofPresheaf.{u + 1} A₀))
          (d₀ : Bicategory.Equivalence G₀ (Pseudofunctor.ofPresheaf.{u + 1} B₀))
          (q₀ : F₀ ⟶ G₀)
          (p₂₀ : G₀ ⟶ X.toSchPseudofunctor)
          (p₂₀' : F₀ ⟶ X'.toSchPseudofunctor)
          (φ₀ : q₀ ≫ p₂₀ ≅ p₂₀' ≫ h')
          {α₀ : Pseudofunctor.ofPresheaf.{u + 1} A₀ ⟶ Pseudofunctor.ofPresheaf.{u + 1} B₀}
          (π₀ : α₀ ≅ e₀.inv ≫ q₀ ≫ d₀.hom)
          (y₀ : A₀.obj W.as),
        (((whiskerRightIso π₀ (d₀.inv ≫ p₂₀) ≪≫
            associator e₀.inv (q₀ ≫ d₀.hom) (d₀.inv ≫ p₂₀) ≪≫
            whiskerLeftIso e₀.inv (associator q₀ d₀.hom (d₀.inv ≫ p₂₀) ≪≫
              whiskerLeftIso q₀ ((associator d₀.hom d₀.inv p₂₀).symm ≪≫
                whiskerRightIso d₀.unit.symm p₂₀ ≪≫ leftUnitor p₂₀) ≪≫ φ₀) ≪≫
            (associator e₀.inv p₂₀' h').symm).inv.as.app W).toNatTrans.app ⟨⟨y₀⟩⟩) =
          (φ₀.inv.as.app W).toNatTrans.app ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩) ≫
            (p₂₀.app W).toFunctor.map
              ((d₀.unit.hom.as.app W).toNatTrans.app
                ((q₀.app W).toFunctor.obj ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩))) ≫
            ((d₀.inv ≫ p₂₀).app W).toFunctor.map
              ((π₀.inv.as.app W).toNatTrans.app ⟨⟨y₀⟩⟩) := by
      intro A₀ B₀ F₀ G₀ e₀ d₀ q₀ p₂₀ p₂₀' φ₀ α₀ π₀ y₀
      change ((((𝟙 _ ≫
            (((φ₀.inv.as.app W).toNatTrans.app ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩) ≫
              ((𝟙 _ ≫ (p₂₀.app W).toFunctor.map ((d₀.unit.hom.as.app W).toNatTrans.app
                  ((q₀.app W).toFunctor.obj ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩)))) ≫ 𝟙 _)) ≫
            𝟙 _)) ≫ 𝟙 _) ≫
          ((d₀.inv ≫ p₂₀).app W).toFunctor.map ((π₀.inv.as.app W).toNatTrans.app ⟨⟨y₀⟩⟩))) = _
      simp only [Category.assoc, Category.id_comp, Category.comp_id]
    refine ⟨((π₀ n).inv.as.app W).toNatTrans.app pt, ?_⟩
    exact hThetaInvApp (A' n) (A n) ((l n).1) (P n) (P' n) ((l n).2.1) (π₀ n) pt.down.as

end HodgeAtoms.Stack
