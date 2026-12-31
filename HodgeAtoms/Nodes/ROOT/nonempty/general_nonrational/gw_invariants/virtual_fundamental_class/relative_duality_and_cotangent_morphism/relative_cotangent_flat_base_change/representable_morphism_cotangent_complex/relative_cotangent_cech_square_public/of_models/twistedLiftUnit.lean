module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.atlasGeneration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.twistedLiftSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointTwisted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.objectAugmentationNaturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.liftPasting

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
/-- For twisted-lift sheaves `T` on the arbitrary-model total site, there is a map
from unprimed lifts to the direct image of `T` whose unit sends each unprimed lift to
its pullback lift. -/
theorem relativeCechSquareTwistedLift_unit_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (T : Etale ⥤ Sheaf DMTotalTopology (Type (u + 1))) (i : TwistedSectionsAm T)
    (hi : TwistedRestrictionAm T i) (hj : TwistedPostcompositionAm T i) :
    ∃ ν : UnprimedLifts ⟶ T ⋙ (Ringed π).geometric.R, LeftUnitAgreesAm(π, v, i, ν) := by
  refine ⟨{ app := fun V => ObjectProperty.homMk {
      app := fun U => TypeCat.ofHom fun x =>
        (i V (SimplicialSpaceEtaleSite.pullbackObj π U.unop)).symm
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
            U.unop V
            ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x)),
      naturality := ?_ }, naturality := ?_ }, ?_⟩
  · intro U W s
    ext x
    apply (i V (SimplicialSpaceEtaleSite.pullbackObj π W.unop)).injective
    show i V (SimplicialSpaceEtaleSite.pullbackObj π W.unop)
        ((i V (SimplicialSpaceEtaleSite.pullbackObj π W.unop)).symm
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
            W.unop V
            ((relativeCechLiftIdentification hS f hf a hX V).hom.app W
              ((((UnprimedLifts).obj V).obj.map s) x)))) =
      i V (SimplicialSpaceEtaleSite.pullbackObj π W.unop)
        (((T.obj V).obj.map
          ((SimplicialSpaceEtaleSite.pullbackFunctor π).map s.unop).op)
          ((i V (SimplicialSpaceEtaleSite.pullbackObj π U.unop)).symm
            (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
              U.unop V
              ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x))))
    rw [Equiv.apply_symm_apply]
    exact (congrArg
      (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v W.unop V)
      ((relativeCechLiftIdentification hS f hf a hX V).hom.naturality_apply s x)).trans
      ((relativeCechSquarePullbackLift_restrict_ofModels hS f hf a f' h h' comm t' Am eAm b e π v W.unop U.unop s.unop V
        ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x)).symm.trans
      ((congrArg
        (fun y => restrictTwistedAm f' h' t' Am eAm
          ((SimplicialSpaceEtaleSite.pullbackFunctor π).map s.unop) y)
        (Equiv.apply_symm_apply
          (i V (SimplicialSpaceEtaleSite.pullbackObj π U.unop))
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
            U.unop V
            ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x))).symm).trans
      (hi V ((SimplicialSpaceEtaleSite.pullbackFunctor π).map s.unop)
        ((i V (SimplicialSpaceEtaleSite.pullbackObj π U.unop)).symm
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
            U.unop V
            ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x)))).symm))
  · intro V W t
    apply Sheaf.hom_ext
    ext U x
    apply (i W (SimplicialSpaceEtaleSite.pullbackObj π U.unop)).injective
    show i W (SimplicialSpaceEtaleSite.pullbackObj π U.unop)
        ((i W (SimplicialSpaceEtaleSite.pullbackObj π U.unop)).symm
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
            U.unop W
            ((relativeCechLiftIdentification hS f hf a hX W).hom.app U
              ((((UnprimedLifts).map t).hom.app U) x)))) =
      i W (SimplicialSpaceEtaleSite.pullbackObj π U.unop)
        ((((T.map t).hom.app (op (SimplicialSpaceEtaleSite.pullbackObj π U.unop)))
          ((i V (SimplicialSpaceEtaleSite.pullbackObj π U.unop)).symm
            (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
              U.unop V
              ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x)))))
    rw [Equiv.apply_symm_apply]
    have hinv : (relativeCechLiftIdentification hS f hf a hX V).inv.app (op U.unop)
        ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x) = x := by
      simp
    have hspec := (relativeCechLiftIdentification_spec hS f hf a hX).1 t U.unop
      ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x)
    rw [hinv] at hspec
    have hL : (relativeCechLiftIdentification hS f hf a hX W).hom.app U
        ((((UnprimedLifts).map t).hom.app U) x) =
        relativeCechEtaleLiftPostcompose hS f hf a hX t
          ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x) := hspec
    rw [hL]
    have hj' := hj t (SimplicialSpaceEtaleSite.pullbackObj π U.unop)
      ((i V (SimplicialSpaceEtaleSite.pullbackObj π U.unop)).symm
        (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
          U.unop V
          ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x)))
    rw [Equiv.apply_symm_apply (i V (SimplicialSpaceEtaleSite.pullbackObj π U.unop))
      (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U.unop V
        ((relativeCechLiftIdentification hS f hf a hX V).hom.app U x))] at hj'
    rw [hj']
    refine Sigma.ext ?_ ?_
    · rw [relativeCechSquarePullbackLift_ofModels_eq, relativeCechSquarePullbackLift_ofModels_eq]
      simp only [sectionPairPostcomposition, relativeCechEtaleLiftPostcompose,
        CategoryTheory.ObjectProperty.homMk_hom, Category.assoc]
      change ((ObjectProperty.homMk (pullback.snd (π.app (unop U).obj.right).hom (unop U).obj.hom.hom) : (SimplicialSpaceEtaleSite.pullbackObj π (unop U)).obj.left ⟶ (unop U).obj.left) ≫ ((((relativeCechLiftIdentification hS f hf a hX V).hom.app U) x).liftedMap ≫ t.φ)) =
        (((ObjectProperty.homMk (pullback.snd (π.app (unop U).obj.right).hom (unop U).obj.hom.hom) : (SimplicialSpaceEtaleSite.pullbackObj π (unop U)).obj.left ⟶ (unop U).obj.left) ≫ (((relativeCechLiftIdentification hS f hf a hX V).hom.app U) x).liftedMap) ≫ t.φ)
      rw [Category.assoc]
    · rw [relativeCechSquarePullbackLift_ofModels_eq, relativeCechSquarePullbackLift_ofModels_eq]
      apply heq_of_eq
      set k' := (relativeCechLiftIdentification hS f hf a hX V).hom.app U x with hk'
      set Wpull := SimplicialSpaceEtaleSite.pullbackObj π U.unop with hWpull
      set πp := SquareProjection π U.unop with hπdef
      set e₃ := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π
        (relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v) U.unop with he₃def
      set U₀ : AlgebraicSpaceEtaleObject
          (ofAlgSpace ((DM).obj Wpull.obj.right)).toSchPseudofunctor :=
        ⟨Wpull.obj.left, SpaceMap Wpull.obj.hom.hom, (isEtaleSpaceHom_iff _).1 Wpull.property⟩ with hU₀def
      set c := associator (SpaceMap Wpull.obj.hom.hom) (AugAm Wpull.obj.right) h' with hcdef
      set pl : (Σ φ : Wpull.obj.left ⟶ V.V, ObjectAugAm Wpull ≫ h' ≅ SpaceMap φ.hom ≫ V.v) :=
        relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
          U.unop V k' with hpldef
      set z := (sectionPairPostcomposition (AugAm Wpull.obj.right ≫ h') t hX
          (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨pl.1, pl.2.symm ≪≫ c⟩ with hzdef
      ext T xExt
      have hpl : ∀ {V₀ : Etale} (k₀ : relativeCechEtaleLift hS f hf a U.unop V₀)
          (T₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (y₀ : (ofAlgSpace Wpull.obj.left).toSchPseudofunctor.obj T₀),
          (((relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π
              (relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v) U.unop ≪≫
            whiskerLeftIso (SpaceMap πp.hom) k₀.comparison ≪≫
            (associator (SpaceMap πp.hom) (SpaceMap k₀.liftedMap.hom) V₀.v).symm ≪≫
            whiskerRightIso (show HodgeAtoms.Stack.ofPresheafHom (πp.hom ≫ k₀.liftedMap.hom) ≅
                      HodgeAtoms.Stack.ofPresheafHom πp.hom ≫ HodgeAtoms.Stack.ofPresheafHom k₀.liftedMap.hom from
                    CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} πp.hom k₀.liftedMap.hom).symm V₀.v).hom.as.app T₀).toNatTrans.app y₀) =
            ((e₃.hom.as.app T₀).toNatTrans.app y₀) ≫
              ((k₀.comparison.hom.as.app T₀).toNatTrans.app
                ⟨⟨πp.hom.app T₀.as y₀.down.as⟩⟩) := by
        intro V₀ k₀ T₀ y₀
        have hid :
            (((Pseudofunctor.ofPresheafMapComp πp.hom k₀.liftedMap.hom).inv.as.app
                T₀).toNatTrans.app y₀) =
              𝟙 (((SpaceMap (πp ≫ k₀.liftedMap).hom).app T₀).toFunctor.obj y₀) := by
          have hDiscrete {P : Scheme.{u}ᵒᵖ ⥤ Type u}
              (W₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
              {x₀ y₁ : (Pseudofunctor.ofPresheaf.{u + 1} P).obj W₀}
              (a b : x₀ ⟶ y₁) : a = b := by
            rcases a with ⟨a⟩
            rcases b with ⟨b⟩
            rfl
          exact hDiscrete T₀ _ _
        change ((e₃.hom.as.app T₀).toNatTrans.app y₀) ≫
            ((k₀.comparison.hom.as.app T₀).toNatTrans.app
              (((SpaceMap πp.hom).app T₀).toFunctor.obj y₀)) ≫
            𝟙 _ ≫ (V₀.v.app T₀).toFunctor.map
              (((Pseudofunctor.ofPresheafMapComp πp.hom k₀.liftedMap.hom).inv.as.app
                  T₀).toNatTrans.app y₀) =
          ((e₃.hom.as.app T₀).toNatTrans.app y₀) ≫
            ((k₀.comparison.hom.as.app T₀).toNatTrans.app
              ⟨⟨πp.hom.app T₀.as y₀.down.as⟩⟩)
        have hmap := (congrArg (V₀.v.app T₀).toFunctor.map hid).trans
          (CategoryTheory.Functor.map_id _ _)
        exact congrArg (((e₃.hom.as.app T₀).toNatTrans.app y₀) ≫ ·)
          ((congrArg (((k₀.comparison.hom.as.app T₀).toNatTrans.app
              (((SpaceMap πp.hom).app T₀).toFunctor.obj y₀)) ≫ ·)
            ((Category.id_comp _).trans hmap)).trans (Category.comp_id _))
      have hpost_app : ∀ (k₀ : relativeCechEtaleLift hS f hf a U.unop V)
          (T₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (x₀ : U.unop.obj.left.obj.obj T₀.as),
          (((relativeCechEtaleLiftPostcompose hS f hf a hX t k₀).comparison.hom.as.app
              T₀).toNatTrans.app ⟨⟨x₀⟩⟩) =
            ((k₀.comparison.hom.as.app T₀).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
              (t.α T₀.as (k₀.liftedMap.hom.app T₀.as x₀)).hom := by
        intro k₀ T₀ x₀
        rfl
      have hsinv : ∀ (T₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (y₀ : (ofAlgSpace Wpull.obj.left).toSchPseudofunctor.obj T₀),
          (((pl.2.symm ≪≫ c).inv.as.app T₀).toNatTrans.app y₀) =
            ((c.inv.as.app T₀).toNatTrans.app y₀) ≫
              ((pl.2.hom.as.app T₀).toNatTrans.app y₀) := fun _ _ => rfl
      have hz_inv : ∀ (T₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (y₀ : (ofAlgSpace Wpull.obj.left).toSchPseudofunctor.obj T₀),
          ((z.2.inv.as.app T₀).toNatTrans.app y₀) =
            (((pl.2.symm ≪≫ c).inv.as.app T₀).toNatTrans.app y₀) ≫
              (t.α T₀.as (pl.1.hom.app T₀.as y₀.down.as)).hom :=
        fun _ _ => rfl
      have hz_hom : ∀ (T₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (y₀ : (ofAlgSpace Wpull.obj.left).toSchPseudofunctor.obj T₀),
          ((((⟨z.1, c ≪≫ z.2.symm⟩ :
              Σ φ : Wpull.obj.left ⟶ W.V, ObjectAugAm Wpull ≫ h' ≅ SpaceMap φ.hom ≫ W.v)).2.hom.as.app T₀).toNatTrans.app y₀) =
            (((c.hom.as.app T₀).toNatTrans.app y₀) ≫
                ((c.inv.as.app T₀).toNatTrans.app y₀)) ≫
              ((pl.2.hom.as.app T₀).toNatTrans.app y₀) ≫
              (t.α T₀.as (pl.1.hom.app T₀.as y₀.down.as)).hom := by
        intro T₀ y₀
        change ((c.hom.as.app T₀).toNatTrans.app y₀) ≫
            ((z.2.inv.as.app T₀).toNatTrans.app y₀) = _
        rw [hz_inv, hsinv]
        simp only [Category.assoc]
      have hc : ∀ (T₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (y₀ : (ofAlgSpace Wpull.obj.left).toSchPseudofunctor.obj T₀),
          ((c.hom.as.app T₀).toNatTrans.app y₀) ≫
            ((c.inv.as.app T₀).toNatTrans.app y₀) = 𝟙 _ :=
        fun T₀ y₀ => congrArg (fun m => (m.as.app T₀).toNatTrans.app y₀) c.hom_inv_id
      have hpl' : ∀ (T₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (y₀ : (ofAlgSpace Wpull.obj.left).toSchPseudofunctor.obj T₀),
          HEq ((pl.2.hom.as.app T₀).toNatTrans.app y₀)
            (((e₃.hom.as.app T₀).toNatTrans.app y₀) ≫
              ((k'.comparison.hom.as.app T₀).toNatTrans.app
                ⟨⟨πp.hom.app T₀.as y₀.down.as⟩⟩)) :=
        fun T₀ y₀ => by
          rw [hpldef, relativeCechSquarePullbackLift_ofModels_eq]
          exact heq_of_eq (hpl k' T₀ y₀)
      have hα : pl.1 = πp ≫ k'.liftedMap := by
        rw [hpldef, relativeCechSquarePullbackLift_ofModels_fst]
      set pairπ : (Σ φ : Wpull.obj.left ⟶ V.V, ObjectAugAm Wpull ≫ h' ≅ SpaceMap φ.hom ≫ V.v) :=
        ⟨πp ≫ k'.liftedMap,
          e₃ ≪≫ whiskerLeftIso (SpaceMap πp.hom) k'.comparison ≪≫
            (associator (SpaceMap πp.hom) (SpaceMap k'.liftedMap.hom) V.v).symm ≪≫
            whiskerRightIso (show HodgeAtoms.Stack.ofPresheafHom (πp.hom ≫ k'.liftedMap.hom) ≅
                      HodgeAtoms.Stack.ofPresheafHom πp.hom ≫ HodgeAtoms.Stack.ofPresheafHom k'.liftedMap.hom from
                    CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} πp.hom k'.liftedMap.hom).symm V.v⟩ with hpairdef
      have hpair_eq : pairπ = pl := by
        rw [hpairdef, hpldef, relativeCechSquarePullbackLift_ofModels_eq]
      have hSPC : (sectionPairPostcomposition (AugAm Wpull.obj.right ≫ h') t hX
            (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨pairπ.1, pairπ.2.symm ≪≫ c⟩ = z :=
        (congrArg (fun w => (sectionPairPostcomposition (AugAm Wpull.obj.right ≫ h') t hX
            (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨w.1, w.2.symm ≪≫ c⟩) hpair_eq).trans hzdef.symm
      show _ = ((c ≪≫ ((sectionPairPostcomposition (AugAm Wpull.obj.right ≫ h') t hX
            (algebraicSpace_isDeligneMumford _)).hom.app (op U₀) ⟨pairπ.1, pairπ.2.symm ≪≫ c⟩).2.symm).hom.as.app T).toNatTrans.app xExt
      apply eq_of_heq
      refine HEq.trans (b := (((c.hom.as.app T).toNatTrans.app xExt) ≫
            ((c.inv.as.app T).toNatTrans.app xExt)) ≫
          ((pl.2.hom.as.app T).toNatTrans.app xExt) ≫
          (t.α T.as (pl.1.hom.app T.as xExt.down.as)).hom) ?_
        (HEq.trans (heq_of_eq (hz_hom T xExt).symm) ?_)
      · rw [hpl, hpost_app, hc, Category.id_comp, ← Category.assoc]
        congr 1 <;> first
          | exact (hpl' T xExt).symm
          | exact rfl
          | (rw [hα]; exact HEq.rfl)
          | (rw [hα]; rfl)
          | (simp only [HodgeAtoms.Stack.ofPresheafHom]; exact rfl)
      · rw [hSPC]
  · intro V U k
    have hk : (relativeCechLiftIdentification hS f hf a hX V).hom.app (op U)
        ((relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k) = k := by
      simp
    change i V (SimplicialSpaceEtaleSite.pullbackObj π U)
        ((i V (SimplicialSpaceEtaleSite.pullbackObj π U)).symm
          (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V
            ((relativeCechLiftIdentification hS f hf a hX V).hom.app (op U)
              ((relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k)))) = _
    rw [hk]
    exact Equiv.apply_symm_apply _ _

/-- The left composite inverse image of sheafified representables is identified
with the twisted-lift sheaves `T`, compatibly with the pullback lifts. -/
theorem relativeCechSquareTwistedLift_leftIso_ofModels {π : DM ⟶ DA}
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (T : Etale ⥤ Sheaf DMTotalTopology (Type (u + 1))) (i : TwistedSectionsAm T)
    (hi : TwistedRestrictionAm T i) (hj : TwistedPostcompositionAm T i) :
    ∃ l : (EtaleYoneda ⋙ ((ε).comp (Ringed π)).geometric.L) ≅ T,
      ∀ (V : Etale) (U : TotalSite) (k : relativeCechEtaleLift hS f hf a U V),
        let ν := ((Ringed π).geometric.adj.homEquiv _ _) (l.hom.app V)
        i V (SimplicialSpaceEtaleSite.pullbackObj π U)
          (ν.hom.app (op U)
            ((relativeCechLiftIdentification hS f hf a hX V).inv.app (op U) k)) =
          relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V k := by
  obtain ⟨ν, hν⟩ := relativeCechSquareTwistedLift_unit_ofModels hX hS f hf a f' h h' comm t' Am eAm b e v T i hi hj
  let g := (Ringed π).geometric
  let l : (EtaleYoneda ⋙ ((ε).comp (Ringed π)).geometric.L) ⟶ T :=
    Functor.whiskerRight ν g.L ≫ Functor.whiskerLeft T g.adj.counit
  have hl (V : Etale) : l.app V =
      (g.adj.homEquiv ((UnprimedLifts).obj V) (T.obj V)).symm (ν.app V) :=
    (g.adj.homEquiv_counit ((UnprimedLifts).obj V) (T.obj V) (ν.app V)).symm
  letI (V : Etale) : IsIso (l.app V) := by
    rw [hl]
    exact relativeCechSquareTwistedLift_transpose_isIso_ofModels hX hS f hf a f' h h' comm t' Am eAm b e v T i hi ν hν V
  letI : IsIso l := NatIso.isIso_of_isIso_app l
  refine ⟨asIso l, ?_⟩
  intro V U k
  let adj := g.adj.homEquiv ((UnprimedLifts).obj V) (T.obj V)
  have htrans : adj (l.app V) = ν.app V :=
    (congrArg adj (hl V)).trans (adj.apply_symm_apply (ν.app V))
  change i V _ ((adj (l.app V)).hom.app (op U) _) = _
  rw [htrans]
  exact hν V U k

end ArbitrarySource

end HodgeAtoms.Stack
