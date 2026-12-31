module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.chartPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.augmentationIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.etaleObjectAugmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.pointFst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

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

set_option backward.isDefEq.respectTransparency false in
/-- Point formula for the restriction of an arbitrary-model pullback lift along
a map from a chart of the same degree: its comparison at a point is the inverse
first projection of any comparison of atlas points, followed by the comparison
of the original lift. -/
theorem restrictedCell_ofModels
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    (π : DM ⟶ DA)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (U : TotalSite) (Bl : AlgSpace.{u}) (Bh : Bl ⟶ (DM).obj U.obj.right)
    (hBh : IsEtaleSpaceHom Bh)
    (r : (⟨⟨Bl, U.obj.right, Bh⟩, hBh⟩ : DMTotalSite) ⟶ SimplicialSpaceEtaleSite.pullbackObj π U)
    (V : Etale) (K : relativeCechEtaleLift hS f hf a U V)
    (T : Scheme.{u}ᵒᵖ) (x : Bl.obj.obj T) :
    let y := (SquareProjection π U).hom.app T (r.hom.left.hom.app T x)
    let u := (((relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2.inv.app ⟨T⟩).toFunctor.obj
      ⟨⟨U.obj.hom.hom.app T y⟩⟩)
    let z := (((eAm U.obj.right).inv.app ⟨T⟩).toFunctor.obj ⟨⟨Bh.hom.app T x⟩⟩)
    let R := restrictTwistedAm f' h' t' Am eAm r
      (relativeCechSquarePullbackLift_ofModels hS f f' hf h h' comm a t' Am eAm b e π v U V K)
    Nonempty (u ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1}
        comm e (Fin (U.obj.right.unop.len + 1)) ⟨T⟩ z) ∧
    ∀ δ : u ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1}
        comm e (Fin (U.obj.right.unop.len + 1)) ⟨T⟩ z,
      R.1.hom.app T x = K.liftedMap.hom.app T y ∧
      HEq ((R.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
        (δ.inv.fst ≫ (K.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) := by
  intro y u z R
  let n := U.obj.right
  let B : DMTotalSite := ⟨⟨Bl, n, Bh⟩, hBh⟩
  let x' := r.hom.left.hom.app T x
  let G := (h'.app ⟨T⟩).toFunctor
  let A := (Aug n).app ⟨T⟩
  let D := (AugAm n).app ⟨T⟩
  let y₀ := Bh.hom.app T x
  have vertical : ∃ j : (⟨⟨y₀⟩⟩ :
        (ofAlgSpace ((DM).obj n)).toSchPseudofunctor.obj ⟨T⟩) ⟶
        ⟨⟨(SimplicialSpaceEtaleSite.pullbackObj π U).obj.hom.hom.app T x'⟩⟩,
      ((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
        D.toFunctor.map j := by
    have unique (n : SemiSimplexCategoryᵒᵖ) (s t : n ⟶ n) : s = t := by
      apply Quiver.Hom.unop_inj
      apply SemiSimplexCategory.homEquiv.injective
      let i := SemiSimplexCategory.homEquiv s.unop
      let j := SemiSimplexCategory.homEquiv t.unop
      let ei : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) :=
        OrderIso.ofSurjective i (Finite.surjective_of_injective i.injective)
      let ej : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) :=
        OrderIso.ofSurjective j (Finite.surjective_of_injective j.injective)
      apply RelEmbedding.ext
      intro x
      exact (OrderIso.ofSurjective_apply i _ x).symm.trans
        ((congrArg (fun f : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) => f x)
          (Subsingleton.elim ei ej)).trans (OrderIso.ofSurjective_apply j _ x))
    let iB : B ⟶ B := 𝟙 B
    have hi : r.hom.right = iB.hom.right := unique n _ _
    let ξ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm (𝟙 B)) ⟨T⟩)).app ⟨⟨x⟩⟩
    let val := fun s : B ⟶ B =>
      ((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm s).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩
    have hid : val (𝟙 B) = 𝟙 _ := by
      have ht := relativeCechEtaleAugmentationNaturality_ofModels_comp_app f' t' Am eAm
        (𝟙 B) (𝟙 B) ⟨T⟩ ⟨⟨x⟩⟩
      have hv : ∀ s : B ⟶ B, s = 𝟙 B → HEq (val s) (val (𝟙 B)) := by
        rintro _ rfl
        exact HEq.rfl
      have hh : val (𝟙 B) ≫ val (𝟙 B) = val (𝟙 B) :=
        ht.symm.trans (eq_of_heq (hv _ (Category.id_comp _)))
      have hx : ξ.hom = val (𝟙 B) := by
        simp only [ξ, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rfl
      apply (Iso.cancel_iso_hom_left ξ _ _).mp
      rw [hx]
      exact hh.trans (Category.comp_id _).symm
    obtain ⟨k₀, hk₀⟩ := relativeCechEtaleAugmentationNaturality_ofModels_app f' t' Am eAm
      iB ⟨T⟩ x
    obtain ⟨k₁, hk₁⟩ := relativeCechEtaleAugmentationNaturality_ofModels_app f' t' Am eAm
      r ⟨T⟩ x
    let w := (SimplicialSpaceEtaleSite.pullbackObj π U).obj.hom.hom.app T x'
    let M := (ofAlgSpace ((DM).obj n)).toSchPseudofunctor.obj ⟨T⟩
    let N := fun t : n ⟶ n => relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm t
    have h₀ : 𝟙 (D.toFunctor.obj ⟨⟨y₀⟩⟩) =
        (((N iB.hom.right).inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y₀⟩⟩) ≫ D.toFunctor.map k₀ :=
      hid.symm.trans hk₀
    have step : ∀ (t : n ⟶ n), t = iB.hom.right →
        ∀ (k' : (⟨⟨((DM).map t).hom.app T y₀⟩⟩ : M) ⟶ ⟨⟨w⟩⟩),
        ∃ j : (⟨⟨y₀⟩⟩ : M) ⟶ ⟨⟨w⟩⟩,
          (((N t).inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y₀⟩⟩) ≫ D.toFunctor.map k' =
            D.toFunctor.map j := by
      rintro _ rfl k'
      have hy := Discrete.eq_of_hom k₀
      let j : (⟨⟨y₀⟩⟩ : M) ⟶ ⟨⟨w⟩⟩ := eqToHom
        (congrArg (fun w => (⟨⟨w⟩⟩ : M)) hy.symm) ≫ k'
      have hj : k₀ ≫ j = k' := Subsingleton.elim _ _
      refine ⟨j, ?_⟩
      erw [← hj, D.toFunctor.map_comp, ← Category.assoc, ← h₀, Category.id_comp]
    obtain ⟨j, hj⟩ := step _ hi k₁
    exact ⟨j, hk₁.trans hj⟩
  obtain ⟨j, hj⟩ := vertical
  let θ := relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
  let E := relativeCechObjectAugmentationIso_ofModels hS f f' hf h' a t' Am eAm π θ U
  obtain ⟨i, hi⟩ := relativeCechObjectAugmentationIso_ofModels_app (hS := hS) (f := f) (f' := f')
    (hf := hf) (h' := h') (a := a) (t' := t') (Am := Am) (eAm := eAm) π θ U ⟨T⟩ ⟨⟨x'⟩⟩
  let t := whiskerRightIso (relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r) h' ≪≫
    associator (SpaceMap r.hom.left.hom)
      (ObjectAugAm (SimplicialSpaceEtaleSite.pullbackObj π U)) h'
  have ht : (t.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ = G.map (D.toFunctor.map j) := by
    change G.map (((relativeCechEtaleAugmentationNaturality_ofModels f' t' Am eAm r).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫ 𝟙 _ = _
    rw [hj, Category.comp_id]
  have hP : R = restrictTwistedAm f' h' t' Am eAm r
      ⟨SquareProjection π U ≫ K.liftedMap,
        pasteLiftComparison(SquareProjection π U, K.liftedMap, E, K.comparison, V.v)⟩ :=
    congrArg (fun s => restrictTwistedAm f' h' t' Am eAm r s)
      (relativeCechSquarePullbackLift_ofModels_eq hS f f' hf h h' comm a t' Am eAm b e π v U V K)
  let X₀ := (ofAlgSpace ((DA).obj n)).toSchPseudofunctor.obj ⟨T⟩
  let Y₀ := (ofAlgSpace ((DM).obj n)).toSchPseudofunctor.obj ⟨T⟩
  let P₀ := ((SpaceMap (π.app n).hom).app ⟨T⟩).toFunctor
  have key : ∀ {y₁ : Y₀} {x₁ : X₀} (j' : (⟨⟨y₀⟩⟩ : Y₀) ⟶ y₁) (i' : P₀.obj y₁ ⟶ x₁),
      Nonempty (((relativeCechAlgebraicSpaceModels hS f hf a n).1.2.inv.app ⟨T⟩).toFunctor.obj x₁ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e (Fin (n.unop.len + 1)) ⟨T⟩ z) ∧
      ∀ δ' : ((relativeCechAlgebraicSpaceModels hS f hf a n).1.2.inv.app ⟨T⟩).toFunctor.obj x₁ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e (Fin (n.unop.len + 1)) ⟨T⟩ z,
        G.map (D.toFunctor.map j') ≫ ((θ n).inv.as.app ⟨T⟩).toNatTrans.app y₁ ≫
          A.toFunctor.map i' =
          eqToHom (relativeCechSquarePoint_fst comm e (Fin (n.unop.len + 1)) ⟨T⟩ z).symm ≫
            δ'.inv.fst := by
    intro y₁ x₁ j' i'
    have ey : (⟨⟨y₀⟩⟩ : Y₀) = y₁ := ULift.ext (IsDiscrete.eq_of_hom
      (show (Discrete.mk y₀) ⟶ y₁.down from j'))
    subst y₁
    have ex : P₀.obj ⟨⟨y₀⟩⟩ = x₁ := ULift.ext (IsDiscrete.eq_of_hom
      (show (P₀.obj ⟨⟨y₀⟩⟩).down ⟶ x₁.down from i'))
    subst x₁
    obtain ⟨δ⟩ := v n T y₀
    refine ⟨⟨δ⟩, fun δ' => ?_⟩
    erw [show j' = 𝟙 _ from Subsingleton.elim _ _, show i' = 𝟙 _ from Subsingleton.elim _ _,
      D.toFunctor.map_id, G.map_id, A.toFunctor.map_id, Category.id_comp, Category.comp_id]
    let η := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (θ n) ⟨T⟩)).app ⟨⟨y₀⟩⟩
    have heq : ∀ {A₁ B₁ C₁ : Type (u + 1)} [Category.{u} A₁] [Category.{u} B₁]
        [Category.{u} C₁] {F₁ : A₁ ⥤ C₁} {G₁ : B₁ ⥤ C₁}
        {P Q : CategoricalPullback F₁ G₁} (h : P = Q),
        (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := by
      intro A₁ B₁ C₁ _ _ _ F₁ G₁ P Q h
      subst h
      rfl
    have hη : η.hom = δ'.hom.fst ≫
        eqToHom (relativeCechSquarePoint_fst comm e (Fin (n.unop.len + 1)) ⟨T⟩ z) := by
      simp only [η, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      refine (relativeCechSquareAugmentationIso_ofModels_app (hS := hS) (f := f) (f' := f')
        (hf := hf) (h := h) (h' := h') (comm := comm) (a := a) (t' := t') (Am := Am)
        (eAm := eAm) (b := b) (e := e) (π := π) (v := v) (n := n) (W := T) (y := y₀)
        (κ := δ' ≪≫ eqToIso (relativeCechSquarePoint_eq comm e (Fin (n.unop.len + 1)) ⟨T⟩ z))).trans ?_
      exact congrArg (δ'.hom.fst ≫ ·)
        (heq (relativeCechSquarePoint_eq comm e (Fin (n.unop.len + 1)) ⟨T⟩ z))
    have hη' : η.inv = ((θ n).inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y₀⟩⟩ := by
      simp only [η, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    refine hη'.symm.trans (Iso.inv_ext ?_)
    rw [hη]
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg CategoricalPullback.Hom.fst δ'.hom_inv_id
  obtain ⟨ne, hδ⟩ := key j i
  refine ⟨ne, fun δ => ?_⟩
  rw [hP]
  refine ⟨rfl, ?_⟩
  have hR : ((restrictTwistedAm f' h' t' Am eAm r
      ⟨SquareProjection π U ≫ K.liftedMap,
        pasteLiftComparison(SquareProjection π U, K.liftedMap, E, K.comparison, V.v)⟩).2.hom.as.app
          ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      (t.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
        (E.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x'⟩⟩ ≫
          (K.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ :=
    (pasteLiftComparison_app r.hom.left (SquareProjection π U ≫ K.liftedMap) t _ ⟨T⟩ ⟨⟨x⟩⟩).trans
      (congrArg ((t.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫ ·)
        (pasteLiftComparison_app (SquareProjection π U) K.liftedMap E K.comparison ⟨T⟩ ⟨⟨x'⟩⟩))
  have h2 : (t.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
        (E.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x'⟩⟩ ≫
          (K.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ =
      eqToHom (relativeCechSquarePoint_fst comm e (Fin (n.unop.len + 1)) ⟨T⟩ z).symm ≫
        δ.inv.fst ≫ (K.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ := by
    erw [ht, hi, ← Category.assoc (eqToHom _), ← hδ δ]
    simp only [Category.assoc]
    rfl
  exact (heq_of_eq (hR.trans h2)).trans (eqToHom_comp_heq _ _)

end ArbitrarySource

end HodgeAtoms.Stack
