module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.degreePastingRhs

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

/-- Left-hand side of the degree pasting equation: the primed unit comparison
followed by the inverse degreewise comparison at the reindexed point, expanded
through the level-map and unit comparisons. -/
theorem relativeCechSquareAugmentationIso_degreePasting_lhs_ofModels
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
    {i j : SemiSimplexCategoryᵒᵖ} (ρ : i ⟶ j)
    (θ : ∀ n, SpaceMap (π.app n).hom ≫ Aug n ≅ (relativeCechSourceAugmentation_ofModels f' t' Am eAm n) ≫ h')
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((ofAlgSpace ((DM).obj i)).toSchPseudofunctor).obj W)
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (hθ : θ = relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v) :
    let A' := fun n => eAm n;
    let A := fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2;
    let P' : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f' ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S'.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) t');
    let P : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map);
    let l : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n => relativeCechSquareLevelMap comm e (Fin (n.unop.len + 1));
    let R' := relativeCechReindex.{u + 1, u, u, u + 1}
        (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map ρ.unop k)
        f' t';
    let R := relativeCechReindex.{u + 1, u, u, u + 1}
        (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map ρ.unop k)
        f a.map;
    let x' := ((A' i).inv.app W).toFunctor.obj x;
    let y := ((l i).1.app W).toFunctor.obj x';
    let gx := ((SpaceMap ((DM).map ρ).hom).app W).toFunctor.obj x;
    let zgx := ((A' j).inv.app W).toFunctor.obj gx;
    let z := ((SpaceMap (π.app i).hom).app W).toFunctor.obj x;
    let Rx' := ((R'.app W).toFunctor.obj) x';
    ∀ (πinv_j : (((A' j).inv ≫ (l j).1 ≫ (A j).hom).app W).toFunctor.obj gx ⟶
        ((SpaceMap (π.app j).hom).app W).toFunctor.obj gx) (Ψ' : ((l j).1.app W).toFunctor.obj Rx' ≅ (R.app W).toFunctor.obj y),
    (hE1 : (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm ρ).inv.as.app W).toNatTrans.app x) =
        ((P' j).app W).toFunctor.map (((A' j).unit.hom.as.app W).toNatTrans.app Rx')) → (hE3 : (((relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v j).symm.hom.as.app W).toNatTrans.app gx) =
        ((((l j).2.1).inv.as.app W).toNatTrans.app zgx) ≫
          ((P j).app W).toFunctor.map ((((A j).unit.hom.as.app W).toNatTrans.app (((l j).1.app W).toFunctor.obj zgx))) ≫
          ((P j).app W).toFunctor.map (((A j).inv.app W).toFunctor.map πinv_j)) → (hΨ'_fst : ((P j).app W).toFunctor.map Ψ'.hom =
        (((l j).2.1).hom.as.app W).toNatTrans.app Rx' ≫
          (((l i).2.1).inv.as.app W).toNatTrans.app x') →
    ((h'.app W).toFunctor.map
          (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm ρ).inv.as.app W).toNatTrans.app x) ≫
        (((θ j).symm.hom.as.app W).toNatTrans.app gx)) =
        ((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((R.app W).toFunctor.obj) y)) ≫
          ((P j).app W).toFunctor.map
            (((A j).inv.app W).toFunctor.map
              ((((A j).hom.app W).toFunctor.mapIso Ψ').inv ≫
                (((A j).hom.app W).toFunctor.map
                  (((l j).1.app W).toFunctor.map
                    (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
                πinv_j)) := by
    intro A' A P' P l R' R x' y gx zgx z Rx'
    intro πinv_j Ψ' hE1 hE3 hΨ'_fst
    have hUnitNat :
        ∀ {B₀ : Scheme.{u}ᵒᵖ ⥤ Type u} {F₀ : SchPseudofunctor.{u}}
          (e₀ : Bicategory.Equivalence F₀ (Pseudofunctor.ofPresheaf.{u + 1} B₀))
          {a₀ b₀ : F₀.obj W} (α₀ : a₀ ⟶ b₀),
          α₀ ≫ (e₀.unit.hom.as.app W).toNatTrans.app b₀ =
            (e₀.unit.hom.as.app W).toNatTrans.app a₀ ≫
              (e₀.inv.app W).toFunctor.map ((e₀.hom.app W).toFunctor.map α₀) := by
      intro B₀ F₀ e₀ a₀ b₀ α₀
      have h := (e₀.unit.hom.as.app W).toNatTrans.naturality α₀
      exact h
    have hφj : (((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫
        (((l j).2.1).hom.as.app W).toNatTrans.app Rx' = 𝟙 _ := by
      have h := congrArg (fun μ => (μ.as.app W).toNatTrans.app Rx')
        ((l j).2.1.inv_hom_id)
      change (((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫
          (((l j).2.1).hom.as.app W).toNatTrans.app Rx' = 𝟙 _ at h
      exact h
    have hstar0 : (((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫
        ((P j).app W).toFunctor.map Ψ'.hom =
        (((l i).2.1).inv.as.app W).toNatTrans.app x' := by
      have s1 := congrArg ((((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫ ·) hΨ'_fst
      have s2 := congrArg (· ≫ (((l i).2.1).inv.as.app W).toNatTrans.app x') hφj
      exact s1.trans ((Category.assoc _ _ _).symm.trans
        (s2.trans (Category.id_comp _)))
    have hunitΨ := hUnitNat (A j) Ψ'.hom
    have hstar : ((((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((l j).1.app W).toFunctor.obj Rx'))) ≫
        ((P j).app W).toFunctor.map
          (((A j).inv.app W).toFunctor.map
            (((A j).hom.app W).toFunctor.map Ψ'.hom)) =
        (((l i).2.1).inv.as.app W).toNatTrans.app x' ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((R.app W).toFunctor.obj) y)) := by
      have e2 : ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((l j).1.app W).toFunctor.obj Rx')) ≫
          ((P j).app W).toFunctor.map
            (((A j).inv.app W).toFunctor.map
              (((A j).hom.app W).toFunctor.map Ψ'.hom)) =
          ((P j).app W).toFunctor.map Ψ'.hom ≫
            ((P j).app W).toFunctor.map
              (((A j).unit.hom.as.app W).toNatTrans.app
                (((R.app W).toFunctor.obj) y)) :=
        (CategoryTheory.Functor.map_comp _ _ _).symm.trans
          ((congrArg ((P j).app W).toFunctor.map hunitΨ.symm).trans
            (CategoryTheory.Functor.map_comp _ _ _))
      exact (Category.assoc _ _ _).trans
        ((congrArg ((((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫ ·) e2).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((P j).app W).toFunctor.map
              (((A j).unit.hom.as.app W).toNatTrans.app
                (((R.app W).toFunctor.obj) y))) hstar0)))
    have hφnat : (h'.app W).toFunctor.map
          (((P' j).app W).toFunctor.map
            (((A' j).unit.hom.as.app W).toNatTrans.app Rx')) ≫
        (((l j).2.1).inv.as.app W).toNatTrans.app zgx =
        (((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫
          ((P j).app W).toFunctor.map
            (((l j).1.app W).toFunctor.map
              (((A' j).unit.hom.as.app W).toNatTrans.app Rx')) := by
      exact (((l j).2.1).inv.as.app W).toNatTrans.naturality
        (((A' j).unit.hom.as.app W).toNatTrans.app Rx')
    have hunitLj := hUnitNat (A j)
      (((l j).1.app W).toFunctor.map
        (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))
    have hunitLj' : (((l j).1.app W).toFunctor.map
          (((A' j).unit.hom.as.app W).toNatTrans.app Rx')) ≫
        (((A j).unit.hom.as.app W).toNatTrans.app
          (((l j).1.app W).toFunctor.obj zgx)) ≫
        ((A j).inv.app W).toFunctor.map πinv_j =
        (((A j).unit.hom.as.app W).toNatTrans.app
          (((l j).1.app W).toFunctor.obj Rx')) ≫
        ((A j).inv.app W).toFunctor.map
          (((A j).hom.app W).toFunctor.map
            (((l j).1.app W).toFunctor.map
              (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
        ((A j).inv.app W).toFunctor.map πinv_j :=
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((A j).inv.app W).toFunctor.map πinv_j) hunitLj).trans
          (Category.assoc _ _ _)))
    have hγ₀eq : ((A j).hom.app W).toFunctor.map Ψ'.hom ≫
          ((((A j).hom.app W).toFunctor.mapIso Ψ').inv ≫
            (((A j).hom.app W).toFunctor.map
              (((l j).1.app W).toFunctor.map
                (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
            πinv_j) =
        (((A j).hom.app W).toFunctor.map
          (((l j).1.app W).toFunctor.map
            (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
          πinv_j := by
      have s1 := congrArg (· ≫ ((((A j).hom.app W).toFunctor.map
            (((l j).1.app W).toFunctor.map
              (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫ πinv_j))
        (Iso.hom_inv_id (((A j).hom.app W).toFunctor.mapIso Ψ'))
      exact (Category.assoc _ _ _).symm.trans
        (s1.trans (Category.id_comp _))
    have hstarn : (((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((l j).1.app W).toFunctor.obj Rx')) ≫
          ((P j).app W).toFunctor.map
            (((A j).inv.app W).toFunctor.map
              (((A j).hom.app W).toFunctor.map Ψ'.hom)) =
        ((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((R.app W).toFunctor.obj) y)) := by
      erw [← Category.assoc]
      exact hstar
    have step1 : ((h'.app W).toFunctor.map (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm ρ).inv.as.app W).toNatTrans.app x) ≫ (((θ j).symm.hom.as.app W).toNatTrans.app gx)) =
        ((h'.app W).toFunctor.map
        (((P' j).app W).toFunctor.map
        (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
        ((((l j).2.1).inv.as.app W).toNatTrans.app zgx ≫
        ((P j).app W).toFunctor.map
        (((A j).unit.hom.as.app W).toNatTrans.app
        (((l j).1.app W).toFunctor.obj zgx))) ≫
        ((P j).app W).toFunctor.map
        (((A j).inv.app W).toFunctor.map
        πinv_j)
      := by
            rw [hθ]
            erw [hE1, hE3]
            repeat erw [Category.assoc]
            try rfl
    have step2 : ((h'.app W).toFunctor.map (((P' j).app W).toFunctor.map (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫ ((((l j).2.1).inv.as.app W).toNatTrans.app zgx ≫ ((P j).app W).toFunctor.map (((A j).unit.hom.as.app W).toNatTrans.app (((l j).1.app W).toFunctor.obj zgx))) ≫ ((P j).app W).toFunctor.map (((A j).inv.app W).toFunctor.map πinv_j) =
        (((((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫
        ((P j).app W).toFunctor.map
        (((l j).1.app W).toFunctor.map
        (((A' j).unit.hom.as.app W).toNatTrans.app Rx')))) ≫
        ((P j).app W).toFunctor.map
        (((A j).unit.hom.as.app W).toNatTrans.app
        (((l j).1.app W).toFunctor.obj zgx)) ≫
        ((P j).app W).toFunctor.map
        (((A j).inv.app W).toFunctor.map
        πinv_j)
      := by
            conv_lhs => erw [← Category.assoc, ← Category.assoc, hφnat]
            repeat erw [Category.assoc]
    have step3 : (((((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫ ((P j).app W).toFunctor.map (((l j).1.app W).toFunctor.map (((A' j).unit.hom.as.app W).toNatTrans.app Rx')))) ≫ ((P j).app W).toFunctor.map (((A j).unit.hom.as.app W).toNatTrans.app (((l j).1.app W).toFunctor.obj zgx)) ≫ ((P j).app W).toFunctor.map (((A j).inv.app W).toFunctor.map πinv_j) =
        ((((l j).2.1).inv.as.app W).toNatTrans.app Rx') ≫
        ((P j).app W).toFunctor.map
        (((A j).unit.hom.as.app W).toNatTrans.app
        (((l j).1.app W).toFunctor.obj Rx')) ≫
        ((P j).app W).toFunctor.map
        (((A j).inv.app W).toFunctor.map
        ((((A j).hom.app W).toFunctor.map
        (((l j).1.app W).toFunctor.map
        (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
        πinv_j))
      := by
            conv_lhs => erw [Category.assoc, ← Functor.map_comp,
              ← Functor.map_comp, hunitLj', Functor.map_comp]
            conv_lhs =>
              arg 2
              arg 2
              erw [← Functor.map_comp]
            rfl
    have step4 : ((((l j).2.1).inv.as.app W).toNatTrans.app Rx') ≫ ((P j).app W).toFunctor.map (((A j).unit.hom.as.app W).toNatTrans.app (((l j).1.app W).toFunctor.obj Rx')) ≫ ((P j).app W).toFunctor.map (((A j).inv.app W).toFunctor.map ((((A j).hom.app W).toFunctor.map (((l j).1.app W).toFunctor.map (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫ πinv_j)) =
        ((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
        ((P j).app W).toFunctor.map
        (((A j).unit.hom.as.app W).toNatTrans.app
        (((R.app W).toFunctor.obj) y)) ≫
        ((P j).app W).toFunctor.map
        (((A j).inv.app W).toFunctor.map
        ((((A j).hom.app W).toFunctor.mapIso Ψ').inv ≫
        (((A j).hom.app W).toFunctor.map
        (((l j).1.app W).toFunctor.map
        (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
        πinv_j))
      := by
            have step1 : (((((l j).2.1).inv.as.app W).toNatTrans.app Rx') ≫
                  ((P j).app W).toFunctor.map
                    (((A j).unit.hom.as.app W).toNatTrans.app
                      (((l j).1.app W).toFunctor.obj Rx')) ≫
                  ((P j).app W).toFunctor.map
                    (((A j).inv.app W).toFunctor.map
                      ((((A j).hom.app W).toFunctor.map
                        (((l j).1.app W).toFunctor.map
                          (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
                        πinv_j))) =
                ((((((l j).2.1).inv.as.app W).toNatTrans.app Rx' ≫
                    ((P j).app W).toFunctor.map
                      (((A j).unit.hom.as.app W).toNatTrans.app
                        (((l j).1.app W).toFunctor.obj Rx'))) ≫
                  ((P j).app W).toFunctor.map
                    (((A j).inv.app W).toFunctor.map
                      (((A j).hom.app W).toFunctor.map Ψ'.hom))) ≫
                  ((P j).app W).toFunctor.map
                    (((A j).inv.app W).toFunctor.map
                      ((((A j).hom.app W).toFunctor.mapIso Ψ').inv ≫
                        (((A j).hom.app W).toFunctor.map
                          (((l j).1.app W).toFunctor.map
                            (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
                        πinv_j))) := by
              conv_lhs => erw [← hγ₀eq]
              conv_lhs =>
                arg 2
                arg 2
                erw [Functor.map_comp]
              erw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
            conv_lhs => erw [step1]
            conv_lhs =>
              arg 1
              erw [Category.assoc]
            erw [hstarn]
            repeat erw [Category.assoc]
            try rfl
    exact step1.trans (step2.trans (step3.trans (step4)))

end HodgeAtoms.Stack
