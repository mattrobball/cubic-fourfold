module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.degreePastingRhs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.degreePastingLhs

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

set_option backward.isDefEq.respectTransparency false in
/-- Final identification in the degree pasting equation: the two expansions
agree up to the eqToHom from naturality of `p` at `ρ`. -/
private theorem relativeCechSquareAugmentationIso_degreePasting_fin_ofModels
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
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W) :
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
    ∀ (πinv_i : (((A' i).inv ≫ (l i).1 ≫ (A i).hom).app W).toFunctor.obj x ⟶
        ((SpaceMap (π.app i).hom).app W).toFunctor.obj x) (πinv_j : (((A' j).inv ≫ (l j).1 ≫ (A j).hom).app W).toFunctor.obj gx ⟶
        ((SpaceMap (π.app j).hom).app W).toFunctor.obj gx) (Ψ' : ((l j).1.app W).toFunctor.obj Rx' ≅ (R.app W).toFunctor.obj y),
    (hb : ((SpaceMap (π.app j).hom).app W).toFunctor.obj gx =
        ((SpaceMap ((DA).map ρ).hom).app W).toFunctor.obj z) →
    (((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((R.app W).toFunctor.obj) y))) ≫
          ((P j).app W).toFunctor.map
            (((A j).inv.app W).toFunctor.map
              ((((A j).hom.app W).toFunctor.mapIso Ψ').inv ≫
                (((A j).hom.app W).toFunctor.map
                  (((l j).1.app W).toFunctor.map
                    (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
                πinv_j)) =
        ((((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((R.app W).toFunctor.obj) y))) ≫
          ((P j).app W).toFunctor.map
            (((A j).inv.app W).toFunctor.map
              (((A j).hom.app W).toFunctor.map
                (((R.app W).toFunctor.map)
                  ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
                    ((A i).inv.app W).toFunctor.map
                      πinv_i))))) ≫
          eqToHom (congrArg ((P j).app W).toFunctor.obj
            (congrArg ((A j).inv.app W).toFunctor.obj hb.symm)) := by
    intro A' A P' P l R' R x' y gx zgx z Rx'
    intro πinv_i πinv_j Ψ' hb
    let k := (DA).map ρ
    have hγδ : ((((A j).hom.app W).toFunctor.mapIso Ψ').inv ≫
          (((A j).hom.app W).toFunctor.map
            (((l j).1.app W).toFunctor.map
              (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
          πinv_j) =
        (((A j).hom.app W).toFunctor.map
          (((R.app W).toFunctor.map)
            ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
              ((A i).inv.app W).toFunctor.map
                πinv_i))) ≫
          eqToHom hb.symm := by
      have hDiscrete : ∀ {P₀ : Scheme.{u}ᵒᵖ ⥤ Type u} (W₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
          {a₀ b₀ : (Pseudofunctor.ofPresheaf.{u + 1} P₀).obj W₀} (α₀ β₀ : a₀ ⟶ b₀),
          α₀ = β₀ := by
        intro P₀ W₀ a₀ b₀ α₀ β₀
        rcases α₀ with ⟨α₀⟩
        rcases β₀ with ⟨β₀⟩
        rfl
      exact hDiscrete W _ _
    erw [hγδ]
    simp only [Category.assoc, Functor.map_comp, eqToHom_map]


set_option backward.isDefEq.respectTransparency false in

theorem relativeCechSquareAugmentationIso_degreePasting_ofModels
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
    {i j : SemiSimplexCategoryᵒᵖ} (ρ : i ⟶ j) :
    let θ := relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v
    (let g := (DM).map ρ
     let k := (DA).map ρ
     let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm ρ).symm h' ≪≫
       associator (SpaceMap g.hom) (relativeCechSourceAugmentation_ofModels f' t' Am eAm j) h'
     (⟨g ≫ (π).app j, pasteLiftComparison(g, (π).app j, e₁, ((θ) j).symm, (Aug j))⟩ :
        Σ φ : (DM).obj i ⟶ (DA).obj j,
          relativeCechSourceAugmentation_ofModels f' t' Am eAm i ≫ h' ≅ SpaceMap φ.hom ≫ Aug j) =
      ⟨(π).app i ≫ k, pasteLiftComparison((π).app i, k, ((θ) i).symm,
        (relativeCechSourceAugmentationNaturality hS f hf a ρ).symm, (Aug j))⟩) := by
  intro θ
  let g := (DM).map ρ
  let k := (DA).map ρ
  let e₁ := whiskerRightIso (relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm ρ).symm h' ≪≫
    associator (SpaceMap g.hom) (AugAm j) h'
  let leftIso := pasteLiftComparison(g, (π).app j, e₁, (θ j).symm, (Aug j))
  let rightIso := pasteLiftComparison((π).app i, k, (θ i).symm,
    (relativeCechSourceAugmentationNaturality hS f hf a ρ).symm, (Aug j))
  let A₀ := relativeCechSourceAugmentation_ofModels f' t' Am eAm i ≫ h'
  let B₀ := fun (φ : (DM).obj i ⟶ (DA).obj j) =>
    SpaceMap φ.hom ≫ Aug j
  refine relativeCechAugmentationSigma_ext (A₀ := A₀) (B₀ := B₀)
    (i₀ := g ≫ (π).app j) (j₀ := (π).app i ≫ k) leftIso rightIso ?_ ?_
  · exact π.naturality ρ
  · intro W x
    have hL := pasteLiftComparison_app g ((π).app j) e₁ ((θ j).symm) W x
    have hR := pasteLiftComparison_app ((π).app i) k ((θ i).symm)
      ((relativeCechSourceAugmentationNaturality hS f hf a ρ).symm) W x
    have he₁ : ((e₁.hom.as.app W).toNatTrans.app x) =
        (h'.app W).toFunctor.map
          (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm ρ).inv.as.app W).toNatTrans.app x) := by
      dsimp only [e₁, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom]
      erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.associator_hom_app, eqToHom_refl,
        Category.comp_id]
      rfl
    refine HEq.trans (heq_of_eq hL) (HEq.trans ?_ (heq_of_eq hR).symm)
    erw [he₁]
    let A' := fun n => eAm n
    let A := fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
    let P' : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f' ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S'.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) t')
    let P : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)
    let l : ∀ n : SemiSimplexCategoryᵒᵖ, _ := fun n => relativeCechSquareLevelMap comm e (Fin (n.unop.len + 1))
    let R' := relativeCechReindex.{u + 1, u, u, u + 1}
        (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map ρ.unop k)
        f' t'
    let R := relativeCechReindex.{u + 1, u, u, u + 1}
        (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map ρ.unop k)
        f a.map
    set x' := ((A' i).inv.app W).toFunctor.obj x with hx'
    set y := ((l i).1.app W).toFunctor.obj x' with hy
    set gx := ((SpaceMap g.hom).app W).toFunctor.obj x with hgx
    set zgx := ((A' j).inv.app W).toFunctor.obj gx with hzgx
    set z := ((SpaceMap (π.app i).hom).app W).toFunctor.obj x with hz
    set Rx' := ((R'.app W).toFunctor.obj) x' with hRx'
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

    have hE1 : (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm ρ).inv.as.app W).toNatTrans.app x) =
        ((P' j).app W).toFunctor.map
          (((A' j).unit.hom.as.app W).toNatTrans.app Rx') :=
      relativeCechSourceAugmentationNaturality_ofModels_inv_app_aux f' t' Am eAm ρ W x.down.as
    have hE2 : (((relativeCechSourceAugmentationNaturality hS f hf a ρ).inv.as.app W).toNatTrans.app z) =
        ((P j).app W).toFunctor.map
          (((A j).unit.hom.as.app W).toNatTrans.app
            (((R.app W).toFunctor.obj) (((A i).inv.app W).toFunctor.obj z))) :=
      relativeCechSourceAugmentationNaturality_inv_app_aux hS f hf a ρ W
        ((π.app i).hom.app W.as x.down.as)
    obtain ⟨πinv_i, hE4⟩ := relativeCechSquareAugmentationIso_inv_app_aux_ofModels hS f f' hf h h' comm a t' Am eAm b e v i W x
    obtain ⟨πinv_j, hE3⟩ := relativeCechSquareAugmentationIso_inv_app_aux_ofModels hS f f' hf h h' comm a t' Am eAm b e v j W gx
    obtain ⟨Ψ', hΨ'_fst⟩ := relativeCechSquareLevelMap_reindex_fst comm e
      (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map ρ.unop k)
      W x'
    have hb : ((SpaceMap (π.app j).hom).app W).toFunctor.obj gx =
        ((SpaceMap k.hom).app W).toFunctor.obj z :=
      congrArg (fun m => ((SpaceMap m.hom).app W).toFunctor.obj x) (π.naturality ρ)
    have hLHS : ((h'.app W).toFunctor.map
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
                πinv_j)) :=
      relativeCechSquareAugmentationIso_degreePasting_lhs_ofModels hS f f' hf h h' comm a t' Am eAm b e ρ θ W x v rfl πinv_j Ψ' hE1 hE3 hΨ'_fst
    have hRHS : ((((θ i).symm.hom.as.app W).toNatTrans.app x) ≫
          (((relativeCechSourceAugmentationNaturality hS f hf a ρ).symm.hom.as.app W).toNatTrans.app z)) =
        ((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((R.app W).toFunctor.obj) y)) ≫
          ((P j).app W).toFunctor.map
            (((A j).inv.app W).toFunctor.map
              (((A j).hom.app W).toFunctor.map
                (((R.app W).toFunctor.map)
                  ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
                    ((A i).inv.app W).toFunctor.map
                      πinv_i)))) :=
      relativeCechSquareAugmentationIso_degreePasting_rhs_ofModels hS f f' hf h h' comm a t' Am eAm b e ρ θ W x v rfl πinv_i hE4 hE2
    have hfin : (((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((R.app W).toFunctor.obj) y))) ≫
          ((P j).app W).toFunctor.map
            (((A j).inv.app W).toFunctor.map
              ((((A j).hom.app W).toFunctor.mapIso Ψ').inv ≫
                (((A j).hom.app W).toFunctor.map
                  (((l j).1.app W).toFunctor.map
                    (((A' j).unit.hom.as.app W).toNatTrans.app Rx'))) ≫
                πinv_j)) =
        ((((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
          ((P j).app W).toFunctor.map
            (((A j).unit.hom.as.app W).toNatTrans.app
              (((R.app W).toFunctor.obj) y))) ≫
          ((P j).app W).toFunctor.map
            (((A j).inv.app W).toFunctor.map
              (((A j).hom.app W).toFunctor.map
                (((R.app W).toFunctor.map)
                  ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
                    ((A i).inv.app W).toFunctor.map
                      πinv_i))))) ≫
          eqToHom (congrArg ((P j).app W).toFunctor.obj
            (congrArg ((A j).inv.app W).toFunctor.obj hb.symm)) :=
      relativeCechSquareAugmentationIso_degreePasting_fin_ofModels hS f f' hf h h' comm a t' Am eAm b e ρ θ W x v πinv_i πinv_j Ψ' hb
    erw [hLHS, hRHS]
    refine HEq.trans (heq_of_eq ?_) (HEq.trans (heq_of_eq hfin)
      (HEq.trans (CategoryTheory.comp_eqToHom_heq _ _) (heq_of_eq ?_)))
    · exact (Category.assoc _ _ _).symm
    · exact Category.assoc _ _ _

end HodgeAtoms.Stack
