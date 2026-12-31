module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.augmentationIso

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
/-- Right-hand side of the degree pasting equation: given `πinv_i` satisfying
the two expansion equations `hE4` and `hE2`, the inverse degreewise comparison
at `i` followed by the inverse unprimed source-augmentation naturality along
`ρ` equals the level-map inverse, then the `P j`-transported unit at `R.obj y`,
then `πinv_i` transported through `R.map`, `(A j).hom.map` and `(A j).inv.map`
after the unit at `i`. -/
theorem relativeCechSquareAugmentationIso_degreePasting_rhs_ofModels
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
    ∀ (πinv_i : (((A' i).inv ≫ (l i).1 ≫ (A i).hom).app W).toFunctor.obj x ⟶
        ((SpaceMap (π.app i).hom).app W).toFunctor.obj x),
    (hE4 : (((relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v i).symm.hom.as.app W).toNatTrans.app x) =
        ((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
          ((P i).app W).toFunctor.map ((((A i).unit.hom.as.app W).toNatTrans.app (((l i).1.app W).toFunctor.obj x'))) ≫
          ((P i).app W).toFunctor.map (((A i).inv.app W).toFunctor.map πinv_i)) → (hE2 : (((relativeCechSourceAugmentationNaturality hS f hf a ρ).inv.as.app W).toNatTrans.app z) =
        ((P j).app W).toFunctor.map
          (((A j).unit.hom.as.app W).toNatTrans.app
            (((R.app W).toFunctor.obj) (((A i).inv.app W).toFunctor.obj z)))) →
    ((((θ i).symm.hom.as.app W).toNatTrans.app x) ≫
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
                      πinv_i)))) := by
    intro A' A P' P l R' R x' y gx zgx z Rx'
    intro πinv_i hE4 hE2
    have hz : z = ((SpaceMap (π.app i).hom).app W).toFunctor.obj x := rfl
    have hx' : x' = ((A' i).inv.app W).toFunctor.obj x := rfl
    have hy : y = ((l i).1.app W).toFunctor.obj x' := rfl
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
    have hunitR := hUnitNat (A j)
      (((R.app W).toFunctor.map)
        ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
          ((A i).inv.app W).toFunctor.map πinv_i))
    have step1 : ((((θ i).symm.hom.as.app W).toNatTrans.app x) ≫ (((relativeCechSourceAugmentationNaturality hS f hf a ρ).symm.hom.as.app W).toNatTrans.app z)) =
        (((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
        ((P i).app W).toFunctor.map
        (((A i).unit.hom.as.app W).toNatTrans.app (((l i).1.app W).toFunctor.obj x'))) ≫
        ((P i).app W).toFunctor.map
        (((A i).inv.app W).toFunctor.map
        πinv_i) ≫
        ((P j).app W).toFunctor.map
        (((A j).unit.hom.as.app W).toNatTrans.app
        (((R.app W).toFunctor.obj)
        (((A i).inv.app W).toFunctor.obj z)))
      := by
            rw [hθ]
            erw [hE4, hE2]
            rw [← Category.assoc, Category.assoc]
    have step2 : (((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫ ((P i).app W).toFunctor.map (((A i).unit.hom.as.app W).toNatTrans.app (((l i).1.app W).toFunctor.obj x'))) ≫ ((P i).app W).toFunctor.map (((A i).inv.app W).toFunctor.map πinv_i) ≫ ((P j).app W).toFunctor.map (((A j).unit.hom.as.app W).toNatTrans.app (((R.app W).toFunctor.obj) (((A i).inv.app W).toFunctor.obj z))) =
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
        πinv_i))))
      := by
            erw [← Category.assoc, Category.assoc ((((l i).2.1).inv.as.app W).toNatTrans.app x')
              (((P i).app W).toFunctor.map
                (((A i).unit.hom.as.app W).toNatTrans.app y))
              (((P i).app W).toFunctor.map
                (((A i).inv.app W).toFunctor.map
                  πinv_i)), ← Functor.map_comp]
            rw [Category.assoc]
            change ((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
                ((P i).app W).toFunctor.map
                  ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
                    ((A i).inv.app W).toFunctor.map
                      πinv_i) ≫
                ((P j).app W).toFunctor.map
                  (((A j).unit.hom.as.app W).toNatTrans.app
                    (((R.app W).toFunctor.obj)
                      (((A i).inv.app W).toFunctor.obj z))) = _
            change ((((l i).2.1).inv.as.app W).toNatTrans.app x') ≫
                ((P j).app W).toFunctor.map
                  (((R.app W).toFunctor.map)
                    ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
                      ((A i).inv.app W).toFunctor.map
                        πinv_i)) ≫
                ((P j).app W).toFunctor.map
                  (((A j).unit.hom.as.app W).toNatTrans.app
                    (((R.app W).toFunctor.obj)
                      (((A i).inv.app W).toFunctor.obj z))) = _
            have key : ((P j).app W).toFunctor.map
                  ((R.app W).toFunctor.map
                    ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
                      ((A i).inv.app W).toFunctor.map πinv_i)) ≫
                ((P j).app W).toFunctor.map
                  (((A j).unit.hom.as.app W).toNatTrans.app
                    (((R.app W).toFunctor.obj)
                      (((A i).inv.app W).toFunctor.obj z))) =
              ((P j).app W).toFunctor.map
                  (((A j).unit.hom.as.app W).toNatTrans.app
                    ((R.app W).toFunctor.obj y)) ≫
                ((P j).app W).toFunctor.map
                  (((A j).inv.app W).toFunctor.map
                    (((A j).hom.app W).toFunctor.map
                      ((R.app W).toFunctor.map
                        ((((A i).unit.hom.as.app W).toNatTrans.app y) ≫
                          ((A i).inv.app W).toFunctor.map πinv_i)))) :=
              (CategoryTheory.Functor.map_comp _ _ _).symm.trans
                ((congrArg ((P j).app W).toFunctor.map hunitR).trans
                  (CategoryTheory.Functor.map_comp _ _ _))
            exact (by
              rw [key])
    exact step1.trans (step2)

end HodgeAtoms.Stack
