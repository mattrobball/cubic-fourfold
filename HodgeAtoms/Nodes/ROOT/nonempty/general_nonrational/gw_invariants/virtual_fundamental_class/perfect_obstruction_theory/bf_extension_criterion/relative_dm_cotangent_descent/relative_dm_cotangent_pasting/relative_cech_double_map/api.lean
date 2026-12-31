module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.augmentationIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.augmentationIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.source_augmentation_naturality_app

/-! # Comparisons of augmentations carried to the doubled degree

The comparisons of augmentations used for the two projections of the double
cover agree once they are carried to the doubled degree along the doubling map. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Bicategory Opposite Limits TauCeti.AlgebraicGeometry
  HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
set_option hygiene false in
set_option quotPrecheck false in
local notation "DoubleCover" a:max => (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a ≫ a)
set_option hygiene false in
set_option quotPrecheck false in
local notation "IdSquare" k:max =>
  ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) k).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) k).symm)
set_option hygiene false in
set_option quotPrecheck false in
local notation "FirstOver" a:max =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (DoubleCover a)).symm
set_option hygiene false in
set_option quotPrecheck false in
local notation "SecondOver" a:max =>
  ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a a).symm.trans (FirstOver a))
set_option hygiene false in
set_option quotPrecheck false in
local notation "PairSrc" a:max k:max =>
  (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 _) (DoubleCover a))
set_option hygiene false in
set_option quotPrecheck false in
local notation "PairMid" a:max k:max =>
  (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 _) a)

section Pair
variable {U G : SchPseudofunctor.{u}} (α : U ⟶ G)

private theorem relativeCechLevel_id_thin {I : Type} {A : SchemePresheaf.{u}}
    (E : Bicategory.Equivalence (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 G) α)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A))
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x y : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 G) α).obj b} (p q : x ⟶ y) : p = q := by
  have := E.isEquivalence_hom_app b
  have : ((E.hom.app b).toFunctor).Faithful := Functor.IsEquivalence.faithful
  rcases b with ⟨⟨T⟩⟩
  exact (E.hom.app _).toFunctor.map_injective (Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- `relativeCechPair_first` with its isomorphism the identity on the object of `G`. -/
private theorem relativeCechPair_first_fst (k : ℕ)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α k).obj b}
      (p q : x ⟶ y), p = q)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : (PairSrc α k).obj W)
    (ρ : Fin k → Fin k × Bool) (hρ : ρ = fun i => (i, false)) :
    ∃ i : ((relativeCechReindex.{u + 1, u, u, u + 1} ρ (𝟙 G) α).app W).toFunctor.obj
          (((relativeCechPairLevelMap α k hThin).app W).toFunctor.obj y) ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare (𝟙 G)) (FirstOver α) (Fin k) W y,
      CategoricalPullback.Hom.fst i.hom = (show y.fst ⟶ y.fst from 𝟙 y.fst) := by
  subst hρ
  refine ⟨CategoricalPullback.mkIso (Iso.refl _) (CategoryTheory.Pi.isoMk fun _ => Iso.refl _) ?_,
    rfl⟩
  funext i
  have h2 : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (FirstOver α) W)).inv.app
      (y.snd i) = 𝟙 (((DoubleCover α).app W).toFunctor.obj (y.snd i)) := by
    rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    rfl
  change 𝟙 y.fst ≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (IdSquare (𝟙 G)) W)).hom.app
      y.fst ≫ y.iso.hom i ≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (FirstOver α) W)).inv.app (y.snd i)) =
      y.iso.hom i ≫ (α.app W).toFunctor.map (𝟙 (y.snd i).fst)
  rw [relativeCechIdSquare_hom_app, h2]
  exact ((Category.id_comp _).trans (Category.id_comp _)).trans
    (congrArg (y.iso.hom i ≫ ·) ((α.app W).toFunctor.map_id _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- `relativeCechPair_second` with its isomorphism the identity on the object of `G`. -/
private theorem relativeCechPair_second_fst (k : ℕ)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α k).obj b}
      (p q : x ⟶ y), p = q)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : (PairSrc α k).obj W)
    (ρ : Fin k → Fin k × Bool) (hρ : ρ = fun i => (i, true)) :
    ∃ i : ((relativeCechReindex.{u + 1, u, u, u + 1} ρ (𝟙 G) α).app W).toFunctor.obj
          (((relativeCechPairLevelMap α k hThin).app W).toFunctor.obj y) ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare (𝟙 G)) (SecondOver α) (Fin k) W y,
      CategoricalPullback.Hom.fst i.hom = (show y.fst ⟶ y.fst from 𝟙 y.fst) := by
  subst hρ
  refine ⟨CategoricalPullback.mkIso (Iso.refl _) (CategoryTheory.Pi.isoMk fun _ => Iso.refl _) ?_,
    rfl⟩
  funext i
  have h2 : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (SecondOver α) W)).inv.app
      (y.snd i) = (y.snd i).iso.hom := by
    rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    exact Category.id_comp _
  change 𝟙 y.fst ≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (IdSquare (𝟙 G)) W)).hom.app
      y.fst ≫ y.iso.hom i ≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (SecondOver α) W)).inv.app (y.snd i)) =
      (y.iso.hom i ≫ (y.snd i).iso.hom) ≫ (α.app W).toFunctor.map (𝟙 (y.snd i).snd)
  rw [relativeCechIdSquare_hom_app, h2, (α.app W).toFunctor.map_id]
  exact ((Category.id_comp _).trans (Category.id_comp _)).trans (Category.comp_id _).symm

end Pair

section Carry
variable {P Q R Z : SchPseudofunctor.{u}} (p : P ⟶ Q) (q : Q ⟶ R) (pq : P ⟶ R)
  (A : R ⟶ Z) (B : Q ⟶ Z) (C : P ⟶ Z)

/-- Carry a comparison `pq ≫ A ≅ C` along a factorization `pq ≅ p ≫ q`. -/
def relativeCechCarry (θ : pq ≫ A ≅ C) (κ : pq ≅ p ≫ q) (ν : q ≫ A ≅ B) : C ≅ p ≫ B :=
  θ.symm ≪≫ whiskerRightIso κ A ≪≫ Bicategory.associator p q A ≪≫ whiskerLeftIso p ν

set_option backward.isDefEq.respectTransparency false in
theorem relativeCechCarry_app (θ : pq ≫ A ≅ C) (κ : pq ≅ p ≫ q) (ν : q ≫ A ≅ B)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.obj W) :
    ((relativeCechCarry p q pq A B C θ κ ν).hom.as.app W).toNatTrans.app x =
      (θ.inv.as.app W).toNatTrans.app x ≫
        (A.app W).toFunctor.map ((κ.hom.as.app W).toNatTrans.app x) ≫
        (ν.hom.as.app W).toNatTrans.app ((p.app W).toFunctor.obj x) := by
  change (θ.inv.as.app W).toNatTrans.app x ≫
      ((A.app W).toFunctor.map ((κ.hom.as.app W).toNatTrans.app x) ≫ (𝟙 _ ≫
        (ν.hom.as.app W).toNatTrans.app ((p.app W).toFunctor.obj x))) = _
  exact congrArg (fun t => (θ.inv.as.app W).toNatTrans.app x ≫
    (A.app W).toFunctor.map ((κ.hom.as.app W).toNatTrans.app x) ≫ t) (Category.id_comp _)

end Carry

section Side
variable {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X)
  (a : SmoothAtlas X.toSchPseudofunctor)
  (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
  (eAm : ∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
    ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 X.toSchPseudofunctor)
      (DoubleCover a.map)).obj ⟨n⟩)
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (Spaces.AlgSpace.toPresheaf.obj (Am n))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "IdX" => 𝟙 (StackInGroupoids.toSchPseudofunctor X)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Mod" n:max =>
  (relativeCechAlgebraicSpaceModels hX IdX (stackIdentity_isRepresentable X) a n)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Aug" => relativeCechSourceAugmentation hX IdX (stackIdentity_isRepresentable X) a
set_option hygiene false in
set_option quotPrecheck false in
local notation "AugAm" => relativeCechSourceAugmentation_ofModels IdX (DoubleCover a.map) Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) IdX (DoubleCover a.map)) Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DA" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) IdX a.map)
    (fun n => (Mod n).1.1) (fun n => (Mod n).1.2)
set_option hygiene false in
set_option quotPrecheck false in
local notation "HasPoints" e:max π:max =>
  (∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
    relativeCechSquareSourceHasPointsAt (fun n => (Mod n).1.2) eAm π
      (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare IdX) e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)

/-- The factorization of a map of algebraic spaces as a 2-cell. -/
def spaceMapFactorCell {A B C : Spaces.AlgSpace.{u}} (p : A ⟶ B) (q : B ⟶ C) (pq : A ⟶ C)
    (h : pq = p ≫ q) : SpaceMap pq.hom ≅ SpaceMap p.hom ≫ SpaceMap q.hom :=
  eqToIso (congrArg (fun t : A ⟶ C => SpaceMap t.hom) h) ≪≫
    (show SpaceMap (p.hom ≫ q.hom) ≅ SpaceMap p.hom ≫ SpaceMap q.hom from
      CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} p.hom q.hom)

/-- The comparison of augmentations for `π`, carried to degree `m` along `π n = j₀ ≫ DA r`. -/
def relativeCechSideCell {b : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor}
    (e : b ≫ a.map ≅ DoubleCover a.map ≫ IdX) (π : DM ⟶ DA) (v : HasPoints e π)
    {n m : SemiSimplexCategoryᵒᵖ} (j₀ : (DM).obj n ⟶ (DA).obj m) (r : m ⟶ n)
    (hj : π.app n = j₀ ≫ (DA).map r) :
    AugAm n ≫ IdX ≅ SpaceMap j₀.hom ≫ Aug m :=
  relativeCechCarry (SpaceMap j₀.hom) (SpaceMap ((DA).map r).hom) (SpaceMap (π.app n).hom) (Aug n) (Aug m)
    (AugAm n ≫ IdX)
    (relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X) IdX IdX
      (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v n)
    (spaceMapFactorCell j₀ ((DA).map r) (π.app n) hj)
    (relativeCechSourceAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a r)

/-- The carried comparison is the comparison for `π` in degree `n` carried along
the factorization of `π` in that degree. -/
theorem relativeCechSideCell_def {b : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor}
    (e : b ≫ a.map ≅ DoubleCover a.map ≫ IdX) (π : DM ⟶ DA) (v : HasPoints e π)
    {n m : SemiSimplexCategoryᵒᵖ} (j₀ : (DM).obj n ⟶ (DA).obj m) (r : m ⟶ n)
    (hj : π.app n = j₀ ≫ (DA).map r) :
    relativeCechSideCell hX a Am eAm e π v j₀ r hj =
      relativeCechCarry (SpaceMap j₀.hom) (SpaceMap ((DA).map r).hom) (SpaceMap (π.app n).hom)
        (Aug n) (Aug m) (AugAm n ≫ IdX)
        (relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
          IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v n)
        (spaceMapFactorCell j₀ ((DA).map r) (π.app n) hj)
        (relativeCechSourceAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a r) :=
  by rfl

set_option backward.isDefEq.respectTransparency false in
/-- At a point the carried comparison is the first component of the only map of points. -/
private theorem relativeCechSideCell_app {b : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor}
    (e : b ≫ a.map ≅ DoubleCover a.map ≫ IdX) (π : DM ⟶ DA) (v : HasPoints e π)
    {n m : SemiSimplexCategoryᵒᵖ} (j₀ : (DM).obj n ⟶ (DA).obj m) (r : m ⟶ n)
    (hj : π.app n = j₀ ≫ (DA).map r) (W : Scheme.{u}ᵒᵖ)
    (x : ((DM).obj n).obj.obj W)
    (M : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (m.unop.len + 1)) IdX a.map).obj ⟨W⟩)
    (Δ : M ⟶ (((Mod m).1.2.inv).app ⟨W⟩).toFunctor.obj ⟨⟨j₀.hom.app W x⟩⟩)
    (i : ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexVertexMap r.unop) IdX a.map).app
          ⟨W⟩).toFunctor.obj M ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare IdX) e (Fin (n.unop.len + 1)) ⟨W⟩
          (((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) :
    CategoricalPullback.Hom.fst i.hom ≫
        (((relativeCechSideCell hX a Am eAm e π v j₀ r hj).hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      CategoricalPullback.Hom.fst Δ := by
  let y := ((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  let I := Fin (n.unop.len + 1)
  let A := (Mod n).1.2
  let l := relativeCechSquareLevelMap (IdSquare IdX) e I
  let Re := ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexVertexMap r.unop) IdX a.map).app
    ⟨W⟩).toFunctor
  let q := (((Mod m).1.2.inv).app ⟨W⟩).toFunctor.obj ⟨⟨j₀.hom.app W x⟩⟩
  obtain ⟨πinv, hθ⟩ := relativeCechSquareAugmentationIso_inv_app_aux_ofModels hX IdX IdX
    (stackIdentity_isRepresentable X) IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e v n
    ⟨W⟩ ⟨⟨x⟩⟩
  obtain ⟨δ, -, hδ'⟩ := relativeCechSquareLevelMap_point_fst_components (IdSquare IdX) e I ⟨W⟩ y
  have hδ := eq_of_heq hδ'
  have hnat := (relativeCechSourceAugmentationNaturality_app hX IdX
    (stackIdentity_isRepresentable X) a r W (j₀.hom.app W x)).1
  let κ := ((spaceMapFactorCell j₀ ((DA).map r) (π.app n) hj).hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩
  let G₁ := i.hom ≫ δ.inv ≫ ((A.unit.hom.as.app ⟨W⟩).toNatTrans.app ((l.1.app ⟨W⟩).toFunctor.obj y)) ≫
    (A.inv.app ⟨W⟩).toFunctor.map πinv ≫ (A.inv.app ⟨W⟩).toFunctor.map κ ≫
    ((A.unit.inv.as.app ⟨W⟩).toNatTrans.app (Re.obj q))
  have hG : G₁ = Re.map Δ := relativeCechLevel_id_thin a.map A ⟨W⟩ _ _
  have hfst := congrArg CategoricalPullback.Hom.fst hG
  refine Eq.trans ?_ hfst
  refine congrArg (CategoricalPullback.Hom.fst i.hom ≫ ·) ?_
  refine (relativeCechCarry_app (SpaceMap j₀.hom) (SpaceMap ((DA).map r).hom) (SpaceMap (π.app n).hom) (Aug n)
    (Aug m) (AugAm n ≫ IdX)
    (relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X) IdX IdX
      (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v n)
    (spaceMapFactorCell j₀ ((DA).map r) (π.app n) hj)
    (relativeCechSourceAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a r)
    ⟨W⟩ ⟨⟨x⟩⟩).trans ?_
  refine (congrArg₂ (fun s t => s ≫ ((Aug n).app ⟨W⟩).toFunctor.map κ ≫ t) hθ hnat).trans ?_
  rw [← hδ]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The two carried comparisons agree. -/
theorem relativeCechSideCell_first_eq_second (π₁ π₂ : DM ⟶ DA)
    (v₁ : HasPoints (FirstOver a.map) π₁) (v₂ : HasPoints (SecondOver a.map) π₂)
    (n : SemiSimplexCategoryᵒᵖ)
    (h₁ : π₁.app n = (relativeCechPairDoubleMap a.map eAm (fun n => (Mod n).1.2)).app n ≫
      (DA).map (semiSimplexDoubleTheta₁.app n.unop).op)
    (h₂ : π₂.app n = (relativeCechPairDoubleMap a.map eAm (fun n => (Mod n).1.2)).app n ≫
      (DA).map (semiSimplexDoubleTheta₂.app n.unop).op) :
    relativeCechSideCell hX a Am eAm (FirstOver a.map) π₁ v₁ _ _ h₁ =
      relativeCechSideCell hX a Am eAm (SecondOver a.map) π₂ v₂ _ _ h₂ := by
  apply Iso.ext
  ext ⟨W⟩ ⟨⟨x⟩⟩
  have hThin := relativeCechPairMid_thin a.map
    ((Mod (semiSimplexDoubleFunctor.op.obj n)).1.2)
  let y := ((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  obtain ⟨Δ⟩ := relativeCechPairDoubleMap_point a.map eAm (fun n => (Mod n).1.2) n W x
  obtain ⟨i₁, hi₁⟩ := relativeCechPair_first_fst a.map (n.unop.len + 1) hThin ⟨W⟩ y _
    (semiSimplexDoubleIdx_symm_theta₁ n.unop)
  obtain ⟨i₂, hi₂⟩ := relativeCechPair_second_fst a.map (n.unop.len + 1) hThin ⟨W⟩ y _
    (semiSimplexDoubleIdx_symm_theta₂ n.unop)
  have k₁ := relativeCechSideCell_app hX a Am eAm (FirstOver a.map) π₁ v₁ _ _ h₁ W x _ Δ.inv i₁
  have k₂ := relativeCechSideCell_app hX a Am eAm (SecondOver a.map) π₂ v₂ _ _ h₂ W x _ Δ.inv i₂
  have k := k₁.trans k₂.symm
  erw [hi₁, hi₂, Category.id_comp, Category.id_comp] at k
  exact k

end Side
end HodgeAtoms.Stack
