module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- The exterior product commutes with a flat pullback on the first factor. -/
theorem bigJFixed_product_flat {K : Type} [Field K]
    {X X' Y P P' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hY : IsSeparatedDMFiniteType Y) (hP : IsSeparatedDMFiniteType P)
    (hP' : IsSeparatedDMFiniteType P')
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (x' : StackOver.Hom P' X') (y' : StackOver.Hom P' Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (prod' : IsTwoCartesian x'.left y'.left X'.toBase Y.toBase)
    (p : StackOver.Hom P' P) (q : StackOver.Hom X' X)
    (ex : (p.left ≫ x.left : P'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ x'.left ≫ q.left)
    (ey : (p.left ≫ y.left : P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ y'.left)
    (r : ℕ) (hp : IsFlatMorphismDMStacks p.left) (dp : IsPureRelativeDimensionDMStacks p.left r)
    (hq : IsFlatMorphismDMStacks q.left) (dq : IsPureRelativeDimensionDMStacks q.left r)
    (a b : ℤ) (α : rationalChowGroup X.X a) (β : rationalChowGroup Y.X b) :
    rationalChowReindex (show a+b+r = a+r+b by omega)
      (rationalChowFlatPullback hP' hP p hp r dp _
        ((bigJFixed_chow_product hX hY hP x y prod a b).exists.choose α β)) =
    (bigJFixed_chow_product hX' hY hP' x' y' prod' (a+r) b).exists.choose
      (rationalChowFlatPullback hX' hX q hq r dq a α) β := by
  let F := (bigJFixed_chow_product hX hY hP x y prod a b).exists
  let G := (bigJFixed_chow_product hX' hY hP' x' y' prod' (a+r) b).exists
  let L := (rationalChowReindex (show a+b+r = a+r+b by omega)).comp
    ((rationalChowFlatPullback hP' hP p hp r dp (a+b)).comp (F.choose α))
  let R := G.choose (rationalChowFlatPullback hX' hX q hq r dq a α)
  suffices h : L = R from LinearMap.congr_fun h β
  apply rationalChowGroup_linearMap_ext hY b
  intro J
  rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY J.1 b J.2]
  let j := J.1.W.inclusionOver Y
  let s := StackOver.twoFibreProductFst y j
  let t := StackOver.twoFibreProductFst y' j
  let S := StackOver.twoFibreProduct y j
  let T := StackOver.twoFibreProduct y' j
  let f : StackOver.Hom S X := show S.toOver ⟶ X.toOver from s ≫ x
  let g : StackOver.Hom T X' := show T.toOver ⟶ X'.toOver from t ≫ x'
  obtain ⟨_, _, hS, hs, hf, df, _⟩ :=
    bigJFixed_product_generator hY hP y x (isTwoCartesian_swap prod) J.1 b J.2
  obtain ⟨_, _, hT, ht, hg, dg, _⟩ :=
    bigJFixed_product_generator hY hP' y' x' (isTwoCartesian_swap prod') J.1 b J.2
  let k := StackOver.twoFibreProductBaseChange y' y j p ey
  have sq : IsTwoCartesian k.left t.left s.left p.left :=
    (StackOver.twoFibreProductBaseChange_isTwoCartesian y' y j p ey).1
  obtain ⟨hk, dk⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap sq) hp dp
  obtain ⟨e⟩ := sq.twoCell
  let paste {A B C D E F : SchPseudofunctor.{0}}
      (u : A ⟶ B) (v : B ⟶ C) (l : A ⟶ D) (m : D ⟶ C)
      (z : C ⟶ F) (w : D ⟶ E) (o : E ⟶ F)
      (h : u ≫ v ≅ l ≫ m) (h' : m ≫ z ≅ w ≫ o) :
      u ≫ (v ≫ z) ≅ (l ≫ w) ≫ o :=
    (α_ u v z).symm ≪≫ Bicategory.whiskerRightIso h z ≪≫
      (α_ l m z) ≪≫ Bicategory.whiskerLeftIso l h' ≪≫ (α_ l w o).symm
  let cell := paste (A := T.X.toSchPseudofunctor) (B := S.X.toSchPseudofunctor)
    (C := P.X.toSchPseudofunctor) (D := P'.X.toSchPseudofunctor)
    (E := X'.X.toSchPseudofunctor) (F := X.X.toSchPseudofunctor)
    k.left s.left t.left p.left x.left x'.left q.left e ex
  have comm := rationalChowFlatPullback_square_comm hT hS hX' hX k g f q cell r b.toNat
    hk dk hf df hg dg hq dq a α
  have bc := chowProperPushforward_flatPullback_of_isTwoCartesian hS hP hP' hT
    s hs p hp r dp k hk dk t ht sq (a+b)
  have h₁ := LinearMap.congr_fun (F.choose_spec.2 J.1 J.2 hS hs hf df) α
  have h₂ := LinearMap.congr_fun (G.choose_spec.2 J.1 J.2 hT ht hg dg)
    (rationalChowFlatPullback hX' hX q hq r dq a α)
  simp only [LinearMap.flip_apply, LinearMap.comp_apply] at h₁ h₂
  dsimp only [L, R, LinearMap.comp_apply]
  rw [h₁, h₂]
  have bcx := LinearMap.congr_fun bc
    (rationalChowReindex (show a + (b.toNat : ℤ) = a+b by have := J.2.2; omega)
      (rationalChowFlatPullback hS hX f hf b.toNat df a α))
  simp only [LinearMap.comp_apply] at bcx
  rw [bcx, rationalChowReindex_properPushforward, rationalChowFlatPullback_reindex, comm,
    rationalChowReindex_trans_apply, rationalChowReindex_trans_apply]

end HodgeAtoms
