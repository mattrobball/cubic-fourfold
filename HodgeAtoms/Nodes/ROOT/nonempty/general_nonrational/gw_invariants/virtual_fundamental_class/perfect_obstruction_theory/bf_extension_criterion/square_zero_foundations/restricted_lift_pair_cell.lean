module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftReduction_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.restricted_lift_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

/-!
# The square of a pair of lifts and the square of their restrictions
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))


set_option hygiene false in
set_option quotPrecheck false in
local notation "Pr₁" p:max h:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Pr₂" p:max h:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h

set_option hygiene false in
set_option quotPrecheck false in
/-- The value of a 2-cell at a point. -/
local notation "ValueAt[" α "," T "]" z:max =>
  Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app
    (Pseudofunctor.StrongTrans.Hom.as (Iso.hom α)) ⟨op T⟩) |>.app z

set_option hygiene false in
set_option quotPrecheck false in
/-- The value of a square on the universal points is the point `P`, after a retraction. -/
local notation "HasValue[" i "," t "," P "," r ";" δ "," a "," w "," s "," θ ";" W "," T "," T' "]" =>
  ∃ m₀ : (component a T').obj (TestPoint s T') ≅ P,
    (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
        (Pseudofunctor.StrongTrans.naturality a (Quiver.Hom.op i).toLoc).hom.toNatTrans.app (TestPoint s T') ≫
          (restrict W i).map (Iso.hom m₀) ≫ Iso.hom r =
      (ValueAt[w, T] (TestPoint t T))

set_option hygiene false in
set_option quotPrecheck false in
/-- The equation of a lift: the square `θ`, composed with the retraction, is the factorization `ρ`. -/
local notation "LiftEq[" i "," t "," M "," ρ ";" δ "," a "," w "," s "," θ "," m "]" =>
  Pseudofunctor.StrongTrans.associator t δ a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
        Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) m


set_option quotPrecheck false in
/-- The point of the base change given by an object over the thickening and its identification. -/
local notation "PointOf[" p₀ "," h₀ "," x₀ "," φ₀ ";" V₀ "]" =>
  (CategoricalPullback.mk (F := component p₀ V₀) (G := component h₀ V₀) x₀ (ULift.up (Discrete.mk (𝟙 V₀))) φ₀)

set_option hygiene false in
set_option quotPrecheck false in
/-- The lifts of the square `γ`, as objects of a categorical fibre product. -/
local notation "Lifts[" i "," p "," g "," h "," γ ";" T "," T' "]" =>
  CategoricalPullback
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj (squareZeroLiftComparisonSquare i p))
    ((Functor.const (Discrete PUnit.{1})).obj
      (⟨TestPoint g T, TestPoint h T', squareZeroFibreComparison i p g h γ⟩ :
        CategoricalPullback (component p T) (restrict S i)))

set_option hygiene false in
set_option quotPrecheck false in
/-- The lift `l'` is the restriction of the lift `l`, for the identifications of the fixed points. -/
local notation "Restricts[" l "," l' "]" =>
  ∃ μ : CategoricalPullback.fst l' ≅ (restrict X b).obj (CategoricalPullback.fst l),
    (CategoricalPullback.Hom.snd (Iso.hom (CategoricalPullback.iso l')) ≫ (component h' U').map (Iso.hom eb) ≫
        (Pseudofunctor.StrongTrans.naturality h' (Quiver.Hom.op b).toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (𝟙 T'))) =
      (component p U').map (Iso.hom μ) ≫
        (Pseudofunctor.StrongTrans.naturality p (Quiver.Hom.op b).toLoc).hom.toNatTrans.app
          (CategoricalPullback.fst l) ≫
        (restrict S b).map (CategoricalPullback.Hom.snd (Iso.hom (CategoricalPullback.iso l)))) ∧
    (CategoricalPullback.Hom.fst (Iso.hom (CategoricalPullback.iso l')) ≫ ((component g U).map (Iso.hom ea) ≫
        (Pseudofunctor.StrongTrans.naturality g (Quiver.Hom.op a).toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (𝟙 T)))) ≫
          (restrict X a).map (CategoricalPullback.Hom.fst (Iso.inv (CategoricalPullback.iso l))) ≫
            (squareZeroRestrictionSquareIso X w).hom.app (CategoricalPullback.fst l) =
      (restrict X j).map (Iso.hom μ))

set_option hygiene false in
set_option quotPrecheck false in
local notation "Yᵢ" => twoFibreProductStack p h'
set_option hygiene false in
set_option quotPrecheck false in
local notation "Yⱼ" => twoFibreProductStack p (sb ≫ h')
set_option hygiene false in
set_option quotPrecheck false in
local notation "tᵢ" => (squareZeroBaseChangedPoint i p g h' γ).1
set_option hygiene false in
set_option quotPrecheck false in
local notation "tⱼ" => (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γu).1
set_option hygiene false in
set_option quotPrecheck false in
local notation "Pᵢ" l:max => squareZeroBaseChangedLiftPoint i p g h' γ l
set_option hygiene false in
set_option quotPrecheck false in
local notation "Pⱼ" l:max => squareZeroBaseChangedLiftPoint j p (sa ≫ g) (sb ≫ h') γu l
set_option hygiene false in
set_option quotPrecheck false in
local notation "rᵢ" l:max => (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ l).exists.choose
set_option hygiene false in
set_option quotPrecheck false in
local notation "rⱼ" l:max =>
  (squareZeroBaseChangedLiftReduction_existsUnique j p (sa ≫ g) (sb ≫ h') γu l).exists.choose

section RestrictedPair

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
  (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
  (sa : Rep U ⟶ Rep T) (sb : Rep U' ⟶ Rep T') (g : Rep T ⟶ X.toSchPseudofunctor)
  (m : (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
  (eFst : m ≫ (Pr₁ p h') ≅ (Pr₁ p (sb ≫ h')))
  (eSnd : m ≫ (Pr₂ p h') ≅ (Pr₂ p (sb ≫ h')) ≫ sb)
  (hm : eFst.hom ▷ p ≫ (twoFibreProductComm.{u, u + 1} p (sb ≫ h') ≪≫ (α_ (Pr₂ p (sb ≫ h')) sb h').symm).hom =
    (α_ m (Pr₁ p h') p).hom ≫ m ◁ (twoFibreProductComm.{u, u + 1} p h').hom ≫
      (α_ m (Pr₂ p h') h').inv ≫ eSnd.hom ▷ h')
  (γ : g ≫ p ≅ schemeStackMap i ≫ h') (γu : (sa ≫ g) ≫ p ≅ schemeStackMap j ≫ (sb ≫ h'))
  (Θ : (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γu).1 ≫ m ≅ sa ≫ (squareZeroBaseChangedPoint i p g h' γ).1)
  (hΘ : Θ.hom ▷ (Pr₁ p h') = ((α_ (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γu).1 m (Pr₁ p h')) ≪≫
    Bicategory.whiskerLeftIso (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γu).1 eFst ≪≫
      (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γu).2.1 ≪≫
    ((α_ sa (squareZeroBaseChangedPoint i p g h' γ).1 (Pr₁ p h')) ≪≫
      Bicategory.whiskerLeftIso sa (squareZeroBaseChangedPoint i p g h' γ).2.1).symm).hom)
  (ew : sa ≫ schemeStackMap i ≅ schemeStackMap j ≫ sb)
  (ea : (component sa U).obj (ULift.up (Discrete.mk (𝟙 U))) ≅
    (restrict (schemeStack T) a).obj (ULift.up (Discrete.mk (𝟙 T))))
  (eb : (component sb U').obj (ULift.up (Discrete.mk (𝟙 U'))) ≅
    (restrict (schemeStack T') b).obj (ULift.up (Discrete.mk (𝟙 T'))))

include hm hΘ in
/-- **The square of a pair of lifts restricts to the square of the pair of the restrictions**: the two maps to the
self fibre products `D₁`, `D₂` are compared by a 2-cell which is compatible with the two squares. The self fibre
products enter by their projections, the cells of their diagonals and the uniqueness part of the universal
property. -/
theorem exists_restrictedPairCell {D₁ D₂ : StackInGroupoids.{u}}
    (δ₁ : (Yᵢ).toSchPseudofunctor ⟶ D₁.toSchPseudofunctor) (f₁ f₁' : D₁.toSchPseudofunctor ⟶ (Yᵢ).toSchPseudofunctor)
    (z₁ : δ₁ ≫ f₁ ≅ 𝟙 (Yᵢ).toSchPseudofunctor) (z₁' : δ₁ ≫ f₁' ≅ 𝟙 (Yᵢ).toSchPseudofunctor)
    (δ₂ : (Yⱼ).toSchPseudofunctor ⟶ D₂.toSchPseudofunctor) (f₂ f₂' : D₂.toSchPseudofunctor ⟶ (Yⱼ).toSchPseudofunctor)
    (z₂ : δ₂ ≫ f₂ ≅ 𝟙 (Yⱼ).toSchPseudofunctor) (z₂' : δ₂ ≫ f₂' ≅ 𝟙 (Yⱼ).toSchPseudofunctor)
    (κ : f₁ ≫ (Pr₂ p h') ≅ f₁' ≫ (Pr₂ p h'))
    (huniv : ∀ (K : SchPseudofunctor.{u}) (L L' : K ⟶ D₁.toSchPseudofunctor) (μA : L ≫ f₁ ⟶ L' ≫ f₁)
      (μB : L ≫ f₁' ⟶ L' ≫ f₁'),
      μA ▷ (Pr₂ p h') ≫ (α_ L' f₁ (Pr₂ p h')).hom ≫ L' ◁ κ.hom ≫ (α_ L' f₁' (Pr₂ p h')).inv =
        (α_ L f₁ (Pr₂ p h')).hom ≫ L ◁ κ.hom ≫ (α_ L f₁' (Pr₂ p h')).inv ≫ μB ▷ (Pr₂ p h') →
      ∃! ν : L ⟶ L', ν ▷ f₁ = μA ∧ ν ▷ f₁' = μB)
    (n : D₂.toSchPseudofunctor ⟶ D₁.toSchPseudofunctor) (c : n ≫ f₁ ≅ f₂ ≫ m) (c' : n ≫ f₁' ≅ f₂' ≫ m)
    (ε : m ≫ δ₁ ≅ δ₂ ≫ n)
    (H : Pseudofunctor.StrongTrans.associator m δ₁ f₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m z₁ ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm z₂) m ≪≫
                Pseudofunctor.StrongTrans.associator δ₂ f₂ m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε f₁ ≪≫
        Pseudofunctor.StrongTrans.associator δ₂ n f₁ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) δ₂ c)
    (H' : Pseudofunctor.StrongTrans.associator m δ₁ f₁' ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m z₁' ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm z₂') m ≪≫
                Pseudofunctor.StrongTrans.associator δ₂ f₂' m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε f₁' ≪≫
        Pseudofunctor.StrongTrans.associator δ₂ n f₁' ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) δ₂ c')
    (x y : Lifts[i, p, g, h', γ; T, T']) (x' y' : Lifts[j, p, (sa ≫ g), (sb ≫ h'), γu; U, U'])
    (hx : Restricts[x, x']) (hy : Restricts[y, y'])
    (k₁ : Rep T' ⟶ D₁.toSchPseudofunctor) (σ₁ : tᵢ ≫ δ₁ ≅ schemeStackMap i ≫ k₁)
    (V₁ : (HasValue[i, tᵢ, (Pᵢ x), (rᵢ x); δ₁, f₁, z₁, k₁, σ₁; Yᵢ, T, T']) ∧
      (HasValue[i, tᵢ, (Pᵢ y), (rᵢ y); δ₁, f₁', z₁', k₁, σ₁; Yᵢ, T, T']))
    (k₂ : Rep U' ⟶ D₂.toSchPseudofunctor) (σ₂ : tⱼ ≫ δ₂ ≅ schemeStackMap j ≫ k₂)
    (V₂ : (HasValue[j, tⱼ, (Pⱼ x'), (rⱼ x'); δ₂, f₂, z₂, k₂, σ₂; Yⱼ, U, U']) ∧
      (HasValue[j, tⱼ, (Pⱼ y'), (rⱼ y'); δ₂, f₂', z₂', k₂, σ₂; Yⱼ, U, U'])) :
    ∃ β : k₂ ≫ n ≅ sb ≫ k₁,
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) Θ δ₁ ≪≫
          (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ σ₁ ≪≫
            (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso ew _ ≪≫ Bicategory.associator _ _ _) =
        (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ε ≪≫
          (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso σ₂ _ ≪≫
            Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ β := by
  have Ex := exists_liftCells_of_restrictedLift w p h' sa sb g m eFst eSnd hm γ γu Θ hΘ ew ea eb x x' hx
    δ₁ f₁ z₁ k₁ σ₁ V₁.1 δ₂ f₂ z₂ k₂ σ₂ V₂.1
  have Ey := exists_liftCells_of_restrictedLift w p h' sa sb g m eFst eSnd hm γ γu Θ hΘ ew ea eb y y' hy
    δ₁ f₁' z₁' k₁ σ₁ V₁.2 δ₂ f₂' z₂' k₂ σ₂ V₂.2
  exact exists_liftPairCell_of_lifts (𝓑 := SchPseudofunctor.{u}) (κ := κ) huniv
    (fun K x y μ ν => schemeStack_twoCell_eq K x y μ ν) H H' Ex Ey

end RestrictedPair

end HodgeAtoms.Stack
