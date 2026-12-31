module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftReduction_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_restriction_cells

/-!
# The factorizations given by a lift and by its restriction

The two lifts are given as objects of the categories of lifts, and the points of the base changes and their
reductions are the chosen ones.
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

section RestrictedLift

/-- The value of an invertible 2-cell at an object, through its components. -/
private theorem twoCell_value {X Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    {f g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (α : f ≅ g) (x : Fibre X T) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op T⟩)).app x).hom = (ValueAt[α, T] x) := by
  rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]

/-- The defining equation of the reduction of the point of a lift. -/
private theorem liftReduction_value {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (g : Rep T ⟶ X.toSchPseudofunctor)
    (h' : Rep T' ⟶ S.toSchPseudofunctor) (γ : g ≫ p ≅ schemeStackMap i ≫ h') (l : Lifts[i, p, g, h', γ; T, T']) :
    (component (Pr₁ p h') T).map (rᵢ l).hom ≫
        (ValueAt[(squareZeroBaseChangedPoint i p g h' γ).2.1, T] (ULift.up (Discrete.mk (𝟙 T)))) =
      l.iso.hom.fst :=
  (congrArg ((component (Pr₁ p h') T).map (rᵢ l).hom ≫ ·)
    (twoCell_value (X := schemeStack T) (Y := X) (squareZeroBaseChangedPoint i p g h' γ).2.1
      (ULift.up (Discrete.mk (𝟙 T)))).symm).trans
    (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ l).exists.choose_spec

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
/-- **The factorizations given by a lift and by its restriction**, for the squares which have the values of the
two lifts under a projection. -/
theorem exists_liftCells_of_restrictedLift (l : Lifts[i, p, g, h', γ; T, T'])
    (l' : Lifts[j, p, (sa ≫ g), (sb ≫ h'), γu; U, U']) (hl : Restricts[l, l'])
    {D₁ D₂ : StackInGroupoids.{u}}
    (δ₁ : (Yᵢ).toSchPseudofunctor ⟶ D₁.toSchPseudofunctor) (f₁ : D₁.toSchPseudofunctor ⟶ (Yᵢ).toSchPseudofunctor)
    (z₁ : δ₁ ≫ f₁ ≅ 𝟙 (Yᵢ).toSchPseudofunctor) (k₁ : Rep T' ⟶ D₁.toSchPseudofunctor)
    (σ₁ : tᵢ ≫ δ₁ ≅ schemeStackMap i ≫ k₁)
    (V₁ : HasValue[i, tᵢ, (Pᵢ l), (rᵢ l); δ₁, f₁, z₁, k₁, σ₁; Yᵢ, T, T'])
    (δ₂ : (Yⱼ).toSchPseudofunctor ⟶ D₂.toSchPseudofunctor) (f₂ : D₂.toSchPseudofunctor ⟶ (Yⱼ).toSchPseudofunctor)
    (z₂ : δ₂ ≫ f₂ ≅ 𝟙 (Yⱼ).toSchPseudofunctor) (k₂ : Rep U' ⟶ D₂.toSchPseudofunctor)
    (σ₂ : tⱼ ≫ δ₂ ≅ schemeStackMap j ≫ k₂)
    (V₂ : HasValue[j, tⱼ, (Pⱼ l'), (rⱼ l'); δ₂, f₂, z₂, k₂, σ₂; Yⱼ, U, U']) :
    ∃ (M₁ : Rep T' ⟶ (twoFibreProductStack p h').toSchPseudofunctor) (ρ₁ : tᵢ ≅ schemeStackMap i ≫ M₁)
      (e₁ : k₁ ≫ f₁ ≅ M₁)
      (M₂ : Rep U' ⟶ (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor) (ρ₂ : tⱼ ≅ schemeStackMap j ≫ M₂)
      (e₂ : k₂ ≫ f₂ ≅ M₂) (β : M₂ ≫ m ≅ sb ≫ M₁),
      Θ ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sa ρ₁ ≪≫
          (Pseudofunctor.StrongTrans.associator sa (schemeStackMap i) M₁).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ew M₁ ≪≫
              Pseudofunctor.StrongTrans.associator (schemeStackMap j) sb M₁) =
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρ₂ m ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap j) M₂ m) ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap j) β ∧
      LiftEq[i, tᵢ, M₁, ρ₁; δ₁, f₁, z₁, k₁, σ₁, e₁] ∧ LiftEq[j, tⱼ, M₂, ρ₂; δ₂, f₂, z₂, k₂, σ₂, e₂] := by
  obtain ⟨μ, hφ, hx⟩ := hl
  exact exists_liftCells_of_restriction w p h' sa sb g m eFst eSnd hm tⱼ tᵢ Θ
    (squareZeroBaseChangedPoint i p g h' γ).2.1 (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γu).2.1 hΘ ew ea eb
    l.fst ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso l.iso)
    l'.fst ((CategoricalPullback.π₂ (component p U) (restrict S j)).mapIso l'.iso) μ hφ
    ((CategoricalPullback.π₁ (component p T) (restrict S i)).mapIso l.iso)
    ((CategoricalPullback.π₁ (component p U) (restrict S j)).mapIso l'.iso) hx (rᵢ l) (rⱼ l')
    (liftReduction_value i p g h' γ l) (liftReduction_value j p (sa ≫ g) (sb ≫ h') γu l')
    δ₁ f₁ z₁ k₁ σ₁ V₁ δ₂ f₂ z₂ k₂ σ₂ V₂

end RestrictedLift

end HodgeAtoms.Stack
