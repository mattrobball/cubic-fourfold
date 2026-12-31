module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_cell_cube
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPairSquare_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_cell_cube.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.restricted_lift_pair_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.relative_diagonal_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_point

/-!
# The chosen squares of a pair of lifts and of the restricted pair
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

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

set_option hygiene false in
set_option quotPrecheck false in
/-- The universal data of the diagonal. -/
local notation "DiagonalData" W:max V:max q:max =>
  (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
    (F := StackInGroupoids.toSchPseudofunctor W) (G := StackInGroupoids.toSchPseudofunctor V)
    (H := StackInGroupoids.toSchPseudofunctor W) q q (StackInGroupoids.toSchPseudofunctor W)).1
      (𝟙 (StackInGroupoids.toSchPseudofunctor W)) (𝟙 (StackInGroupoids.toSchPseudofunctor W))
        (Iso.refl (𝟙 (StackInGroupoids.toSchPseudofunctor W) ≫ q))

set_option hygiene false in
set_option quotPrecheck false in
/-- The 2-cell of the diagonal with the first projection. -/
local notation "CellFst" W:max V:max q:max => Exists.choose (Exists.choose_spec (DiagonalData W V q))

set_option hygiene false in
set_option quotPrecheck false in
/-- The 2-cell of the diagonal with the second projection. -/
local notation "CellSnd" W:max V:max q:max =>
  Exists.choose (Exists.choose_spec (Exists.choose_spec (DiagonalData W V q)))

section RestrictedDiagonal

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
/-- **The chosen square of a pair of lifts restricts to the chosen square of the restricted pair**, along a map of
the self fibre products which is compatible with the two projections and with the relative diagonals. -/
theorem exists_restrictedDiagonalCell
    (x y : Lifts[i, p, g, h', γ; T, T']) (x' y' : Lifts[j, p, (sa ≫ g), (sb ≫ h'), γu; U, U'])
    (hx : Restricts[x, x']) (hy : Restricts[y, y']) :
    let Yi := twoFibreProductStack (X := X) (Y := S) (Z := schemeStack T') p h'
    let Yj := twoFibreProductStack (X := X) (Y := S) (Z := schemeStack U') p (sb ≫ h')
    let qi : StackInGroupoids.Hom Yi (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let qj : StackInGroupoids.Hom Yj (schemeStack U') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p (sb ≫ h')
    let Di := twoFibreProductStack (X := Yi) (Y := schemeStack T') (Z := Yi) qi qi
    let Dj := twoFibreProductStack (X := Yj) (Y := schemeStack U') (Z := Yj) qj qj
    let δi : StackInGroupoids.Hom Yi Di := StackDiagonal qi
    let δj : StackInGroupoids.Hom Yj Dj := StackDiagonal qj
    let Pi := squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y
    let Pj := squareZeroBaseChangedLiftPairSquare_exists j p (sa ≫ g) (sb ≫ h') γu x' y'
    ∃ (n : Dj.toSchPseudofunctor ⟶ Di.toSchPseudofunctor) (c : n ≫ (Fst qi) ≅ (Fst qj) ≫ m)
      (c' : n ≫ (Snd qi) ≅ (Snd qj) ≫ m) (ε : m ≫ δi ≅ δj ≫ n),
      (Pseudofunctor.StrongTrans.associator m (StackDiagonal qi) (Fst qi) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellFst Yi (schemeStack T') qi) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellFst Yj (schemeStack U') qj)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal qj) (Fst qj) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε (Fst qi) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal qj) n (Fst qi) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal qj) c) ∧
      (Pseudofunctor.StrongTrans.associator m (StackDiagonal qi) (Snd qi) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellSnd Yi (schemeStack T') qi) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellSnd Yj (schemeStack U') qj)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal qj) (Snd qj) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε (Snd qi) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal qj) n (Snd qi) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal qj) c') ∧
      ∃ β : Pj.choose ≫ n ≅ sb ≫ Pi.choose,
        TwoCellCubeCommutes (B := SchPseudofunctor.{u}) ε ew Pi.choose_spec.choose Pj.choose_spec.choose Θ β := by
  intro Yi Yj qi qj Di Dj δi δj Pi Pj
  obtain ⟨n, c, c', ε, H, H'⟩ := exists_relativeDiagonalSquare (W₁ := Yi) (V₁ := schemeStack T') (W₂ := Yj)
    (V₂ := schemeStack U') qi qj m sb eSnd
  refine ⟨n, c, c', ε, H, H', ?_⟩
  have V₁ := liftPairSquare_points i p g h' γ x y Pi.choose Pi.choose_spec.choose rfl HEq.rfl
  have V₂ := liftPairSquare_points j p (sa ≫ g) (sb ≫ h') γu x' y' Pj.choose Pj.choose_spec.choose rfl HEq.rfl
  obtain ⟨β, hβ⟩ := exists_restrictedPairCell w p h' sa sb g m eFst eSnd hm γ γu Θ hΘ ew ea eb (D₁ := Di) (D₂ := Dj) δi
    (Fst qi) (Snd qi) (CellFst Yi (schemeStack T') qi) (CellSnd Yi (schemeStack T') qi) δj
    (Fst qj) (Snd qj) (CellFst Yj (schemeStack U') qj) (CellSnd Yj (schemeStack U') qj)
    (twoFibreProductComm.{u, u + 1} qi qi)
    (fun K => (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u}) qi qi K).2) n c c' ε H H'
    x y x' y' hx hy _ _ V₁ _ _ V₂
  exact ⟨β, (twoCellCubeCommutes_iff (B := SchPseudofunctor.{u}) ε ew _ _ Θ β).mpr hβ⟩

end RestrictedDiagonal

/-- The preceding statement for maps `gu`, `hu` which are equal to the restrictions `sa ≫ g` and `sb ≫ h'`. The
compatibilities are given for the data over the restrictions which correspond to the given data. -/
theorem exists_restrictedDiagonalCell_of_eq {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'}
    {j : U ⟶ U'} {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (sa : Rep U ⟶ Rep T) (sb : Rep U' ⟶ Rep T') (g : Rep T ⟶ X.toSchPseudofunctor)
    (gu : Rep U ⟶ X.toSchPseudofunctor) (hu : Rep U' ⟶ S.toSchPseudofunctor)
    (hgu : gu = sa ≫ g) (hhu : hu = sb ≫ h')
    (m : (twoFibreProductStack p hu).toSchPseudofunctor ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
    (eFst : m ≫ (Pr₁ p h') ≅ (Pr₁ p hu)) (eSnd : m ≫ (Pr₂ p h') ≅ (Pr₂ p hu) ≫ sb)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h') (γu : gu ≫ p ≅ schemeStackMap j ≫ hu)
    (Θ : (squareZeroBaseChangedPoint j p gu hu γu).1 ≫ m ≅ sa ≫ (squareZeroBaseChangedPoint i p g h' γ).1)
    (ew : sa ≫ schemeStackMap i ≅ schemeStackMap j ≫ sb)
    (ea : (component sa U).obj (ULift.up (Discrete.mk (𝟙 U))) ≅
      (restrict (schemeStack T) a).obj (ULift.up (Discrete.mk (𝟙 T))))
    (eb : (component sb U').obj (ULift.up (Discrete.mk (𝟙 U'))) ≅
      (restrict (schemeStack T') b).obj (ULift.up (Discrete.mk (𝟙 T'))))
    (x y : Lifts[i, p, g, h', γ; T, T']) (x' y' : Lifts[j, p, gu, hu, γu; U, U'])
    (hdata : ∀ (m₀ : (twoFibreProductStack p (sb ≫ h')).toSchPseudofunctor ⟶
          (twoFibreProductStack p h').toSchPseudofunctor)
        (eFst₀ : m₀ ≫ (Pr₁ p h') ≅ (Pr₁ p (sb ≫ h'))) (eSnd₀ : m₀ ≫ (Pr₂ p h') ≅ (Pr₂ p (sb ≫ h')) ≫ sb)
        (γ₀ : (sa ≫ g) ≫ p ≅ schemeStackMap j ≫ (sb ≫ h'))
        (Θ₀ : (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γ₀).1 ≫ m₀ ≅
          sa ≫ (squareZeroBaseChangedPoint i p g h' γ).1)
        (x₀ y₀ : Lifts[j, p, (sa ≫ g), (sb ≫ h'), γ₀; U, U']),
      m₀ ≍ m → eFst₀ ≍ eFst → eSnd₀ ≍ eSnd → γ₀ ≍ γu → Θ₀ ≍ Θ → x₀ ≍ x' → y₀ ≍ y' →
      (eFst₀.hom ▷ p ≫ (twoFibreProductComm.{u, u + 1} p (sb ≫ h') ≪≫ (α_ (Pr₂ p (sb ≫ h')) sb h').symm).hom =
        (α_ m₀ (Pr₁ p h') p).hom ≫ m₀ ◁ (twoFibreProductComm.{u, u + 1} p h').hom ≫
          (α_ m₀ (Pr₂ p h') h').inv ≫ eSnd₀.hom ▷ h') ∧
      (Θ₀.hom ▷ (Pr₁ p h') = ((α_ (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γ₀).1 m₀ (Pr₁ p h')) ≪≫
        Bicategory.whiskerLeftIso (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γ₀).1 eFst₀ ≪≫
          (squareZeroBaseChangedPoint j p (sa ≫ g) (sb ≫ h') γ₀).2.1 ≪≫
        ((α_ sa (squareZeroBaseChangedPoint i p g h' γ).1 (Pr₁ p h')) ≪≫
          Bicategory.whiskerLeftIso sa (squareZeroBaseChangedPoint i p g h' γ).2.1).symm).hom) ∧
      Restricts[x, x₀] ∧ Restricts[y, y₀]) :
    let Yi := twoFibreProductStack (X := X) (Y := S) (Z := schemeStack T') p h'
    let Yj := twoFibreProductStack (X := X) (Y := S) (Z := schemeStack U') p hu
    let qi : StackInGroupoids.Hom Yi (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let qj : StackInGroupoids.Hom Yj (schemeStack U') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p hu
    let Di := twoFibreProductStack (X := Yi) (Y := schemeStack T') (Z := Yi) qi qi
    let Dj := twoFibreProductStack (X := Yj) (Y := schemeStack U') (Z := Yj) qj qj
    let δi : StackInGroupoids.Hom Yi Di := StackDiagonal qi
    let δj : StackInGroupoids.Hom Yj Dj := StackDiagonal qj
    let Pi := squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y
    let Pj := squareZeroBaseChangedLiftPairSquare_exists j p gu hu γu x' y'
    ∃ (n : Dj.toSchPseudofunctor ⟶ Di.toSchPseudofunctor) (c : n ≫ (Fst qi) ≅ (Fst qj) ≫ m)
      (c' : n ≫ (Snd qi) ≅ (Snd qj) ≫ m) (ε : m ≫ δi ≅ δj ≫ n),
      (Pseudofunctor.StrongTrans.associator m (StackDiagonal qi) (Fst qi) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellFst Yi (schemeStack T') qi) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellFst Yj (schemeStack U') qj)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal qj) (Fst qj) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε (Fst qi) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal qj) n (Fst qi) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal qj) c) ∧
      (Pseudofunctor.StrongTrans.associator m (StackDiagonal qi) (Snd qi) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellSnd Yi (schemeStack T') qi) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellSnd Yj (schemeStack U') qj)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal qj) (Snd qj) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε (Snd qi) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal qj) n (Snd qi) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal qj) c') ∧
      ∃ β : Pj.choose ≫ n ≅ sb ≫ Pi.choose,
        TwoCellCubeCommutes (B := SchPseudofunctor.{u}) ε ew Pi.choose_spec.choose Pj.choose_spec.choose Θ β := by
  subst hgu hhu
  obtain ⟨hm, hΘ, hx, hy⟩ := hdata m eFst eSnd γu Θ x' y' HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  exact exists_restrictedDiagonalCell w p h' sa sb g m eFst eSnd hm γ γu Θ hΘ ew ea eb x y x' y' hx hy


end HodgeAtoms.Stack
