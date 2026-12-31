module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPairSquare_exists

/-!
# The two projections of the square of a pair of lifts

Two lifts of a square over a thickening form a square to the relative diagonal of the base change. The two
composites of this square with the projections are the points of the two lifts.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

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
set_option quotPrecheck false in
local notation "LiftOf" i:max p:max g:max h:max γ:max T:max T':max =>
  squareZeroLiftCategory i p (TestPoint g T) (TestPoint h T')
    (squareZeroFibreComparison i p g h γ)

/-- The condition of `exists_liftRingMap` for the first projection, in terms of the components of the
comparison in the fibre product. -/
private theorem liftPoint_fst {W V : StackInGroupoids.{u}} (q : StackInGroupoids.Hom W V)
    (δ : W.toSchPseudofunctor ⟶ (twoFibreProductStack q q).toSchPseudofunctor)
    {T T' : Scheme.{u}} (i : T ⟶ T') (t : Rep T ⟶ W.toSchPseudofunctor)
    (s : Rep T' ⟶ (twoFibreProductStack q q).toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
    (Q : CategoricalPullback (component q T') (component q T'))
    (r : (restrict W i).obj Q.fst ≅ TestPoint t T)
    (e : (component s T').obj (ULift.up (Discrete.mk (𝟙 T'))) ≅ Q)
    (v : (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q) T).obj
        ((component δ T).obj (TestPoint t T)) ⟶ TestPoint t T)
    (hc : (squareZeroFibreComparison (X := W) (S := twoFibreProductStack q q) i δ t s θ ≪≫
          (restrict (twoFibreProductStack q q) i).mapIso e).hom.fst ≫ r.hom = v) :
    ∃ m₀ : (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q) T').obj (TestPoint s T') ≅ Q.fst,
      (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q) T).map
            (squareZeroFibreComparison i δ t s θ).hom ≫
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q).naturality i.op.toLoc).hom.toNatTrans.app
              (TestPoint s T') ≫
            (restrict W i).map m₀.hom ≫ r.hom = v :=
  ⟨(CategoricalPullback.π₁ (component q T') (component q T')).mapIso e,
    Eq.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.assoc _ _ _).symm) hc⟩

/-- The condition of `exists_liftRingMap` for the second projection, in terms of the components of the
comparison in the fibre product. -/
private theorem liftPoint_snd {W V : StackInGroupoids.{u}} (q : StackInGroupoids.Hom W V)
    (δ : W.toSchPseudofunctor ⟶ (twoFibreProductStack q q).toSchPseudofunctor)
    {T T' : Scheme.{u}} (i : T ⟶ T') (t : Rep T ⟶ W.toSchPseudofunctor)
    (s : Rep T' ⟶ (twoFibreProductStack q q).toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
    (Q : CategoricalPullback (component q T') (component q T'))
    (r : (restrict W i).obj Q.snd ≅ TestPoint t T)
    (e : (component s T').obj (ULift.up (Discrete.mk (𝟙 T'))) ≅ Q)
    (v : (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q) T).obj
        ((component δ T).obj (TestPoint t T)) ⟶ TestPoint t T)
    (hc : (squareZeroFibreComparison (X := W) (S := twoFibreProductStack q q) i δ t s θ ≪≫
          (restrict (twoFibreProductStack q q) i).mapIso e).hom.snd ≫ r.hom = v) :
    ∃ m₀ : (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q) T').obj (TestPoint s T') ≅ Q.snd,
      (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q) T).map
            (squareZeroFibreComparison i δ t s θ).hom ≫
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q).naturality i.op.toLoc).hom.toNatTrans.app
              (TestPoint s T') ≫
            (restrict W i).map m₀.hom ≫ r.hom = v :=
  ⟨(CategoricalPullback.π₂ (component q T') (component q T')).mapIso e,
    Eq.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.assoc _ _ _).symm) hc⟩

variable {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')

set_option hygiene false in
set_option quotPrecheck false in
local notation "Y₀" => twoFibreProductStack p h'
set_option hygiene false in
set_option quotPrecheck false in
local notation "q₀" => (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h' :
  StackInGroupoids.Hom Y₀ (schemeStack T'))
set_option hygiene false in
set_option quotPrecheck false in
local notation "D₀" => twoFibreProductStack (X := Y₀) (Y := schemeStack T') (Z := Y₀) q₀ q₀
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ₀" => (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q₀ :
  StackInGroupoids.Hom Y₀ D₀)
set_option hygiene false in
set_option quotPrecheck false in
local notation "t₀" => (squareZeroBaseChangedPoint i p g h' γ).1
set_option hygiene false in
set_option quotPrecheck false in
local notation "Universal₀" => (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
    (F := (Y₀).toSchPseudofunctor) (G := (schemeStack T').toSchPseudofunctor)
    (H := (Y₀).toSchPseudofunctor) q₀ q₀ (Y₀).toSchPseudofunctor).1 (𝟙 _) (𝟙 _)
    (Iso.refl ((𝟙 _) ≫ q₀))

/-- The value of an invertible 2-cell at an object. -/
private theorem isoApp_app_hom {X Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    {f g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (α : f ≅ g)
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op T⟩)).app x).hom =
      (α.hom.as.app ⟨op T⟩).toNatTrans.app x := by
  rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]

/-- The first projection of a square whose value is the pair `(x, y)` is the point of `x`. -/
private theorem pairPoint_fst (x y : LiftOf i p g h' γ T T')
    (s : Rep T' ⟶ (D₀).toSchPseudofunctor) (θ : t₀ ≫ δ₀ ≅ schemeStackMap i ≫ s)
    (e : (component s T').obj (ULift.up (Discrete.mk (𝟙 T'))) ≅ squareZeroBaseChangedLiftPair i p g h' γ x y)
    (hc : (squareZeroFibreComparison (X := Y₀) (S := D₀) i δ₀ t₀ s θ ≪≫
              (restrict D₀ i).mapIso e).hom.fst ≫
            (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose.hom =
          ((Universal₀).choose_spec.choose.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t₀ T)) :
    (∃ m₀ : (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀) T').obj
          (TestPoint s T') ≅ squareZeroBaseChangedLiftPoint i p g h' γ x,
        (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀) T).map
              (squareZeroFibreComparison i δ₀ t₀ s θ).hom ≫
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀).naturality
                i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict Y₀ i).map m₀.hom ≫
                (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose.hom =
          ((Universal₀).choose_spec.choose.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t₀ T)) := by
  have key := liftPoint_fst (W := Y₀) (V := schemeStack T') q₀ δ₀ i t₀ s θ
  exact key (squareZeroBaseChangedLiftPair i p g h' γ x y)
    (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose e _ hc

/-- The second projection of a square whose value is the pair `(x, y)` is the point of `y`. -/
private theorem pairPoint_snd (x y : LiftOf i p g h' γ T T')
    (s : Rep T' ⟶ (D₀).toSchPseudofunctor) (θ : t₀ ≫ δ₀ ≅ schemeStackMap i ≫ s)
    (e : (component s T').obj (ULift.up (Discrete.mk (𝟙 T'))) ≅ squareZeroBaseChangedLiftPair i p g h' γ x y)
    (hc : (squareZeroFibreComparison (X := Y₀) (S := D₀) i δ₀ t₀ s θ ≪≫
              (restrict D₀ i).mapIso e).hom.snd ≫
            (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose.hom =
          ((Universal₀).choose_spec.choose_spec.choose.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t₀ T)) :
    (∃ m₀ : (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀) T').obj
          (TestPoint s T') ≅ squareZeroBaseChangedLiftPoint i p g h' γ y,
        (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀) T).map
              (squareZeroFibreComparison i δ₀ t₀ s θ).hom ≫
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀).naturality
                i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict Y₀ i).map m₀.hom ≫
                (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose.hom =
          ((Universal₀).choose_spec.choose_spec.choose.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t₀ T)) := by
  have key := liftPoint_snd (W := Y₀) (V := schemeStack T') q₀ δ₀ i t₀ s θ
  exact key (squareZeroBaseChangedLiftPair i p g h' γ x y)
    (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose e _ hc

/-- The value of the square of a pair of lifts, with its two projections. -/
private theorem pairSquare_value (x y : LiftOf i p g h' γ T T') :
    ∃ e : (component (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y).choose T').obj
        (ULift.up (Discrete.mk (𝟙 T'))) ≅ squareZeroBaseChangedLiftPair i p g h' γ x y,
      (squareZeroFibreComparison (X := Y₀) (S := D₀) i δ₀ t₀ _ (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y).choose_spec.choose ≪≫
              (restrict D₀ i).mapIso e).hom.fst ≫
            (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose.hom =
          ((Universal₀).choose_spec.choose.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t₀ T) ∧
      (squareZeroFibreComparison (X := Y₀) (S := D₀) i δ₀ t₀ _ (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y).choose_spec.choose ≪≫
              (restrict D₀ i).mapIso e).hom.snd ≫
            (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose.hom =
          ((Universal₀).choose_spec.choose_spec.choose.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t₀ T) := by
  obtain ⟨e, h₁, h₂⟩ :=
    (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y).choose_spec.choose_spec
  exact ⟨e, h₁.trans (isoApp_app_hom (Universal₀).choose_spec.choose (TestPoint t₀ T)),
    h₂.trans (isoApp_app_hom (Universal₀).choose_spec.choose_spec.choose (TestPoint t₀ T))⟩

/-- Let `x`, `y` be two lifts. The two composites of the square of the pair `(x, y)` with the projections of
the self fibre product are the points of `x` and of `y`. -/
@[blueprint "square_zero_lift_pair_point"]
theorem liftPairSquare_points (x y : LiftOf i p g h' γ T T')
    (s : Rep T' ⟶ (D₀).toSchPseudofunctor) (θ : t₀ ≫ δ₀ ≅ schemeStackMap i ≫ s)
    (hs : s = (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y).choose)
    (hθ : θ ≍ (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y).choose_spec.choose) :
    (∃ m₀ : (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀) T').obj
          (TestPoint s T') ≅ squareZeroBaseChangedLiftPoint i p g h' γ x,
        (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀) T).map
              (squareZeroFibreComparison i δ₀ t₀ s θ).hom ≫
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀).naturality
                i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict Y₀ i).map m₀.hom ≫
                (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose.hom =
          ((Universal₀).choose_spec.choose.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t₀ T)) ∧
    (∃ m₀ : (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀) T').obj
          (TestPoint s T') ≅ squareZeroBaseChangedLiftPoint i p g h' γ y,
        (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀) T).map
              (squareZeroFibreComparison i δ₀ t₀ s θ).hom ≫
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀).naturality
                i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict Y₀ i).map m₀.hom ≫
                (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose.hom =
          ((Universal₀).choose_spec.choose_spec.choose.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t₀ T)) := by
  subst hs
  obtain rfl := eq_of_heq hθ
  obtain ⟨e, h₁, h₂⟩ := pairSquare_value i p g h' γ x y
  exact ⟨pairPoint_fst i p g h' γ x y _ _ e h₁, pairPoint_snd i p g h' γ x y _ _ e h₂⟩

end HodgeAtoms.Stack
