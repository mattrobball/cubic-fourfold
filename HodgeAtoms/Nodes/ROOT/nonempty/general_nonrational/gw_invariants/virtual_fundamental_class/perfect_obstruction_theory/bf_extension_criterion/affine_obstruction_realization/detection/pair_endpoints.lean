module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.lift_of_base_change_point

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


/-- A chosen section through the closed point gives an initial lift whose
pair with any other lift has that section as its first projection. -/
theorem affineObstruction_pair_endpoints
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h') :
    let Y := twoFibreProductStack (X := X) (Y := S) (Z := schemeStack T') p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') :=
      TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p h'
    let t := (squareZeroBaseChangedPoint i p g h' γ).1
    ∀ (r : Rep T' ⟶ Y.toSchPseudofunctor), (t ≅ schemeStackMap i ≫ r) →
      (r ≫ q ≅ 𝟙 (Rep T')) →
      ∃ y : LiftOf i p g h' γ T T', ∀ x : LiftOf i p g h' γ T T',
        let k := (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ y x).choose
        Nonempty (k ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q q ≅ r) := by
  intro Y q t r hr hs
  let e := squareZeroFibreComparison (X := Y) (S := Y) i (𝟙 Y.toSchPseudofunctor) t r
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) t) ≪≫ hr)
  let er := (StackInGroupoids.yonedaEquiv T' (schemeStack T')).functor.mapIso hs
  obtain ⟨y, κ, -⟩ := exists_squareZeroLift_of_point i p g h' γ (TestPoint r T') e.symm er
  refine ⟨y, ?_⟩
  intro x k
  obtain ⟨⟨m, -⟩, -⟩ := liftPairSquare_points i p g h' γ y x _ _ rfl HEq.rfl
  exact ⟨(StackInGroupoids.yonedaEquiv T' Y).functor.preimageIso (m ≪≫ κ)⟩

end HodgeAtoms.Stack
