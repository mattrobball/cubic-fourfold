module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftReduction_existsUnique
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-!
# A lift of a square gives a section of the base change
-/

public noncomputable section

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

/-- Let a square from `i : T ⟶ T'` to `p : X ⟶ S` have a lift. Then the projection
`X ×_S T' ⟶ T'` has a section `y` whose restriction along `i` is the point of `X ×_S T'` given by the
square. -/
@[blueprint "base_change_section_of_square_zero_lift"]
theorem exists_section_of_squareZeroLift
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (hL : Nonempty (squareZeroLiftCategory i p (TestPoint g T) (TestPoint h' T')
      (squareZeroFibreComparison i p g h' γ))) :
    ∃ y : Rep T' ⟶ (twoFibreProductStack p h').toSchPseudofunctor,
      Nonempty ((squareZeroBaseChangedPoint i p g h' γ).1 ≅ schemeStackMap i ≫ y) ∧
      Nonempty (y ≫ (show (twoFibreProductStack p h').toSchPseudofunctor ⟶ Rep T' from
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h') ≅ 𝟙 (Rep T')) := by
  obtain ⟨x⟩ := hL
  let Y := twoFibreProductStack p h'
  let q : Y.toSchPseudofunctor ⟶ Rep T' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
  let t := (squareZeroBaseChangedPoint i p g h' γ).1
  let y₀ := squareZeroBaseChangedLiftPoint i p g h' γ x
  let y : Rep T' ⟶ Y.toSchPseudofunctor := (StackInGroupoids.yonedaEquiv T' Y).inverse.obj y₀
  have ey : TestPoint y T' ≅ y₀ := (StackInGroupoids.yonedaEquiv T' Y).counitIso.app y₀
  let r : (restrict Y i).obj y₀ ≅ TestPoint t T :=
    (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose
  let eci : (component (schemeStackMap i) T).obj (ULift.up (Discrete.mk (𝟙 T))) ≅
      (restrict (schemeStack T') i).obj (ULift.up (Discrete.mk (𝟙 T'))) :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  let τ : TestPoint (schemeStackMap i ≫ y) T ≅ (restrict Y i).obj (TestPoint y T') :=
    (component y T).mapIso eci ≪≫
      (Cat.Hom.toNatIso (y.naturality i.op.toLoc)).app _
  let a : TestPoint t T ≅ TestPoint (schemeStackMap i ≫ y) T :=
    r.symm ≪≫ ((restrict Y i).mapIso ey).symm ≪≫ τ.symm
  refine ⟨y, ⟨(StackInGroupoids.yonedaEquiv T Y).functor.preimageIso a⟩, ?_⟩
  let b : TestPoint (y ≫ q) T' ≅ TestPoint (𝟙 (Rep T')) T' := (component q T').mapIso ey
  exact ⟨(StackInGroupoids.yonedaEquiv T' (schemeStack T')).functor.preimageIso b⟩

end HodgeAtoms.Stack
