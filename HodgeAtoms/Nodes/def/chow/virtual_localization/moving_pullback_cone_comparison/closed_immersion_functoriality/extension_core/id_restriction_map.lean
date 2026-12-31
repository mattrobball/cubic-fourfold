module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
/-- Restricting a section after identity pullback gives the original restriction. -/
theorem coneSpecialization_idRestrictionMap {W : StackInGroupoids.{0}}
    (N : StackFiniteLocallyFreeModule W) {x y : W.toSchPseudofunctor.CoGrothendieck}
    (f : y ⟶ x) :
    let U := stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N
    ∀ (v : U.carrier.val.obj (op x)), U.carrier.val.map f.op v = N.carrier.val.map f.op v := by
  intro U v
  have h {L L' : StackFiniteLocallyFreeModule W} (h : L = L') :
      HEq (L.carrier.val.map f.op) (L'.carrier.val.map f.op) := by
    cases h
    rfl
  have he : U.carrier.val.map f.op = N.carrier.val.map f.op :=
    eq_of_heq (h (stackFiniteLocallyFree_pullback_id_eq N))
  rw [he]
  rfl

end HodgeAtoms.Stack
