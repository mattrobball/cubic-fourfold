module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.EqToHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.comm_ring_universe_lift

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w r

/-- Universe lift conjugates an equality of commutative-ring functors, and the
objectwise ring isomorphisms induced by that equality are natural. -/
theorem eqToHom_ulift_ring_natural
    {C : Type u} [Category.{v} C]
    {F G : C ⥤ CommRingCat.{w}}
    (h : F = G) {X Y : C} (f : X ⟶ Y) :
    let liftHom {A B : CommRingCat.{w}} (φ : A ⟶ B) :
        RingCat.of (ULift.{r, w} A) ⟶ RingCat.of (ULift.{r, w} B) :=
      RingCat.ofHom (RingHom.ulift.{r, r} φ.hom)
    let L := HodgeAtoms.commRingUniverseLift ⋙ (forget₂ CommRingCat RingCat)
    let e (Z : C) :
        RingCat.of (ULift.{r, w} (F.obj Z)) ≅ RingCat.of (ULift.{r, w} (G.obj Z)) :=
      L.mapIso (eqToIso (congrArg (fun H : C ⥤ CommRingCat.{w} => H.obj Z) h))
    liftHom (F.map f) ≫ (e Y).hom = (e X).hom ≫ liftHom (G.map f) := by
  intro liftHom L e
  cases h
  rfl

end HodgeAtoms.Stack
