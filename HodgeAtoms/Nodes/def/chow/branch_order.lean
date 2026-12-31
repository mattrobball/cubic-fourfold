module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

open Classical in
/-- The order of a fraction in a local ring, evaluated on the whole normalization
fibre when the normalization is finite. -/
@[blueprint "chow_branch_order"]
noncomputable def branchOrder (A : Type*) [CommRing A] [IsLocalRing A]
    (a b : nonZeroDivisors A) : ℤ :=
  let B := integralClosure A (Localization (nonZeroDivisors A))
  if Module.Finite A B then
    let ν := Spec.map (CommRingCat.ofHom (algebraMap A B))
    ∑ᶠ y : Spec (CommRingCat.of B),
      if ν y = IsLocalRing.closedPoint A then
        let germ := ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial)).hom
        let ι := germ.comp ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp (algebraMap A B))
        (ν.residueDegree y : ℤ) *
          (((Ring.ord _ (ι a.val)).toNat : ℤ) - ((Ring.ord _ (ι b.val)).toNat : ℤ))
      else 0
  else
    ((Ring.ord A a.val).toNat : ℤ) - ((Ring.ord A b.val).toNat : ℤ)

end HodgeAtoms.Stack
