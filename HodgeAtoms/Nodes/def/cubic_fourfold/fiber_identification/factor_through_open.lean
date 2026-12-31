module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `K` be a field, `Y` a scheme, `V` an open subscheme of `Y`, and `b : Spec K ⟶ Y` a
morphism. Then `b` factors through the inclusion of `V` if and only if the image under `b` of the
unique point of `Spec K` lies in `V`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.factor_through_open"]
theorem exists_comp_opens_ι_iff {K : Type u} [Field K] {Y : Scheme.{u}} (V : Y.Opens)
    (b : Spec (CommRingCat.of K) ⟶ Y) :
    (∃ bB : Spec (CommRingCat.of K) ⟶ V.toScheme, bB ≫ V.ι = b) ↔
      b (IsLocalRing.closedPoint K) ∈ V := by
  constructor
  · rintro ⟨bB, rfl⟩
    exact (bB (IsLocalRing.closedPoint K)).2
  · intro h
    refine ⟨IsOpenImmersion.lift V.ι b ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst hx
    exact h

end HodgeAtoms
