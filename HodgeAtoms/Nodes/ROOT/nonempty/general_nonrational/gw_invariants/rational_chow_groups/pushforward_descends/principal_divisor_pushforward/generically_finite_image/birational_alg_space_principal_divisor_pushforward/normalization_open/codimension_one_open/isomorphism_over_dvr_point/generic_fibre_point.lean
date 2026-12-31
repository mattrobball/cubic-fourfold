module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- Let `W` and `W'` be integral schemes and `h : W' ⟶ W` a birational morphism: `h` sends the
generic point of `W'` to the generic point of `W` and induces an isomorphism of stalks at the
generic points. Then the generic point of `W'` is the only point of `W'` lying over the
generic point of `W`. -/
@[blueprint "birational_alg_space.codimension_one_open.isomorphism_over_dvr_point.generic_fibre_point"]
theorem birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_generic_fibre_point
    (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W']
    (h : W' ⟶ W)
    (hgen : h.base (genericPoint W') = genericPoint W)
    (hbir : IsIso (h.stalkMap (genericPoint W')))
    (p : W') (hp : h.base p = genericPoint W) :
    p = genericPoint W' := by
  have sp : genericPoint W' ⤳ p := (genericPoint_spec W').specializes trivial
  have hsurjW : ∀ (a b : W) (_ : a = b) (hs : a ⤳ b),
      Function.Surjective (W.presheaf.stalkSpecializes hs) := by
    rintro a _ rfl hs
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact Function.surjective_id
  have hsurj : Function.Surjective (W'.presheaf.stalkSpecializes sp) := by
    intro z
    obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (h.stalkMap (genericPoint W'))).2 z
    obtain ⟨v, rfl⟩ := hsurjW _ _ (hgen.trans hp.symm) (h.base.hom.map_specializes sp) w
    exact ⟨h.stalkMap p v, (h.stalkSpecializes_stalkMap_apply _ _ sp v).symm⟩
  have hinj : Function.Injective (W'.presheaf.stalkSpecializes sp) :=
    IsFractionRing.injective (W'.presheaf.stalk p) W'.functionField
  have hfield : IsField (W'.presheaf.stalk p) :=
    MulEquiv.isField (Field.toIsField W'.functionField)
      (RingEquiv.ofBijective (W'.presheaf.stalkSpecializes sp).hom ⟨hinj, hsurj⟩).toMulEquiv
  let := hfield.toField
  have h1 : genericPoint W' ∈ Set.range (W'.fromSpecStalk p) := by
    rw [Scheme.range_fromSpecStalk]
    exact sp
  obtain ⟨u, hu⟩ := h1
  have : Subsingleton (PrimeSpectrum (W'.presheaf.stalk p)) := inferInstance
  rw [← hu, Subsingleton.elim (α := PrimeSpectrum (W'.presheaf.stalk p)) u
      (IsLocalRing.closedPoint (W'.presheaf.stalk p)),
    Scheme.fromSpecStalk_closedPoint]

end HodgeAtoms.Stack
