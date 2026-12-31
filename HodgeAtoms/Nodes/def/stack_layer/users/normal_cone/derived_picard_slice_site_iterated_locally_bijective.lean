module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over

@[expose] public section

universe w v u

open CategoryTheory

namespace HodgeAtoms.Stack

@[blueprint "derived_picard_slice_site_iterated_locally_bijective"]
theorem derivedPicard_sliceSite_iteratedLocallyBijective {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    ∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w) := by
  intro U V
  have hEss : (V.iteratedSliceEquiv.inverse.sheafPushforwardContinuous (Type w)
      (J.over V.left) ((J.over U).over V)).EssSurj := by
    have hEq : V.iteratedSliceEquiv.inverse.sheafPushforwardContinuous (Type w)
        (J.over V.left) ((J.over U).over V) =
        (V.iteratedSliceEquiv.sheafCongr ((J.over U).over V) (J.over V.left) (Type w)).functor :=
      rfl
    rw [hEq]
    infer_instance
  exact haveI := hEss
    GrothendieckTopology.WEqualsLocallyBijective.transport ((J.over U).over V)
      (J.over V.left) V.iteratedSliceEquiv.inverse
      (Functor.IsDenseSubsite.coverPreserving (J.over V.left) ((J.over U).over V)
        V.iteratedSliceEquiv.inverse)

end HodgeAtoms.Stack
