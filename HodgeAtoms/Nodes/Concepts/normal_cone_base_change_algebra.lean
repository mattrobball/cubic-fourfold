module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

universe u v

/-- The map of coordinate rings for the normal cone of a base-changed immersion. -/
@[blueprint "normal_cone_base_change_algebra"]
def normalConeBaseChangeAlgebra {R : Type u} [CommRing R] (A : Type v) [CommRing A]
    [Algebra R A] (I : Ideal R) :
    A ⊗[R] I.AssociatedGraded →ₐ[A] (I.map (algebraMap R A)).AssociatedGraded := by
  let J := I.map (algebraMap R A)
  letI : Algebra R J.AssociatedGraded := Algebra.compHom J.AssociatedGraded (algebraMap R A)
  letI := IsScalarTower.of_algebraMap_eq' (R := R) (S := A) (A := J.AssociatedGraded) rfl
  let map : I.AssociatedGraded →ₐ[R] J.AssociatedGraded :=
    { Ideal.AssociatedGraded.map (algebraMap R A) Ideal.le_comap_map with
      commutes' := Ideal.AssociatedGraded.map_algebraMap (algebraMap R A) Ideal.le_comap_map }
  exact AlgHom.liftEquiv R A I.AssociatedGraded J.AssociatedGraded map

end HodgeAtoms
