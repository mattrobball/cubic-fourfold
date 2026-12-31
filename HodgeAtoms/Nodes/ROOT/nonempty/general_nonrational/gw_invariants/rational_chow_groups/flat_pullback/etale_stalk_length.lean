module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.LocalRing.Length

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The stalk length at a point is preserved by an étale map of schemes: the stalk map is a
flat local homomorphism with closed fibre, so a flat local length computation gives equality. -/
@[blueprint "dm_stack_etale_stalk_length"]
theorem etaleStalkLengthInvariant {C A : Scheme.{u}} (u : C ⟶ A) (hu : AlgebraicGeometry.Etale u)
    (c : C) (a : A) (hca : u c = a) :
    Module.length (C.presheaf.stalk c) (C.presheaf.stalk c) =
      Module.length (A.presheaf.stalk a) (A.presheaf.stalk a) := by
  haveI : AlgebraicGeometry.Etale u := hu
  subst hca
  letI : Algebra (A.presheaf.stalk (u c)) (C.presheaf.stalk c) := (u.stalkMap c).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (A.presheaf.stalk (u c)) (C.presheaf.stalk c)) := by
    have h : IsLocalHom (u.stalkMap c).hom := inferInstance
    exact h
  have hFlat : (algebraMap (A.presheaf.stalk (u c)) (C.presheaf.stalk c)).Flat :=
    AlgebraicGeometry.Flat.stalkMap u c
  haveI h_flat : Module.Flat (A.presheaf.stalk (u c)) (C.presheaf.stalk c) :=
    RingHom.flat_algebraMap_iff.mp hFlat
  have h_unram : Algebra.FormallyUnramified (A.presheaf.stalk (u c)) (C.presheaf.stalk c) := by
    have h : (algebraMap (A.presheaf.stalk (u c)) (C.presheaf.stalk c)).FormallyUnramified :=
      AlgebraicGeometry.FormallyUnramified.stalkMap u c
    exact RingHom.formallyUnramified_algebraMap.mp h
  have h_ess : Algebra.EssFiniteType (A.presheaf.stalk (u c)) (C.presheaf.stalk c) := by
    have h : (algebraMap (A.presheaf.stalk (u c)) (C.presheaf.stalk c)).EssFiniteType :=
      AlgebraicGeometry.LocallyOfFiniteType.stalkMap u c
    exact RingHom.essFiniteType_algebraMap.mp h
  haveI := h_unram
  haveI := h_ess
  have h_max : (IsLocalRing.maximalIdeal (A.presheaf.stalk (u c))).map (algebraMap _ _) =
      IsLocalRing.maximalIdeal (C.presheaf.stalk c) :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have h_bc := IsLocalRing.length_baseChange (A.presheaf.stalk (u c)) (C.presheaf.stalk c) (A.presheaf.stalk (u c))
  have h_closed : Module.length (C.presheaf.stalk c) ((C.presheaf.stalk c) ⧸ IsLocalRing.maximalIdeal (C.presheaf.stalk c)) = 1 := by
    rw [Module.length_eq_one_iff]
    exact isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal _, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  rw [h_max, h_closed, mul_one] at h_bc
  have h_rid : Module.length (C.presheaf.stalk c)
      (TensorProduct (A.presheaf.stalk (u c)) (C.presheaf.stalk c) (A.presheaf.stalk (u c))) =
    Module.length (C.presheaf.stalk c) (C.presheaf.stalk c) := by
    have e : TensorProduct (A.presheaf.stalk (u c)) (C.presheaf.stalk c) (A.presheaf.stalk (u c)) ≃ₗ[C.presheaf.stalk c] (C.presheaf.stalk c) :=
      (Algebra.TensorProduct.rid _ _ _).toLinearEquiv
    exact e.length_eq
  rw [h_rid] at h_bc
  exact h_bc

end HodgeAtoms.Stack
