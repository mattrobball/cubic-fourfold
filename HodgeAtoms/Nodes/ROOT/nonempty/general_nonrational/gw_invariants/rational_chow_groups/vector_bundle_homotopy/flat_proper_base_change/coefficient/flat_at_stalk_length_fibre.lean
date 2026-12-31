module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Stalkwise form of `flatSchemeStalkLengthFibre`: if the stalk map at a point
over `a` is flat, the local length factors into base and fibre lengths. -/
@[blueprint "flat_at_scheme_stalk_length_fibre"]
theorem flatAtSchemeStalkLengthFibre {C A : Scheme.{u}} (f : C ⟶ A)
    (a : A) (x : f.fiber a) (hflat : (f.stalkMap (f.fiberι a x)).hom.Flat) :
    Module.length (C.presheaf.stalk (f.fiberι a x)) (C.presheaf.stalk (f.fiberι a x)) =
      Module.length (A.presheaf.stalk a) (A.presheaf.stalk a) *
        Module.length ((f.fiber a).presheaf.stalk x) ((f.fiber a).presheaf.stalk x) := by
  have ha : f (f.fiberι a x) = a := (f.fiberHomeo a x).2
  generalize hc : f.fiberι a x = c at ha hflat ⊢
  subst a
  have hx : f.asFiber c = x := (f.fiberι (f c)).isEmbedding.injective (by
    rw [f.fiberι_asFiber, hc])
  rw [← hx]
  let R := A.presheaf.stalk (f c)
  let S := C.presheaf.stalk c
  let D := (f.fiber (f c)).presheaf.stalk (f.asFiber c)
  let : Algebra R S := (f.stalkMap c).hom.toAlgebra
  let : IsLocalHom (algebraMap R S) := by
    change IsLocalHom (f.stalkMap c).hom
    infer_instance
  let : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hflat
  let J := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  obtain ⟨_, e, _⟩ := HodgeAtoms.fiber_stalk_quotient f c
  have hBaseChange := IsLocalRing.length_baseChange R S R
  have hUnit : TensorProduct R S R ≃ₗ[S] S :=
    (Algebra.TensorProduct.rid R S S).toLinearEquiv
  rw [hUnit.length_eq] at hBaseChange
  have hQuotient : Module.length S (S ⧸ J) = Module.length (S ⧸ J) (S ⧸ J) :=
    Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := J))
  have hFibre : Module.length (S ⧸ J) (S ⧸ J) = Module.length D D := by
    let e' : S ⧸ J ≃+* D := e
    let := RingHomInvPair.of_ringEquiv e'
    let := RingHomInvPair.symm (↑e' : S ⧸ J →+* D) (e'.symm : D →+* S ⧸ J)
    rw [Module.length, Module.length, WithBot.unbot_inj,
      Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComap e'.toSemilinearEquiv)]
  change Module.length S S = Module.length R R * Module.length D D
  exact hBaseChange.trans (congrArg (Module.length R R * ·) (hQuotient.trans hFibre))

end HodgeAtoms.Stack
