module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange

public section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms

universe u

/-- The map of quotient rings on an element. -/
theorem quotientSpanRestrictLinear_apply {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) (x : ULift.{u} (A ⧸ I)) :
    (quotientSpanRestrictLinear φ I I' hI).hom x = ULift.up (Ideal.quotientMap I' φ hI x.down) := by
  rfl

/-- The comparison `quotientSpanBaseChange` sends `s ⊗ x` to `s` times the image of `x`. -/
theorem quotientSpanBaseChange_tmul {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) (s : A') (m : ULift.{u} (A ⧸ I)) :
    (quotientSpanBaseChange φ I I' hI).hom (s ⊗ₜ[A,φ] m) =
      s • ULift.up (Ideal.quotientMap I' φ hI m.down) := by
  letI : Algebra A A' := φ.toAlgebra
  have h1 : s ⊗ₜ[A,φ] m = s • ((1 : A') ⊗ₜ[A,φ] m) := TensorProduct.tmul_eq_smul_one_tmul s m
  have h3 : (quotientSpanBaseChange φ I I' hI).hom ((1 : A') ⊗ₜ[A,φ] m) =
      ULift.up (Ideal.quotientMap I' φ hI m.down) := by
    have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (f := φ)
      (quotientSpanBaseChange φ I I' hI) m
    refine h.symm.trans ?_
    unfold quotientSpanBaseChange
    rw [Equiv.apply_symm_apply]
    exact quotientSpanRestrictLinear_apply φ I I' hI m
  calc (quotientSpanBaseChange φ I I' hI).hom (s ⊗ₜ[A,φ] m)
      = (quotientSpanBaseChange φ I I' hI).hom (s • ((1 : A') ⊗ₜ[A,φ] m)) := congrArg _ h1
    _ = s • (quotientSpanBaseChange φ I I' hI).hom ((1 : A') ⊗ₜ[A,φ] m) :=
        map_smul _ s _
    _ = s • ULift.up (Ideal.quotientMap I' φ hI m.down) := congrArg (s • ·) h3

end HodgeAtoms
