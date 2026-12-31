module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Let `A` be an `R`-algebra and let `x_i` (`i ∈ ι`) be elements of `A` generating the unit
ideal. This is the `A`-point `[x_i]` of projective space over `Spec R`: its map to `Spec R` is
the structure map of `A`, and its map to `Proj ℤ[v_i]` sends the coordinate `v_i` to `x_i`. -/
@[blueprint "projective_coordinate_point"]
noncomputable def projectiveCoordinatePoint
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (x : ι → A) (hx : Ideal.span (Set.range x) = ⊤) :
    Spec (CommRingCat.of A) ⟶ ProjectiveSpace.{u, 0} ι (Spec (CommRingCat.of R)) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (Proj.fromOfGlobalSections (homogeneousSubmodule ι (ULift.{u} ℤ))
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp
        (eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x))
      (by
        rw [eq_top_iff, ← Ideal.map_top (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom, ← hx,
          Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        have hX := Ideal.mem_map_of_mem
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp
            (eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x))
          (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ι (ULift.{u} ℤ))
            Nat.zero_lt_one (isHomogeneous_X (ULift.{u} ℤ) i))
        simpa using hX))
    (terminal.hom_ext _ _)

end HodgeAtoms
