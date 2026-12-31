module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.CartierAffineLocal.Basic
public import StacksFrontier.AlgebraicGeometry.Reduction.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Boundedness of points of locally finite type schemes over a fixed scheme `b`: the
index type is the small type of triples (affine open of `b`, number of variables, ideal
in a polynomial ring over its sections), each scheme being a spectrum of a quotient. -/
@[blueprint "locally_finite_type_boundedness"]
theorem locallyFiniteType_boundedness (b : Scheme.{u}) :
    ∃ (I : Type u) (A : I → Scheme.{u}),
      ∀ {V : Scheme.{u}} (q : V ⟶ b) [LocallyOfFiniteType q] (v : V),
        ∃ (i : I) (p : A i ⟶ V), IsOpenImmersion p ∧ ∃ x : A i, p x = v := by
  refine ⟨Σ (U : {U : b.Opens // IsAffineOpen U}), Σ (n : ℕ),
      Ideal (MvPolynomial (ULift.{u} (Fin n)) Γ(b, U.1)),
    fun ⟨U, n, J⟩ => Spec (CommRingCat.of
      (MvPolynomial (ULift.{u} (Fin n)) Γ(b, U.1) ⧸ J)), ?_⟩
  intro V q _ v
  -- An affine open `U` of `b` containing the image of `v`.
  obtain ⟨Uaff, hqmem, -⟩ :=
    Stacks.CartierAffineLocal.exists_affineOpens_le (⊤ : b.Opens) (by simp)
  let U : b.Opens := Uaff.1
  have hU : IsAffineOpen U := Uaff.2
  -- An affine open `W` of `V` containing `v` and mapping into `U`.
  have hvpre : v ∈ q ⁻¹ᵁ U := hqmem
  obtain ⟨Waff, hvW, hWle⟩ :=
    Stacks.CartierAffineLocal.exists_affineOpens_le (q ⁻¹ᵁ U) hvpre
  let W : V.Opens := Waff.1
  have hW : IsAffineOpen W := Waff.2
  -- The map on sections is of finite type, hence a polynomial quotient (Tag 05JX).
  have hfin : (q.appLE U W hWle).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE q hU hW hWle
  obtain ⟨n, π, hπsurj, -⟩ :=
    Stacks.AlgebraicGeometry.Tag05JXReduction.exists_surjective_mvPolynomial_of_finiteType
      (q.appLE U W hWle).hom hfin
  -- The quotient by the kernel is the ring of sections over `W`.
  let e : (MvPolynomial (ULift.{u} (Fin n)) Γ(b, U) ⧸ RingHom.ker π) ≃+* Γ(V, W) :=
    π.quotientKerEquivOfSurjective hπsurj
  let ecat : CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) Γ(b, U) ⧸ RingHom.ker π) ≅
      V.presheaf.obj (op W) :=
    e.toCommRingCatIso
  let eSpec : Spec (CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin n)) Γ(b, U) ⧸ RingHom.ker π)) ≅ Spec Γ(V, W) :=
    (Functor.mapIso AlgebraicGeometry.Scheme.Spec ecat.op).symm
  -- The index from `U`, `n` and the kernel ideal, and the resulting open immersion.
  refine ⟨⟨⟨U, hU⟩, n, RingHom.ker π⟩, eSpec.hom ≫ hW.fromSpec, ?_, ?_⟩
  · haveI := hW.isOpenImmersion_fromSpec
    infer_instance
  · refine ⟨eSpec.inv (hW.isoSpec.hom ⟨v, hvW⟩), ?_⟩
    have key : hW.fromSpec (hW.isoSpec.hom ⟨v, hvW⟩) = v :=
      calc hW.fromSpec (hW.isoSpec.hom ⟨v, hvW⟩)
          = (hW.isoSpec.hom ≫ hW.fromSpec) ⟨v, hvW⟩ := rfl
        _ = W.ι ⟨v, hvW⟩ := by rw [hW.isoSpec_hom_fromSpec]
        _ = v := W.ι_apply _
    have cancel : (eSpec.hom ≫ hW.fromSpec) (eSpec.inv (hW.isoSpec.hom ⟨v, hvW⟩))
        = hW.fromSpec (hW.isoSpec.hom ⟨v, hvW⟩) := by simp
    rw [cancel]; exact key

end HodgeAtoms.Stack
