module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import Mathlib.Algebra.MonoidAlgebra.Defs

public section

open AlgebraicGeometry CategoryTheory
open Opposite
open scoped MonObj

namespace HodgeAtoms

/-- Pullback of a group-algebra element along a scheme-valued point of `D(G)`
equals the convolution AlgHom attached to that point. -/
@[blueprint "normalized_affine_point_appTop_ofConv"]
theorem normalizedAffinePointAppTopOfConv {R : Type} [CommRing R]
    (𝒢 : TauCeti.FGCommGrpCat)
    {T : Over (Spec (CommRingCat.of R))}
    (p : T ⟶ (TauCeti.DiagonalizableGroup.groupScheme R 𝒢).X)
    (z : MonoidAlgebra R 𝒢) :
    p.left.appTop
        ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
          (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv z) =
      (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p).ofConv z := by
  have heqTopGen : ∀ {A B : Scheme} (h : A = B) (x : Γ(B, ⊤)),
      (eqToHom h).appTop x = h.symm ▸ x := by
    intro A B h x
    cases h
    simp
  set f := (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p) with hf
  set q := (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv (MonoidAlgebra R 𝒢) T).symm f
    with hqdef
  have hp := TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv_apply_left_comp 𝒢 p
  rw [← hf] at hp
  have hleft : q.left =
      p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢) := hp.symm
  have hfapply : f =
      TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv (MonoidAlgebra R 𝒢) T q := by
    rw [hqdef]
    exact (MulEquiv.apply_symm_apply _ _).symm
  have hcoun : (((algΓAlgSpecAdjunction (CommRingCat.of R)).counit.app
        (Opposite.op (CommAlgCat.of R (MonoidAlgebra R 𝒢)))).unop.hom) z =
      ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv.hom z) :=
    ConcreteCategory.congr_arg
      (((algΓAlgSpecAdjunction (CommRingCat.of R)).counit.app
        (Opposite.op (CommAlgCat.of R (MonoidAlgebra R 𝒢)))).unop) rfl
  have hmap : ∀ w : Γ(Spec (CommRingCat.of (MonoidAlgebra R 𝒢)), ⊤),
      (((algΓ (CommRingCat.of R)).map q).unop.hom w) = q.left.appTop w :=
    fun w => ConcreteCategory.congr_arg ((algΓ (CommRingCat.of R)).map q).unop rfl
  have hrz : f.ofConv z =
      q.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv z) := by
    rw [hfapply, TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv_apply]
    show ((algΓ (CommRingCat.of R)).map q).unop.hom
        ((((algΓAlgSpecAdjunction (CommRingCat.of R)).counit.app
          (Opposite.op (CommAlgCat.of R (MonoidAlgebra R 𝒢)))).unop.hom) z) = _
    rw [hcoun, hmap]
  rw [hrz, hleft]
  have key : (p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv z) =
      p.left.appTop
        ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv z)) := by
    rw [Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply, heqTopGen]
  exact key.symm

end HodgeAtoms
