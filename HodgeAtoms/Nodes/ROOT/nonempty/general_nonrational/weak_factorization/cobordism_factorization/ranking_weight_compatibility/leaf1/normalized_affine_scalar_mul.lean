module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

/-- A character monomial pulled back along the product of two points of a
diagonalizable group scheme is the product of its two pullbacks, restricted
to any open of the test scheme. -/
@[blueprint "normalized_affine_scalar_mul"]
theorem normalizedAffineScalarMul {R : Type} [CommRing R]
    (𝒢 : TauCeti.FGCommGrpCat)
    {T : Over (Spec (CommRingCat.of R))}
    (a b : T ⟶ (TauCeti.DiagonalizableGroup.groupScheme R 𝒢).X)
    (χ : 𝒢) {W : T.left.Opens} :
    T.left.presheaf.map W.leTop.op
        ((a * b).left.appTop
          ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
            (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv
              (MonoidAlgebra.single χ 1))) =
      T.left.presheaf.map W.leTop.op
          (a.left.appTop
            ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv
                (MonoidAlgebra.single χ 1))) *
        T.left.presheaf.map W.leTop.op
          (b.left.appTop
            ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv
                (MonoidAlgebra.single χ 1))) := by
  have heqTopGen : ∀ {A B : Scheme} (h : A = B) (x : Γ(B, ⊤)),
      (eqToHom h).appTop x = h.symm ▸ x := by
    intro A B h x
    cases h
    simp
  have htop : ∀ (p : T ⟶ (TauCeti.DiagonalizableGroup.groupScheme R 𝒢).X)
      (z : MonoidAlgebra R 𝒢),
      p.left.appTop
          ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
            (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv z) =
        (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p).ofConv z := by
    intro p z
    set f := (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p) with hf
    set q := (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv (MonoidAlgebra R 𝒢) T).symm f with hqdef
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
  have hchar :
      (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T (a * b)).ofConv
          (MonoidAlgebra.single χ 1) =
        (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T a).ofConv
            (MonoidAlgebra.single χ 1) *
          (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T b).ofConv
            (MonoidAlgebra.single χ 1) := by
    have hmul := congrArg (fun u : 𝒢 →* Γ(T.left, ⊤)ˣ => (u χ : Γ(T.left, ⊤)))
      (map_mul (TauCeti.DiagonalizableGroup.schemePointsAlgΓMulEquiv 𝒢 T) a b)
    simp only [TauCeti.DiagonalizableGroup.schemePointsAlgΓMulEquiv_apply_coe,
      MonoidHom.mul_apply, Units.val_mul] at hmul
    exact hmul
  rw [htop (a * b) (MonoidAlgebra.single χ 1), htop a (MonoidAlgebra.single χ 1),
    htop b (MonoidAlgebra.single χ 1), hchar]
  exact map_mul _ _ _


end HodgeAtoms
