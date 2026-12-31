module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- A morphism over `ℂ` into the affine line is determined by the pullback of the coordinate. -/
theorem affineLine_hom_ext {T : Over 𝐒} (a b : T ⟶ 𝐀)
    (h : a.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X) =
      b.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X)) :
    a = b := by
  apply Over.OverMorphism.ext
  change (a.left : T.left ⟶ Spec (CommRingCat.of (Polynomial ℂ))) = b.left
  have hw : (a.left : T.left ⟶ Spec (CommRingCat.of (Polynomial ℂ))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) =
      (b.left : T.left ⟶ Spec (CommRingCat.of (Polynomial ℂ))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) :=
    (Over.w a).trans (Over.w b).symm
  have : IsAffine (Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (Polynomial ℂ))))
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv).mp
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    have hC : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv (Polynomial.C c) =
        (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) :=
      congrArg (fun g => g c) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))
    have h1 := congrArg (fun g => g.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) hw
    change a.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv (Polynomial.C c)) =
      b.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv (Polynomial.C c))
    rw [hC]
    exact h1
  · exact h

end HodgeAtoms
