module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The locus where the parameter does not vanish is schematically dense

In the affine line over an affine scheme the complement of the zero section is schematically
dense, and so is its preimage in every scheme that is flat over the affine line.
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The coordinates of the affine space over an affine scheme are not zero divisors. -/
private theorem eq_zero_of_coord_mul_eq_zero {n : Type u} {B : Scheme.{u}} [IsAffine B] (i : n) (x : Γ(𝔸(n; B), ⊤)) (h : AffineSpace.coord B i * x = 0) : x = 0 := by
  let φ : Γ(𝔸(n; B), ⊤) ≅ CommRingCat.of (MvPolynomial n Γ(B, ⊤)) :=
    Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine n B).symm.op ≪≫
      Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(B, ⊤)))
  have hφ : Function.Injective φ.hom.hom := (ConcreteCategory.bijective_of_isIso φ.hom).1
  have hX : φ.hom.hom (AffineSpace.coord B i) = MvPolynomial.X i := by
    change (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(B, ⊤)))).hom
      ((AffineSpace.isoOfIsAffine n B).inv.appTop (AffineSpace.coord B i)) = _
    rw [AffineSpace.isoOfIsAffine_inv_appTop_coord]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(B, ⊤)))).inv_hom_id (MvPolynomial.X i)
  apply hφ
  rw [map_zero]
  refine MvPolynomial.X_mul_cancel_left_iff (i := i).mp ?_
  rw [mul_zero, ← hX, ← map_mul, h, map_zero]

/-- In the affine line over an affine scheme, the open subscheme where the coordinate is invertible
is schematically dense. -/
theorem isSchemeTheoreticallyDominant_basicOpen_coord (B : Scheme.{u}) [IsAffine B] :
    IsSchemeTheoreticallyDominant ((𝔸(PUnit.{u + 1}; B)).basicOpen
      (AffineSpace.coord B PUnit.unit)).ι := by
  rw [isSchemeTheoreticallyDominant_iff_appTop_injective, injective_iff_map_eq_zero]
  intro x hx
  let c := AffineSpace.coord B PUnit.unit
  let U := (𝔸(PUnit.{u + 1}; B)).basicOpen c
  have hmap : U.ι.appTop ≫ U.topIso.hom = (𝔸(PUnit.{u + 1}; B)).presheaf.map (homOfLE le_top).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    exact ((𝔸(PUnit.{u + 1}; B)).presheaf.map_comp _ _).symm.trans
      (congrArg _ (Subsingleton.elim _ _))
  have hres : x |_ U = 0 := by
    refine (ConcreteCategory.congr_hom hmap x).symm.trans ?_
    change U.topIso.hom (U.ι.appTop x) = 0
    rw [show U.ι.appTop x = 0 from hx, map_zero]
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact _
    isCompact_univ x c hres
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    refine ih (eq_zero_of_coord_mul_eq_zero PUnit.unit _ ?_)
    rw [← mul_assoc, ← pow_succ']
    exact hn

/-- In a scheme that is flat over the affine line over an affine scheme, the preimage of the open
subscheme where the coordinate is invertible is schematically dense. -/
theorem isSchemeTheoreticallyDominant_preimage_basicOpen_coord {B : Scheme.{u}} [IsAffine B]
    {X : Scheme.{u}} (t : X ⟶ 𝔸(PUnit.{u + 1}; B)) [Flat t] :
    IsSchemeTheoreticallyDominant (t ⁻¹ᵁ ((𝔸(PUnit.{u + 1}; B)).basicOpen
      (AffineSpace.coord B PUnit.unit))).ι := by
  have := isSchemeTheoreticallyDominant_basicOpen_coord B
  exact IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict t _)

end HodgeAtoms.Stack
