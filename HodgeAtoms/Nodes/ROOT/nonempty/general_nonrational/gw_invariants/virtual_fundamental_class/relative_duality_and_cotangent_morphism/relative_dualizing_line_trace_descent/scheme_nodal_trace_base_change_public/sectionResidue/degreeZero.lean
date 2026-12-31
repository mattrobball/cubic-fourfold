module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- The shift by one of a map from the direct image of a module in degree `a` to a module in degree
`d`: a map from the direct image of the module in degree `a - 1` to the module in degree `d - 1`. -/
noncomputable def shiftedPushforwardMap {C P : Scheme.{u}} (i : C ⟶ P) {L : C.Modules}
    {T : P.Modules} {a a' d d' : ℤ} (ha : 1 + a' = a) (hd : 1 + d' = d)
    (ρ : R[i].obj ((D[C, a]).obj L) ⟶ (D[P, d]).obj T) :
    R[i].obj ((D[C, a']).obj L) ⟶ (D[P, d']).obj T :=
  R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 a' a ha).inv.app L) ≫
    (R[i].commShiftIso (1 : ℤ)).hom.app _ ≫ (shiftFunctor _ (1 : ℤ)).map ρ ≫
      ((DerivedCategory.singleFunctors P.Modules).shiftIso 1 d' d hd).hom.app T

/-- The normalized Koszul condition of `IsSchemeAffineKoszulTrace` for a map whose source is placed
in degree `0` and whose target is placed in degree `-c`. -/
def IsKoszulTraceDegreeZero {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {d : ℤ} (hd : 1 + (-1 - (c : ℤ)) = d) (ρ : R[i].obj ((D[C, 0]).obj L) ⟶ (D[P, d]).obj T)
    {A : Type u} [CommRing A] (r : Fin c → A) (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) : Prop :=
  IsSchemeAffineKoszulTrace i L T (shiftedPushforwardMap i (show 1 + (-1) = (0 : ℤ) by omega) hd ρ) r a k sq ℓ t

/-- The defining formula of the shift by one of a map out of a direct image. -/
theorem shiftedPushforwardMap_eq {C P : Scheme.{u}} (i : C ⟶ P) {L : C.Modules}
    {T : P.Modules} {a a' d d' : ℤ} (ha : 1 + a' = a) (hd : 1 + d' = d)
    (ρ : R[i].obj ((D[C, a]).obj L) ⟶ (D[P, d]).obj T) :
    shiftedPushforwardMap i ha hd ρ =
      R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 a' a ha).inv.app L) ≫
        (R[i].commShiftIso (1 : ℤ)).hom.app _ ≫ (shiftFunctor _ (1 : ℤ)).map ρ ≫
          ((DerivedCategory.singleFunctors P.Modules).shiftIso 1 d' d hd).hom.app T :=
  (rfl)

/-- The defining property of the Koszul condition in degree `0`. -/
theorem isKoszulTraceDegreeZero_iff {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules)
    {c : ℕ} {d : ℤ} (hd : 1 + (-1 - (c : ℤ)) = d)
    (ρ : R[i].obj ((D[C, 0]).obj L) ⟶ (D[P, d]).obj T)
    {A : Type u} [CommRing A] (r : Fin c → A) (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) :
    IsKoszulTraceDegreeZero i L T hd ρ r a k sq ℓ t ↔
      IsSchemeAffineKoszulTrace i L T (shiftedPushforwardMap i (show 1 + (-1) = (0 : ℤ) by omega) hd ρ) r a k sq ℓ t :=
  (Iff.rfl)

end HodgeAtoms
