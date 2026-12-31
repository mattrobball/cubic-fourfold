module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n

/-- The affine Koszul trace condition for a map that is given only on the affine chart `a`, between the
derived pullbacks of the direct image of `L` in degree `-1` and of `T` in degree `-1 - c`. -/
def IsSchemeAffineKoszulMap
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (τ : L[a].obj (R[i].obj ((D[C, -1]).obj L)) ⟶ L[a].obj ((D[P, -1 - c]).obj T)) : Prop :=
  ∃ (_ : IsIso (isSchemeAffineBaseChangeMap i L r a k sq ℓ))
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A)),
    IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ ∧
    isSchemeAffineKoszulEta r ≫ inv (isSchemeAffineBaseChangeMap i L r a k sq ℓ) ≫
      τ ≫ isSchemeAffinePullSingle a (-1 - c) t = isSchemeAffineKoszulModelMap A r σ

end HodgeAtoms
