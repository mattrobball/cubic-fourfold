module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.openImmersionBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleIso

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

/-- The base-change map along an open immersion followed by an isomorphism is an isomorphism. -/
theorem isIso_derivedPushforwardBaseChange_comp {C P Y X : Scheme.{u}} (i : C ⟶ P)
    (i' : Y ⟶ X) (a : X ⟶ P) (k : Y ⟶ C) [IsOpenImmersion a] (sq : IsPullback k i' i a)
    (K : DerivedCategory C.Modules) {Z : DerivedCategory X.Modules}
    (g : R[i'].obj (L[k].obj K) ⟶ Z) (hg : IsIso g) :
    IsIso ((derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app K ≫ g) := by
  have h1 := isIso_derivedPushforwardBaseChange_of_isOpenImmersion i i' a k sq K
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 hg

/-- A map equal to an isomorphism is an isomorphism. -/
theorem isIso_of_eq_isIso {E : Type*} [Category E] {X Y : E} {f g : X ⟶ Y} (h : IsIso g) (e : f = g) :
    IsIso f := e ▸ h

/-- The derived direct image of an isomorphism is an isomorphism. -/
theorem isIso_derivedPushforward_map {Y X : Scheme.{u}} (i' : Y ⟶ X) {K K' : DerivedCategory Y.Modules}
    (g : K ⟶ K') (hg : IsIso g) : IsIso (R[i'].map g) := Functor.map_isIso _ _

/-- The base-change map of the affine Koszul trace condition is an isomorphism on every flat chart. -/
theorem isSchemeAffineBaseChangeMap_isIso
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) [Flat k]
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) :
    IsIso (isSchemeAffineBaseChangeMap i L r a k sq ℓ) := by
  have h2 := isIso_derivedPushforward_map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) (isSchemeAffinePullSingle k (-1) ℓ)
    (isSchemeAffinePullSingle_isIso k (-1) ℓ)
  refine isIso_of_eq_isIso (isIso_derivedPushforwardBaseChange_comp i _ a k sq _ _ h2) ?_
  refine (isSchemeAffineBaseChangeMap_eq i L r a k sq ℓ).trans ?_
  exact eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)

end HodgeAtoms
