module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.extVanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaIso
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

/-- A set of maps of a fixed degree is transported along isomorphisms of source and target. -/
theorem subsingleton_shiftedHom_of_isIso {E : Type*} [Category E] [HasShift E ℤ] {X X' Y Y' : E}
    (p : X' ⟶ X) (q : Y ⟶ Y') (hp : IsIso p) (hq : IsIso q) (n : ℤ)
    (h : Subsingleton (ShiftedHom X' Y' n)) : Subsingleton (ShiftedHom X Y n) := by
  refine ⟨fun x y => ?_⟩
  have h1 : p ≫ x ≫ q⟦n⟧' = p ≫ y ≫ q⟦n⟧' := h.elim _ _
  exact (cancel_mono (q⟦n⟧')).mp ((cancel_epi p).mp h1)

/-- On a chart where the closed subscheme is cut out by a weakly regular sequence of length `c`, there
are no maps of negative degree from the direct image of a line in degree `-1` to a line in degree
`-1 - c`. -/
theorem subsingleton_shiftedHom_of_chart
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) [Flat k]
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r)) (n : ℤ) (hn : n < 0) :
    Subsingleton (ShiftedHom (L[a].obj (R[i].obj ((D[C, -1]).obj L)))
      (L[a].obj ((D[P, -1 - c]).obj T)) n) := by
  have hm := isSchemeAffineBaseChangeMap_isIso i L r a k sq ℓ
  have hE := isSchemeAffineKoszulEta_isIso r
  exact subsingleton_shiftedHom_of_isIso
    (isSchemeAffineKoszulEta r ≫ inv (isSchemeAffineBaseChangeMap i L r a k sq ℓ))
    (isSchemeAffinePullSingle a (-1 - c) t) inferInstance (isSchemeAffinePullSingle_isIso a (-1 - c) t) n
    (subsingleton_shiftedHom_tilde_of_isWeaklyRegular r hreg n hn)

end HodgeAtoms
