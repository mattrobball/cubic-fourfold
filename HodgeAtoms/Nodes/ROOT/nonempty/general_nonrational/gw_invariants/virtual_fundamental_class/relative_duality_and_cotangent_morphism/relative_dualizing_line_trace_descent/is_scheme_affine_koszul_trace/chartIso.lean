module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.extVanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.extVanishingChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.modelMapRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import StacksFrontier.AlgebraicGeometry.Flatness.QuotientBaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence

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

/-- On a smaller affine open of a chart where the closed subscheme is cut out by a weakly regular
sequence of length `c`, there are no maps of negative degree from the direct image of a line in degree
`-1` to a line in degree `-1 - c`. -/
theorem subsingleton_shiftedHom_of_smaller_chart
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (r : Fin c → A)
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
    Subsingleton (ShiftedHom (L[Spec.map (CommRingCat.ofHom φ)].obj (L[a].obj (R[i].obj ((D[C, -1]).obj L))))
      (L[Spec.map (CommRingCat.ofHom φ)].obj (L[a].obj ((D[P, -1 - c]).obj T))) n) := by
  have hs : Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))) =
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))).map φ := by
    rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
    simp only [Ideal.map_ofList, List.map_ofFn]
  have hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ := by
    rw [hs]; exact Ideal.le_comap_map
  have hflat : φ.Flat := Flat.SpecMap_iff.mp
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom φ)))
  have hreg' := Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ hflat r hreg
  have hq := quotientSheafBaseChange_isIso φ _ _ hI hs
  let e := @asIso _ _ _ _ _ hq
  have hm := isSchemeAffineBaseChangeMap_isIso i L r a k sq ℓ
  have hE := isSchemeAffineKoszulEta_isIso r
  have h1 : IsIso (isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom φ)) (-1) e) :=
    isSchemeAffinePullSingle_isIso _ _ _
  have h2 := isSchemeAffinePullSingle_isIso a (-1 - c) t
  have h3 : IsIso (isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom φ)) (-1 - c)
    (affineSelfFrame (Spec.map (CommRingCat.ofHom φ)))) := isSchemeAffinePullSingle_isIso _ _ _
  exact subsingleton_shiftedHom_of_isIso
    (inv (isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom φ)) (-1) e) ≫
      L[Spec.map (CommRingCat.ofHom φ)].map
        (isSchemeAffineKoszulEta r ≫ inv (isSchemeAffineBaseChangeMap i L r a k sq ℓ)))
    (L[Spec.map (CommRingCat.ofHom φ)].map (isSchemeAffinePullSingle a (-1 - c) t) ≫
      isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom φ)) (-1 - c)
        (affineSelfFrame (Spec.map (CommRingCat.ofHom φ))))
    inferInstance inferInstance n
    (subsingleton_shiftedHom_tilde_of_isWeaklyRegular (φ ∘ r) hreg' n hn)

end HodgeAtoms
