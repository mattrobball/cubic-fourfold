module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api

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

/-- For a flat morphism the derived pullback of a complex is its pullback. -/
theorem isIso_totalLeftDerivedCounit_of_flat {X Y : Scheme.{u}} (q : X ⟶ Y) [Flat q] :
    IsIso α[q] := by
  let _ := (Scheme.Modules.hasAbsoluteLeftDerivedPullback q).choose
  refine Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    (W := HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) L[q] α[q] ?_
  intro K K' f hf
  have : QuasiIso f := hf
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance

/-- Along a flat morphism the pullback of a one-term complex, followed by a frame, is an
isomorphism. -/
theorem isSchemeAffinePullSingle_isIso {V W : Scheme.{u}} (j : V ⟶ W) [Flat j] (n : ℤ)
    {M : W.Modules} {N : V.Modules} (e : (pullback j).obj M ≅ N) :
    IsIso (isSchemeAffinePullSingle j n e) := by
  have h := isIso_totalLeftDerivedCounit_of_flat j
  rw [isSchemeAffinePullSingle_eq]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ h _)
    (@Functor.map_isIso _ _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.isIso_hom e))))

end HodgeAtoms
