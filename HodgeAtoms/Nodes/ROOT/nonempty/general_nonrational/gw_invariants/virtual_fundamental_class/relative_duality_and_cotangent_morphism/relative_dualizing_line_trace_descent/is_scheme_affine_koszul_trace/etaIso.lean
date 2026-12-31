module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.k_injective.api
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedPullback09US
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ConstructedDerivedAdjunction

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

/-- For a closed immersion the derived direct image of a complex is its direct image. -/
theorem isIso_rightDerivedPushforwardUnit_app_of_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (K : CochainComplex X.Modules ℤ) :
    IsIso (β[f].app K) := by
  have hc := Stacks.AlgebraicGeometry.preservesFiniteColimits_pushforward_of_isClosedImmersion f
  have hl : Limits.PreservesFiniteLimits (pushforward f) := by
    have : Limits.PreservesLimitsOfSize.{0, 0} (pushforward f) :=
      (Scheme.Modules.pullbackPushforwardAdjunction f).rightAdjoint_preservesLimits
    exact Limits.PreservesLimitsOfSize0.preservesFiniteLimits _
  obtain ⟨I, q, hI, hq⟩ : ∃ (I : CochainComplex X.Modules ℤ) (q : K ⟶ I), I.IsKInjective ∧
      QuasiIso q := Stacks.AlgebraicGeometry.exists_isKInjective_quasiIso X K
  have h1 : IsIso (β[f].app I) :=
    Scheme.Modules.isIso_rightDerivedPushforwardUnit_app_of_isKInjective f I
  have h2 : IsIso ((DerivedCategory.Q (C := X.Modules)).map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).mpr hq
  have h3 : IsIso ((DerivedCategory.Q (C := Y.Modules)).map
      (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).map q)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  have hn := β[f].naturality q
  have h4 : IsIso (β[f].app K ≫ R[f].map ((DerivedCategory.Q (C := X.Modules)).map q)) := by
    rw [show β[f].app K ≫ R[f].map ((DerivedCategory.Q (C := X.Modules)).map q) = _ from hn.symm]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ 
    (@Functor.map_isIso _ _ _ _ _ _ R[f] _ h2) h4

/-- The structure-sheaf comparison of the affine Koszul trace condition is an isomorphism. -/
theorem isSchemeAffineKoszulEta_isIso {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    IsIso (isSchemeAffineKoszulEta r) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have h := isIso_rightDerivedPushforwardUnit_app_of_isClosedImmersion
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    ((K[Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), -1]).obj
      (tilde (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))))
  rw [isSchemeAffineKoszulEta_eq]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.isIso_hom _))
    (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h)

end HodgeAtoms
