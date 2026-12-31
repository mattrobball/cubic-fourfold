module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.singleToPushforwardRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Valuative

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

/-- For the inclusion of a closed affine subscheme, the transpose of the comparison of restriction of
scalars with direct image is an isomorphism. -/
theorem restrictScalarsTranspose_isIso {R T : CommRingCat.{u}} (q : R ⟶ T) [Mono (Spec.map q)]
    (N : ModuleCat.{u} T) :
    IsIso ((pullback (Spec.map q)).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q N).hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).counit.app (tilde N)) := by
  have := Stacks.AlgebraicGeometry.isIso_pullbackPushforwardAdjunction_counit_app_of_mono
    (Spec.map q) (tilde N)
  exact IsIso.comp_isIso

/-- The structure-sheaf comparison of the affine Koszul trace condition is compatible with the
restriction to a smaller affine open. -/
theorem isSchemeAffineKoszulEta_restrict
    {A A' : Type u} [CommRing A] [CommRing A'] {c : ℕ} (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (sq : IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
      (Spec.map (CommRingCat.ofHom φ)))
    (e : (pullback (Spec.map (CommRingCat.ofHom φ))).obj
        ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (ULift.{u}
          (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ≅
      (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' (ULift.{u}
        (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))))
    (he : e.hom = quotientSheafBaseChange φ _ _ hI) :
    L[Spec.map (CommRingCat.ofHom φ)].map (isSchemeAffineKoszulEta r) ≫
        isSchemeAffineBaseChangeMap _ _ (φ ∘ r) _ _ sq (affineUnitFrame _) =
      isSchemeAffinePullSingle _ (-1) e ≫ isSchemeAffineKoszulEta (φ ∘ r) := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
  let q' := CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))
  let N := ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
    (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
  let N' := ModuleCat.of (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))
    (ULift.{u} (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))
  have : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective q Ideal.Quotient.mk_surjective
  have : IsClosedImmersion (Spec.map q') :=
    IsClosedImmersion.spec_of_surjective q' Ideal.Quotient.mk_surjective
  have := restrictScalarsTranspose_isIso q N
  have := restrictScalarsTranspose_isIso q' N'
  let ε := asIso ((pullback (Spec.map q)).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q N).hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).counit.app (tilde N))
  let ε' := asIso ((pullback (Spec.map q')).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q' N').hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q')).counit.app (tilde N'))
  have hg := quotientSheafBaseChange_section φ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
    (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) hI
  rw [← he] at hg
  have hO := affineSquare_sheaf φ _ _ hI rfl sq.w ε ε' e
    (restrictScalarsTranspose_section q N) (restrictScalarsTranspose_section q' N') hg
  have t := singleToPushforward_restrict sq.w (-1)
    (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q N).hom
    (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q' N').hom
    ε ε' rfl rfl e (affineUnitFrame _) hO
  have h1 := isSchemeAffineKoszulEta_eq r
  have h2 := isSchemeAffineKoszulEta_eq (φ ∘ r)
  have h3 := isSchemeAffineBaseChangeMap_eq (Spec.map q) (tilde N) (φ ∘ r)
    (Spec.map (CommRingCat.ofHom φ)) _ sq (affineUnitFrame _)
  refine (congr (congrArg (· ≫ ·) (congrArg _ h1)) h3).trans ?_
  refine Eq.trans ?_ (congrArg _ h2.symm)
  refine Eq.trans (congr (congrArg (· ≫ ·) ?_) ?_) (t.trans (congrArg (_ ≫ ·) ?_))
  · exact rfl
  · exact eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)
  · exact rfl

end HodgeAtoms
