module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import Mathlib.RingTheory.Regular.RegularSequence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.baseChangeShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The degree-zero Koszul trace condition passes to a base change along a flat morphism when
derived pushforward base change is an isomorphism. -/
theorem isKoszulTraceDegreeZero_baseChange
    {C P C' P' : Scheme.{u}} (i : C ⟶ P) (i' : C' ⟶ P') (h : P' ⟶ P) (g' : C' ⟶ C)
    (sqi : IsPullback g' i' i h) [Flat g']
    (L : C.Modules) (T : P.Modules) (L' : C'.Modules) (T' : P'.Modules)
    (lam : (pullback g').obj L ≅ L') (θ : (pullback h).obj T ≅ T')
    {c : ℕ} {d : ℤ} (hd : 1 + (-1 - (c : ℤ)) = d)
    (ρ : R[i].obj ((D[C, 0]).obj L) ⟶ (D[P, d]).obj T)
    (ρ' : R[i'].obj ((D[C', 0]).obj L') ⟶ (D[P', d]).obj T')
    (he : directImageBaseChange i i' h g' ⟨sqi.w⟩ 0 lam ≫ ρ' =
      L[h].map ρ ≫ isSchemeAffinePullSingle h d θ)
    (hBC : IsIso ((Scheme.Modules.derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app
      ((D[C, -1]).obj L)))
    {A₀ A : Type u} [CommRing A₀] [CommRing A] (χ : A₀ →+* A) (r : Fin c → A₀)
    (hI : Ideal.span (Set.range (dotProductEquiv A₀ (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) (χ ∘ r)))).comap χ)
    (a₀ : Spec (CommRingCat.of A₀) ⟶ P) [IsOpenImmersion a₀]
    (a : Spec (CommRingCat.of A) ⟶ P') [IsOpenImmersion a]
    (sqa : IsPullback a (Spec.map (CommRingCat.ofHom χ)) h a₀)
    (k₀ : V[A₀, r] ⟶ C) (sq₀ : IsPullback k₀ quot[A₀, r] i a₀)
    (k : V[A, χ ∘ r] ⟶ C') (sq : IsPullback k quot[A, χ ∘ r] i' a)
    (ek : k ≫ g' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) (χ ∘ r)))) χ hI)) ≫ k₀)
    (ℓ₀ : (pullback k₀).obj L ≅ tilde (R := CommRingCat.of
        (A₀ ⧸ Ideal.span (Set.range (dotProductEquiv A₀ (Fin c) r))))
      (ModuleCat.of (A₀ ⧸ Ideal.span (Set.range (dotProductEquiv A₀ (Fin c) r)))
        (ULift.{u} (A₀ ⧸ Ideal.span (Set.range (dotProductEquiv A₀ (Fin c) r))))))
    (ℓ : (pullback k).obj L' ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) (χ ∘ r)))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) (χ ∘ r))))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) (χ ∘ r)))))))
    (hℓ : pullbackSquareTransport ek lam ≪≫
      lineFrameRestrict (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) (χ ∘ r)))) χ hI))) k₀ ℓ₀ = ℓ)
    (t₀ : (pullback a₀).obj T ≅ tilde (ModuleCat.of A₀ A₀))
    (hreg₀ : RingTheory.Sequence.IsWeaklyRegular A₀ (List.ofFn r))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (χ ∘ r)))
    (hr : IsKoszulTraceDegreeZero i L T hd ρ r a₀ k₀ sq₀ ℓ₀ t₀) :
    IsKoszulTraceDegreeZero i' L' T' hd ρ' (χ ∘ r) a k sq ℓ
      (pullbackSquareTransport sqa.w θ ≪≫ targetFrameRestrict (Spec.map (CommRingCat.ofHom χ)) a₀ t₀) := by
  let t : (pullback a).obj T' ≅ tilde (ModuleCat.of A A) :=
    pullbackSquareTransport sqa.w θ ≪≫ targetFrameRestrict (Spec.map (CommRingCat.ofHom χ)) a₀ t₀
  let τ := shiftedPushforwardMap i (show (1 : ℤ) + (-1) = 0 by omega) hd ρ
  let τ' := shiftedPushforwardMap i' (show (1 : ℤ) + (-1) = 0 by omega) hd ρ'
  have hshift : (Scheme.Modules.derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app
        ((D[C, -1]).obj L) ≫ R[i'].map (isSchemeAffinePullSingle g' (-1) lam) ≫ τ' =
      L[h].map τ ≫ isSchemeAffinePullSingle h (-1 - (c : ℤ)) θ := by
    have hs := shiftedPushforwardMap_baseChange i i' h g' ⟨sqi.w⟩
      lam θ (show (1 : ℤ) + (-1) = 0 by omega) hd ρ ρ' he
    rw [directImageBaseChange_eq, Category.assoc] at hs
    exact hs
  have hlam : IsIso (isSchemeAffinePullSingle g' (-1) lam) :=
    isSchemeAffinePullSingle_isIso g' (-1) lam
  have hr0 : IsSchemeAffineKoszulTrace i L T τ r a₀ k₀ sq₀ ℓ₀ t₀ :=
    (isKoszulTraceDegreeZero_iff i L T hd ρ r a₀ k₀ sq₀ ℓ₀ t₀).mp hr
  have hr1 := hr0.baseChange i i' h g' sqi χ r hI a₀ a sqa k₀ sq₀ k sq ek
    L T L' T' lam θ hBC hlam τ τ' hshift ℓ₀ t₀ hreg₀ hreg
  subst hℓ
  exact (isKoszulTraceDegreeZero_iff i' L' T' hd ρ' (χ ∘ r) a k sq _ t).mpr hr1

end HodgeAtoms
