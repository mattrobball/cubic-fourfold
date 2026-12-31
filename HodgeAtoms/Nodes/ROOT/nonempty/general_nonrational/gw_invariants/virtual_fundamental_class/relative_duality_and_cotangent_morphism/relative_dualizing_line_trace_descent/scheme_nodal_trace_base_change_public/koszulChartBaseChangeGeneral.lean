module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOverRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.conormalBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.orderedDeterminantBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- Correspondence under base change does not depend on how the degree is written. -/
theorem koszulDegree_baseChange {C P C' P' : Scheme.{u}} (i : C ⟶ P) (i' : C' ⟶ P') (h : P' ⟶ P)
    (g' : C' ⟶ C) (w : CommSq g' i' i h) {ω : DerivedCategory C.Modules}
    {ω' : DerivedCategory C'.Modules} (Λ : L[g'].obj ω ⟶ ω') {m n : ℤ} (e : m = n) {T : P.Modules}
    {T' : P'.Modules} (θ : (pullback h).obj T ≅ T') (κ : R[i].obj ω ⟶ (D[P, m]).obj T)
    (κ' : R[i'].obj ω' ⟶ (D[P', m]).obj T')
    (hκ : (derivedPushforwardBaseChange i i' h g' w).app ω ≫ R[i'].map Λ ≫ κ' =
      L[h].map κ ≫ isSchemeAffinePullSingle h m θ) :
    (derivedPushforwardBaseChange i i' h g' w).app ω ≫ R[i'].map Λ ≫
        κ' ≫ (eqToIso (congrArg (fun j : ℤ => (D[P', j]).obj T') e)).hom =
      L[h].map (κ ≫ (eqToIso (congrArg (fun j : ℤ => (D[P, j]).obj T) e)).hom) ≫
        isSchemeAffinePullSingle h n θ := by
  subst e
  simpa using hκ

/-- A chart with the Koszul formula for a map out of a derived direct image gives such a chart
after base change. -/
theorem exists_koszulChart_baseChange
    {C P C' P' : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i] (i' : C' ⟶ P') [IsClosedImmersion i'] (h : P' ⟶ P) (g' : C' ⟶ C)
    (sqi : IsPullback g' i' i h) {c : ℕ}
    {S S' : Scheme.{u}} (p : P ⟶ S) (p' : P' ⟶ S') (g : S' ⟶ S) (sqp : IsPullback h p' p g)
    [Flat (i ≫ p)]
    {A A' : Type u} [CommRing A] [CommRing A'] (χ : A →+* A') (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))).comap χ)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (a' : Spec (CommRingCat.of A') ⟶ P') [IsOpenImmersion a']
    (sqa : IsPullback a' (Spec.map (CommRingCat.ofHom χ)) h a)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (L : C.Modules) (T : P.Modules) (L' : C'.Modules) (T' : P'.Modules)
    (lam : (pullback g').obj L ≅ L') (θ : (pullback h).obj T ≅ T')
    (hBC : IsIso ((derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app ((D[C, -1]).obj L)))
    (hlam : IsIso (isSchemeAffinePullSingle g' (-1) lam))
    (τ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - c]).obj T)
    (τ' : R[i'].obj ((D[C', -1]).obj L') ⟶ (D[P', -1 - c]).obj T')
    (hτ : (derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app _ ≫
        R[i'].map (isSchemeAffinePullSingle g' (-1) lam) ≫ τ' =
      L[h].map τ ≫ isSchemeAffinePullSingle h (-1 - c) θ)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn (χ ∘ r)))
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (hord : IsOrderedConormalDeterminant i r a k sq eI eE)
    (H : IsSchemeAffineKoszulTrace i L T τ r a k sq ℓ t) :
    ∃ (k' : Spec (CommRingCat.of (A' ⧸ Ideal.span (Set.range
          (dotProductEquiv A' (Fin c) (χ ∘ r))))) ⟶ C')
      (_ : Flat k')
      (sq' : IsPullback k' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))))) i' a')
      (ek : k' ≫ g' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)) ≫ k)
      (N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj) (_ : IsConormalBaseChange sqi.w N)
      (ν : (pullback g').obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅
        (SheafOfModules.exteriorPower C'.sheaf c).obj i'.conormal.obj)
      (_ : ν.hom = (Scheme.Modules.pullbackExteriorPowerComparison g' c).app i.conormal.obj ≫
        (SheafOfModules.exteriorPower C'.sheaf c).map N.hom)
      (eI' : (pullback a').obj i'.ker.sheaf ≅ tilde (ModuleCat.of A'
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))))),
      IsOrderedConormalDeterminant i' (χ ∘ r) a' k' sq' eI'
        (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict _ k eE) ∧
      IsSchemeAffineKoszulTrace i' L' T' τ' (χ ∘ r) a' k' sq'
        (pullbackSquareTransport ek lam ≪≫ lineFrameRestrict _ k ℓ)
        (pullbackSquareTransport sqa.w θ ≪≫ targetFrameRestrict _ a t) := by
  have hs0 := span_range_dotProductEquiv_comp χ r
  have sq0 := isPullback_specMap_quotientMap χ _ _ hs0 hI
  have sq1 := sq0.paste_horiz sq
  obtain ⟨k', ek, hk'2⟩ : ∃ k' : Spec (CommRingCat.of (A' ⧸ Ideal.span (Set.range
      (dotProductEquiv A' (Fin c) (χ ∘ r))))) ⟶ C',
      k' ≫ g' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)) ≫ k ∧
      k' ≫ i' = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))))) ≫ a' :=
    ⟨sqi.lift (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)) ≫ k)
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))))) ≫ a')
      (by rw [sq1.w, Category.assoc, sqa.w]), sqi.lift_fst _ _ _, sqi.lift_snd _ _ _⟩
  have sq' : IsPullback k' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))))) i' a' := by
    refine IsPullback.of_right (h₁₂ := g') (h₂₂ := h) (v₁₃ := i) ?_ hk'2 sqi
    rw [ek, sqa.w]
    exact sq1
  have hop : IsOpenImmersion k' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq'.flip
    inferInstance
  obtain ⟨N, hN⟩ := exists_isConormalBaseChange i p i' p' g h g' sqi sqp
  have hcmp : IsIso ((Scheme.Modules.pullbackExteriorPowerComparison g' c).app i.conormal.obj) :=
    inferInstance
  obtain ⟨ν, hν⟩ : ∃ ν : (pullback g').obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅
      (SheafOfModules.exteriorPower C'.sheaf c).obj i'.conormal.obj,
      ν.hom = (Scheme.Modules.pullbackExteriorPowerComparison g' c).app i.conormal.obj ≫
        (SheafOfModules.exteriorPower C'.sheaf c).map N.hom :=
    ⟨asIso ((Scheme.Modules.pullbackExteriorPowerComparison g' c).app i.conormal.obj) ≪≫
      (SheafOfModules.exteriorPower C'.sheaf c).mapIso N, rfl⟩
  obtain ⟨eI', hord'⟩ := hord.baseChange i i' h g' sqi χ r hI a a' sqa k sq k' sq' ek N hN ν hν
    hreg' eI eE
  exact ⟨k', inferInstance, sq', ek, N, hN, ν, hν, eI', hord',
    H.baseChange i i' h g' sqi χ r hI a a' sqa k sq k' sq' ek L T L' T' lam θ hBC hlam τ τ' hτ ℓ t
      hreg hreg'⟩

end HodgeAtoms
