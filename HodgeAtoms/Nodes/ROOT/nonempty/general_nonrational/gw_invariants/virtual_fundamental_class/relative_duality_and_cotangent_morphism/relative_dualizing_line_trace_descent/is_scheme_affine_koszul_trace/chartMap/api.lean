module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartChase
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.modelMapRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.api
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

/-- The affine Koszul trace condition for a map on the whole scheme is the condition for its
restriction to the chart. -/
theorem isSchemeAffineKoszulTrace_iff_map
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (τ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - c]).obj T) :
    IsSchemeAffineKoszulTrace i L T τ r a k sq ℓ t ↔
      IsSchemeAffineKoszulMap i L T r a k sq ℓ t (L[a].map τ) :=
  isSchemeAffineKoszulTrace_iff i L T τ r a k sq ℓ t

/-- For a weakly regular sequence whose base-change map is an isomorphism, exactly one map on the
chart satisfies the affine Koszul trace condition. -/
theorem IsSchemeAffineKoszulMap.existsUnique
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hm : IsIso (isSchemeAffineBaseChangeMap i L r a k sq ℓ)) :
    ∃! τ, IsSchemeAffineKoszulMap i L T r a k sq ℓ t τ := by
  obtain ⟨σ, hσ, hu⟩ := IsKoszulTopEvaluation.existsUnique r hreg (ModuleCat.of A A)
    ((-1 : A) ^ (c * (c - 1) / 2))
  have hE := isSchemeAffineKoszulEta_isIso r
  have hp := isSchemeAffinePullSingle_isIso a (-1 - c) t
  obtain ⟨τ, hτ, hτu⟩ := existsUnique_chase (isSchemeAffineKoszulEta r)
    (isSchemeAffineBaseChangeMap i L r a k sq ℓ) (isSchemeAffineKoszulModelMap A r σ)
    (isSchemeAffinePullSingle a (-1 - c) t) hE hm hp
  refine ⟨τ, ⟨hm, σ, hσ, hτ⟩, ?_⟩
  rintro τ' ⟨_, σ', hσ', h⟩
  obtain rfl := hu σ' hσ'
  exact hτu τ' h

/-- The affine Koszul trace condition for a map on a chart restricts to a smaller affine open. -/
theorem IsSchemeAffineKoszulMap.restrict
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (sq' : IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))))) i
      (Spec.map (CommRingCat.ofHom φ) ≫ a))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (τ : L[a].obj (R[i].obj ((D[C, -1]).obj L)) ⟶ L[a].obj ((D[P, -1 - c]).obj T))
    (τ' : L[Spec.map (CommRingCat.ofHom φ) ≫ a].obj (R[i].obj ((D[C, -1]).obj L)) ⟶
      L[Spec.map (CommRingCat.ofHom φ) ≫ a].obj ((D[P, -1 - c]).obj T))
    (hτ : L[Spec.map (CommRingCat.ofHom φ)].map τ ≫
        (Scheme.Modules.derivedPullbackComp (Spec.map (CommRingCat.ofHom φ)) a).hom.app _ =
      (Scheme.Modules.derivedPullbackComp (Spec.map (CommRingCat.ofHom φ)) a).hom.app _ ≫ τ')
    (h : IsSchemeAffineKoszulMap i L T r a k sq ℓ t τ) :
    IsSchemeAffineKoszulMap i L T (φ ∘ r) (Spec.map (CommRingCat.ofHom φ) ≫ a) _ sq'
      (lineFrameRestrict _ k ℓ) (targetFrameRestrict _ a t) τ' := by
  have hs : Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))) =
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))).map φ := by
    rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
    simp only [Ideal.map_ofList, List.map_ofFn]
  have sq0 := IsPullback.of_right sq' (by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl) sq
  have hflat : φ.Flat := Flat.SpecMap_iff.mp
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom φ)))
  have hreg' := Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ hflat r hreg
  obtain ⟨hm, σ, hσ, he⟩ := h
  obtain ⟨σ', hσ', -⟩ := IsKoszulTopEvaluation.existsUnique (φ ∘ r) hreg' (ModuleCat.of A' A')
    ((-1 : A') ^ (c * (c - 1) / 2))
  have hq := quotientSheafBaseChange_isIso φ _ _ hI hs
  let e := @asIso _ _ _ _ _ hq
  have G3 := isSchemeAffineKoszulEta_restrict φ r hI sq0 e rfl
  have hK := isSchemeAffineKoszulModelMap_restrict φ r hI hreg e rfl ((-1) ^ (c * (c - 1) / 2))
    σ (by push_cast; exact hσ) σ' (by push_cast; exact hσ')
  have G2 := isSchemeAffinePullSingle_comp (Spec.map (CommRingCat.ofHom φ)) a (-1 - c) t
    (affineSelfFrame _)
  rw [← targetFrameRestrict_eq] at G2
  have G1 := isSchemeAffineBaseChangeMap_restrict i L φ r hI a k sq sq' sq0 ℓ
  rw [← lineFrameRestrict_eq] at G1
  have hs1 : IsIso (isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom φ)) (-1) e) :=
    isSchemeAffinePullSingle_isIso _ _ _
  have hE := isSchemeAffineKoszulEta_isIso r
  have hE' := isSchemeAffineKoszulEta_isIso (φ ∘ r)
  have hθ : IsIso (isSchemeAffineBaseChangeMap _ _ (φ ∘ r) _ _ sq0 (affineUnitFrame _)) := by
    have h1 := @IsIso.comp_isIso _ _ _ _ _ _ _ hs1 hE'
    rw [← G3] at h1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hE) h1
  obtain ⟨hm', he'⟩ := trace_chase_local
    (Scheme.Modules.derivedPullbackComp (Spec.map (CommRingCat.ofHom φ)) a) hm hs1 hθ he hτ G1 G2 G3 hK
  exact ⟨hm', σ', hσ', he'⟩

end HodgeAtoms
