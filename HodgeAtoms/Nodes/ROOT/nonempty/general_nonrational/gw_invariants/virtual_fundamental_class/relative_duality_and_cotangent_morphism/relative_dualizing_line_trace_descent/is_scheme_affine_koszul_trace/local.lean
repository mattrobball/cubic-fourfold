module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomExtOfAffineCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomGlueClosed
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackObjUnitIso)
open scoped MonoidalCategory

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

/-- The affine Koszul trace condition may be checked on smaller affine opens near the points of the
closed subscheme, for the restricted sequence and the restricted frames. -/
theorem IsSchemeAffineKoszulTrace.of_local
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    (τ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - c]).obj T)
    {A : Type u} [CommRing A]
    (r : Fin c → A)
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
    (h : ∀ y : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))),
      ∃ (A' : Type u) (_ : CommRing A') (φ : A →+* A')
        (_ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)))
        (hI : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) ≤ (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
        (sq' : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))))) i
          (Spec.map (CommRingCat.ofHom φ) ≫ a)),
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) y ∈
          Set.range (Spec.map (CommRingCat.ofHom φ)) ∧
        IsSchemeAffineKoszulTrace i L T τ (φ ∘ r) (Spec.map (CommRingCat.ofHom φ) ≫ a) _ sq'
          (lineFrameRestrict _ k ℓ) (targetFrameRestrict _ a t)) :
    IsSchemeAffineKoszulTrace i L T τ r a k sq ℓ t := by
  let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  have hk : IsOpenImmersion k :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip (inferInstance : IsOpenImmersion a)
  have hm := isSchemeAffineBaseChangeMap_isIso i L r a k sq ℓ
  obtain ⟨τ₀, h₀, -⟩ := IsSchemeAffineKoszulMap.existsUnique i L T r a k sq ℓ t hreg hm
  rw [isSchemeAffineKoszulTrace_iff_map]
  suffices hτ : L[a].map τ = τ₀ by rw [hτ]; exact h₀
  refine derivedHom_ext_of_affine_cover
    (fun {A'} j => IsOpenImmersion j ∧ L[j].map (L[a].map τ) = L[j].map τ₀)
    (fun j h => h.1) (fun p => ?_) (fun {A₁ A₂} j j' _ h => ?_) (fun {A'} j hj n hn => ?_) _ _
    (fun j h => h.2)
  · by_cases hp : p ∈ Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    · obtain ⟨y, rfl⟩ := hp
      obtain ⟨A', _, φ, hφ, hI, sq', ⟨z, hz⟩, htr⟩ := h y
      refine ⟨CommRingCat.of A', Spec.map (CommRingCat.ofHom φ), z, ⟨hφ, ?_⟩, hz⟩
      let κ := (Scheme.Modules.derivedPullbackComp (Spec.map (CommRingCat.ofHom φ)) a)
      have h1 := IsSchemeAffineKoszulMap.restrict i L T φ r hI a k sq ℓ t sq' hreg τ₀
        (κ.inv.app _ ≫ L[Spec.map (CommRingCat.ofHom φ)].map τ₀ ≫ κ.hom.app _)
        (κ.hom_inv_id_app_assoc _ _).symm h₀
      rw [isSchemeAffineKoszulTrace_iff_map] at htr
      have hflat : φ.Flat := Flat.SpecMap_iff.mp
        (inferInstance : Flat (Spec.map (CommRingCat.ofHom φ)))
      have hreg' := Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ hflat r hreg
      have hk' : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
          (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback sq'.flip
          (inferInstance : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ) ≫ a))
      have h2 := (IsSchemeAffineKoszulMap.existsUnique i L T (φ ∘ r) _ _ sq' _ _ hreg'
        (isSchemeAffineBaseChangeMap_isIso i L (φ ∘ r) _ _ sq' _)).unique htr h1
      rw [← cancel_mono (κ.hom.app _), ← cancel_epi (κ.inv.app _), ← h2]
      exact (congrArg (fun x => κ.inv.app _ ≫ x) (κ.hom.naturality τ)).trans
        (κ.inv_hom_id_app_assoc _ _)
    · obtain ⟨f, hf, hfp⟩ : ∃ f ∈ I, p ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
        have h1 : p ∉ PrimeSpectrum.zeroLocus (I : Set A) := by
          intro h2
          apply hp
          have h3 := range_comap_of_surjective (A ⧸ I) (Ideal.Quotient.mk I)
            Ideal.Quotient.mk_surjective
          rw [Ideal.mk_ker] at h3
          exact h3.ge h2
        obtain ⟨f, hf, h2⟩ := Set.not_subset.1 h1
        exact ⟨f, hf, h2⟩
      let φ := algebraMap A (Localization.Away f)
      have hφ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) :=
        inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))))
      have hr : Set.range (Spec.map (CommRingCat.ofHom φ)) =
          (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) :=
        PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
      obtain ⟨z, hz⟩ : p ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) := by rw [hr]; exact hfp
      refine ⟨CommRingCat.of (Localization.Away f), Spec.map (CommRingCat.ofHom φ), z, ⟨hφ, ?_⟩, hz⟩
      have h0 := isZero_derivedPullback_derivedPushforward_of_disjoint i
        (Spec.map (CommRingCat.ofHom φ) ≫ a) (fun y hy => by
          obtain ⟨x, hx⟩ := hy
          obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback sq y
            (Spec.map (CommRingCat.ofHom φ) x) hx.symm
          have h1 : Spec.map (CommRingCat.ofHom φ) x ∈
              (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := hr ▸ Set.mem_range_self x
          rw [← hw] at h1
          have h2 : Ideal.Quotient.mk I f ∈ w.asIdeal := by
            rw [Ideal.Quotient.eq_zero_iff_mem.2 hf]
            exact w.asIdeal.zero_mem
          exact h1 h2) ((D[C, -1]).obj L)
      exact (h0.of_iso ((Scheme.Modules.derivedPullbackComp (Spec.map (CommRingCat.ofHom φ)) a).app _)).eq_of_src _ _
  · have h1 := h.1
    refine ⟨inferInstance, ?_⟩
    rw [← cancel_epi ((Scheme.Modules.derivedPullbackComp j' j).hom.app _)]
    exact ((Scheme.Modules.derivedPullbackComp j' j).hom.naturality (L[a].map τ)).symm.trans
      ((congrArg (fun x => L[j'].map x ≫ _) h.2).trans
        ((Scheme.Modules.derivedPullbackComp j' j).hom.naturality τ₀))
  · have h1 := hj.1
    obtain ⟨φ, rfl⟩ : ∃ φ : A →+* A', j = Spec.map (CommRingCat.ofHom φ) :=
      ⟨(Spec.preimage j).hom, (Spec.map_preimage j).symm⟩
    exact subsingleton_shiftedHom_of_smaller_chart i L T φ r a k sq ℓ t hreg n hn

end HodgeAtoms
