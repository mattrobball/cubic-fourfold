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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.singleToPushforwardRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.etaRingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.modelMapRingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.quotientPullSingleIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.baseChangePaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.chartBaseChangePaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.pullbackSquareTransport.api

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

/-- The affine Koszul formula for a trace passes to a base change. -/
theorem IsSchemeAffineKoszulTrace.baseChange
    {C P C' P' : Scheme.{u}} (i : C ⟶ P) (i' : C' ⟶ P') (h : P' ⟶ P) (g' : C' ⟶ C)
    (sqi : IsPullback g' i' i h) {c : ℕ}
    {A A' : Type u} [CommRing A] [CommRing A'] (χ : A →+* A') (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))).comap χ)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (a' : Spec (CommRingCat.of A') ⟶ P') [IsOpenImmersion a']
    (sqa : IsPullback a' (Spec.map (CommRingCat.ofHom χ)) h a)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (k' : Spec (CommRingCat.of (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))) ⟶
      C')
    (sq' : IsPullback k' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))))) i' a')
    (ek : k' ≫ g' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)) ≫ k)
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
    (H : IsSchemeAffineKoszulTrace i L T τ r a k sq ℓ t) :
    IsSchemeAffineKoszulTrace i' L' T' τ' (χ ∘ r) a' k' sq'
      (pullbackSquareTransport ek lam ≪≫ lineFrameRestrict _ k ℓ)
      (pullbackSquareTransport sqa.w θ ≪≫ targetFrameRestrict _ a t) := by
  have hs : Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))) =
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))).map χ := by
    rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
    simp only [Ideal.map_ofList, List.map_ofFn]
  have sqOuter : IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)) ≫ k)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))))))
      i (Spec.map (CommRingCat.ofHom χ) ≫ a) := by
    have hp := sq'.paste_horiz sqi
    rwa [ek, sqa.w] at hp
  have sq0 := IsPullback.of_right sqOuter (by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl) sq
  obtain ⟨hm, σ, hσ, he⟩ := (isSchemeAffineKoszulTrace_iff i L T τ r a k sq ℓ t).mp H
  obtain ⟨σ', hσ', -⟩ := IsKoszulTopEvaluation.existsUnique (χ ∘ r) hreg' (ModuleCat.of A' A')
    ((-1 : A') ^ (c * (c - 1) / 2))
  have hq := quotientSheafBaseChange_isIso χ _ _ hI hs
  let e := @asIso _ _ _ _ _ hq
  have G3 := isSchemeAffineKoszulEta_ringMap χ r hI sq0 e rfl
  have hK := isSchemeAffineKoszulModelMap_ringMap χ r hI e rfl ((-1) ^ (c * (c - 1) / 2))
    σ (by push_cast; exact hσ) σ' (by push_cast; exact hσ')
  have hs1 : IsIso (isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom χ)) (-1) e) :=
    isSchemeAffinePullSingle_quotient_isIso χ r hI hreg hreg' e rfl
  have hE := isSchemeAffineKoszulEta_isIso r
  have hE' := isSchemeAffineKoszulEta_isIso (χ ∘ r)
  have hθ : IsIso (isSchemeAffineBaseChangeMap _ _ (χ ∘ r) _ _ sq0 (affineUnitFrame _)) := by
    have h1 := @IsIso.comp_isIso _ _ _ _ _ _ _ hs1 hE'
    rw [← G3] at h1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hE) h1
  have G1 := isSchemeAffineBaseChangeMap_baseChange i i' h g' sqi χ r hI a a' sqa k sq k' sq'
    sq0 ek L L' lam ℓ
  have hTargetFrame :
      (Scheme.Modules.pullbackCongr sqa.w).app T ≪≫
          ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom χ)) a).app T).symm ≪≫
          (pullback (Spec.map (CommRingCat.ofHom χ))).mapIso t ≪≫
          affineSelfFrame (Spec.map (CommRingCat.ofHom χ)) =
        ((Scheme.Modules.pullbackComp a' h).app T).symm ≪≫ (pullback a').mapIso θ ≪≫
          (pullbackSquareTransport sqa.w θ ≪≫ targetFrameRestrict _ a t) := by
    ext1
    simp only [pullbackSquareTransport_eq, targetFrameRestrict_eq, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (pullback a').map_id, Category.id_comp,
      Iso.inv_hom_id_assoc]
  have G2 := isSchemeAffinePullSingle_square sqa.w.symm (-1 - c) t
    (pullbackSquareTransport sqa.w θ ≪≫ targetFrameRestrict _ a t) θ
    (affineSelfFrame (Spec.map (CommRingCat.ofHom χ))) hTargetFrame
  have hb : IsIso ((derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app ((D[C, -1]).obj L) ≫
      R[i'].map (isSchemeAffinePullSingle g' (-1) lam)) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hBC (@Functor.map_isIso _ _ _ _ _ _ _ _ hlam)
  have hτ' : ((derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app ((D[C, -1]).obj L) ≫
      R[i'].map (isSchemeAffinePullSingle g' (-1) lam)) ≫ τ' =
      L[h].map τ ≫ isSchemeAffinePullSingle h (-1 - c) θ := by
    simpa only [Category.assoc] using hτ
  obtain ⟨hm', he'⟩ := trace_chase_baseChange
    (Scheme.Modules.derivedPullbackSquareIso a a' h (Spec.map (CommRingCat.ofHom χ)) ⟨sqa.w.symm⟩)
    hm hb hτ' hs1 hθ he G1 G2 G3 hK
  exact (isSchemeAffineKoszulTrace_iff i' L' T' τ' (χ ∘ r) a' k' sq' _ _).mpr ⟨hm', σ', hσ', he'⟩

end HodgeAtoms
