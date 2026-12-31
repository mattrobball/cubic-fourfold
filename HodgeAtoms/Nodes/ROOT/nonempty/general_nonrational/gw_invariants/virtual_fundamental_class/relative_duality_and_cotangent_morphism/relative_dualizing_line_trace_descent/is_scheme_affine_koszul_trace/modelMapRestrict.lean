module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulTopRingMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.modelMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleQ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.transposeSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.tildeChain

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

/-- The map of sheaves attached to the normalized Koszul map of a sequence restricts, on a smaller
affine open, to the map attached to the normalized Koszul map of the image of the sequence. -/
theorem isSchemeAffineKoszulModelMap_restrict
    {A A' : Type u} [CommRing A] [CommRing A'] {c : ℕ} (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (e : (pullback (Spec.map (CommRingCat.ofHom φ))).obj
        ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (ULift.{u}
          (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ≅
      (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' (ULift.{u}
        (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))))
    (he : e.hom = quotientSheafBaseChange φ _ _ hI) (s : ℤ)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
          (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
    (hσ : IsKoszulTopEvaluation A r (ModuleCat.of A A) (s : A) σ)
    (σ' : (DerivedCategory.singleFunctor (ModuleCat.{u} A') (-1)).obj
          (ModuleCat.of A' (ULift.{u} (A' ⧸
            Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A') (-1 - c)).obj (ModuleCat.of A' A'))
    (hσ' : IsKoszulTopEvaluation A' (φ ∘ r) (ModuleCat.of A' A') (s : A') σ') :
    L[Spec.map (CommRingCat.ofHom φ)].map (isSchemeAffineKoszulModelMap A r σ) ≫
        isSchemeAffinePullSingle _ (-1 - c) (affineSelfFrame _) =
      isSchemeAffinePullSingle _ (-1) e ≫ isSchemeAffineKoszulModelMap A' (φ ∘ r) σ' := by
  have hadd : (tilde.functor (CommRingCat.of A)).Additive := ⟨by intros; exact tilde.map_add _ _⟩
  have hadd' : (tilde.functor (CommRingCat.of A')).Additive := ⟨by intros; exact tilde.map_add _ _⟩
  let u : ModuleCat.of A A ⟶ (ModuleCat.restrictScalars φ).obj (ModuleCat.of A' A') :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of A' A'))
      { toFun := fun a => φ a, map_add' := map_add φ, map_smul' := map_mul φ }
  obtain ⟨K, K', x, q, x', q', ψ, hi, hx, hx', h1, h2⟩ := exists_koszulTop_ringMap φ r hI
    (s : A) (s : A') u (map_intCast φ s) σ hσ σ' hσ'
  obtain ⟨κ, hκ⟩ := exists_tildePullback_chain (CommRingCat.ofHom φ) ψ
  have s1 := hκ _ _ _ x x' (quotientSpanRestrictLinear φ _ _ hI) e h1 (fun m => by
      rw [he]
      exact (quotientSheafBaseChange_section φ _ _ hI m).trans
        (congrArg _ (quotientSpanRestrictLinear_apply φ _ _ hI m).symm))
  have s2 := hκ _ _ _ q q' u (affineSelfFrame (Spec.map (CommRingCat.ofHom φ))) h2
    (affineSelfFrame_section φ)
  have := isIso_Q_map_tilde_single (A := CommRingCat.of A) x
  exact model_chase L[Spec.map (CommRingCat.ofHom φ)] (isSchemeAffineKoszulModelMap_comp A r σ x q hx)
    (isSchemeAffineKoszulModelMap_comp A' (φ ∘ r) σ' x' q' hx') s1 s2

end HodgeAtoms
