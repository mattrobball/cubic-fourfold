module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.frameChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIsoOpenImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.chase

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- `isSchemeAffineBaseChangeMap_eq` with the structure sheaf written as the sheaf of a module. -/
theorem isSchemeAffineBaseChangeMap_eq_functor {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules)
    {c : ℕ} {A : Type u} [CommRing A] (r : Fin c → A) (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) :
    isSchemeAffineBaseChangeMap i L r a k sq ℓ = (directImageBaseChange i (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) a k ⟨sq.w⟩ (-1)
      (N := (tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).obj
        (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ℓ) :=
  (isSchemeAffineBaseChangeMap_eq i L r a k sq ℓ).trans
    ((eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)).trans
      (directImageBaseChange_eq _ _ _ _ _ _ _).symm)

/-- The base change map of an affine chart is an isomorphism. -/
theorem isIso_affineBaseChangeMap_functor {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules)
    {c : ℕ} {A : Type u} [CommRing A] (r : Fin c → A) (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) :
    IsIso (directImageBaseChange i (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) a k ⟨sq.w⟩ (-1)
      (N := (tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).obj
        (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ℓ) := by
  rw [← isSchemeAffineBaseChangeMap_eq_functor]
  exact isSchemeAffineBaseChangeMap_isIso_of_isOpenImmersion i L r a k sq ℓ

/-- The affine Koszul condition in terms of `affineDirectImageUnit`: the base change map is an
isomorphism, and the map on `Spec A` corresponding to `τ` is given by a normalized map of modules. -/
theorem isSchemeAffineKoszulTrace_iff_unit {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules)
    (T : P.Modules) {c : ℕ} (τ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - c]).obj T)
    {A : Type u} [CommRing A] (r : Fin c → A) (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) :
    IsSchemeAffineKoszulTrace i L T τ r a k sq ℓ t ↔
      ∃ (_ : IsIso (directImageBaseChange i (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) a k ⟨sq.w⟩ (-1)
      (N := (tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).obj
        (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ℓ))
        (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
            ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span (Set.range
              (dotProductEquiv A (Fin c) r))))).obj (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ⟶
          (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
        (τ' : R[Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))].obj ((D[Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), -1]).obj ((tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).obj (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))) ⟶
          (D[Spec (CommRingCat.of A), -1 - c]).obj
            ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A A))),
        IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ ∧
        (directImageBaseChange i (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) a k ⟨sq.w⟩ (-1)
      (N := (tilde.functor (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).obj
        (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ℓ) ≫ τ' = L[a].map τ ≫ isSchemeAffinePullSingle a (-1 - c)
            (N := (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A A)) t ∧
        affineDirectImageUnit (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
          (-1) (ModuleCat.of _ (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ≫ τ' = tildeDerivedMap σ := by
  exact (isSchemeAffineKoszulTrace_iff i L T τ r a k sq ℓ t).trans
    (exists_isIso_inv_comp_iff (isSchemeAffineBaseChangeMap_eq_functor i L r a k sq ℓ)
      (isSchemeAffineKoszulEta_eq_unit r) _ (isSchemeAffineKoszulModelMap_eq_tilde A r))

end HodgeAtoms
