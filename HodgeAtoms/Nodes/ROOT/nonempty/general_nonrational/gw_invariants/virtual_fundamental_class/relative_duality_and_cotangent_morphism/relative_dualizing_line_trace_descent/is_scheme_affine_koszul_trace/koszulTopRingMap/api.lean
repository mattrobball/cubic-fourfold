module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.shiftSingle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.extendSingle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulRingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulRingMapEval

public section

open CategoryTheory

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

universe u

/-- The Koszul top evaluations of a sequence over `A` and of its image over `A'` are represented by maps
of complexes that correspond under a map of complexes over the ring map. -/
theorem exists_koszulTop_ringMap {A A' : Type u} [CommRing A] [CommRing A'] {c : ℕ} (φ : A →+* A')
    (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    {T : ModuleCat.{u} A} {T' : ModuleCat.{u} A'} (t : T) (t' : T')
    (u : T ⟶ (ModuleCat.restrictScalars φ).obj T') (hu : u.hom t = t')
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
          (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T)
    (hσ : IsKoszulTopEvaluation A r T t σ)
    (σ' : (DerivedCategory.singleFunctor (ModuleCat.{u} A') (-1)).obj
          (ModuleCat.of A' (ULift.{u} (A' ⧸
            Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A') (-1 - c)).obj T')
    (hσ' : IsKoszulTopEvaluation A' (φ ∘ r) T' t' σ') :
    ∃ (K : CochainComplex (ModuleCat.{u} A) ℤ) (K' : CochainComplex (ModuleCat.{u} A') ℤ)
      (x : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-1)).obj (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
      (q : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T)
      (x' : K' ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A') (-1)).obj
        (ModuleCat.of A' (ULift.{u} (A' ⧸
            Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))))
      (q' : K' ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A') (-1 - c)).obj T')
      (ψ : K ⟶ ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K'),
      IsIso (DerivedCategory.Q.map x) ∧ DerivedCategory.Q.map x ≫ σ = DerivedCategory.Q.map q ∧
      DerivedCategory.Q.map x' ≫ σ' = DerivedCategory.Q.map q' ∧
      ψ ≫ ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
        (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars φ)
          (ComplexShape.up ℤ) (-1)).hom.app _ =
        x ≫ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-1)).map
          (quotientSpanRestrictLinear φ _ _ hI) ∧
      ψ ≫ ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map q' ≫
        (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars φ)
          (ComplexShape.up ℤ) (-1 - c)).hom.app _ =
        q ≫ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-1 - c)).map u := by
  obtain ⟨q, hq, hi, he⟩ := hσ
  obtain ⟨q', hq', hi', he'⟩ := hσ'
  obtain ⟨ψ, hψ⟩ := exists_koszulComplex_ringMap φ r
  have hx := extend_single_square (ModuleCat.restrictScalars φ) ComplexShape.embeddingDownNat
    (i := 0) (i' := 0) rfl ψ
    ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).map
        (koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) r)) ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl).hom)
    ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A')).map
        (koszulAugmentationChainMap A' (Fin c → A') (dotProductEquiv A' (Fin c) (φ ∘ r))) ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl).hom)
    (quotientSpanRestrictLinear φ _ _ hI)
    ((congrArg (fun z => ψ.f 0 ≫ (ModuleCat.restrictScalars φ).map z)
      (koszulAugmentation_extend_zero (φ ∘ r))).trans
      ((koszulRingMap_augmentation φ r hI ψ hψ).trans
        (congrArg (· ≫ quotientSpanRestrictLinear φ _ _ hI) (koszulAugmentation_extend_zero r)).symm))
  have hqq := extend_single_square (ModuleCat.restrictScalars φ) ComplexShape.embeddingDownNat
    (i := c) (i' := -(c : ℤ)) rfl ψ q q' u
    (koszulRingMap_top φ r ψ hψ u _ _ ((congrArg u.hom hq).trans (hu.trans hq'.symm)))
  refine ⟨_, _, _, _, _, _, _, isIso_Q_map_shift_single (a := -1) (a' := 0) (by omega) _,
    Q_map_shift_single_comp (a := -1) (a' := 0) (b := -1 - c) (b' := -(c : ℤ)) (by omega) (by omega)
      _ q σ he,
    Q_map_shift_single_comp (a := -1) (a' := 0) (b := -1 - c) (b' := -(c : ℤ)) (by omega) (by omega)
      _ q' σ' he',
    shift_single_square _ _ _ _ _ _ hx, shift_single_square _ _ _ _ _ _ hqq⟩

end HodgeAtoms
