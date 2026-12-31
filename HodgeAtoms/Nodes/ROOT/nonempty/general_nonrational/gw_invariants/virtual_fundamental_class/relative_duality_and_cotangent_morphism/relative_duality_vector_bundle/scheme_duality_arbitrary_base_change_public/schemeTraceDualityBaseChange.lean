module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDegreeZeroPullbackComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeTraceVectorBundleDualityMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceDualityForms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.singleTensorPairingBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.coefficientPairingBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPushforwardBaseChangeLaxTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDualityBaseChangeRightTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_braided.schemeDerivedPullbackBraided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pushforward_base_change_shift.schemeDerivedPushforwardBaseChangeShift

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "single[" X "," n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

local notation "D[" g "," n "," M "]" =>
  derivedSingleCochainComparison (Scheme.Modules.pullback g) L[g] α[g] n M

local notation "σ[" g "]" => totalLeftDerivedShiftIso
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (1 : ℤ)

local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

local notation "τ[" f "]" => @Functor.commShiftIso _ _ _ _ (Stacks.Duality.derivedPushforward f) ℤ
  _ _ _ (Scheme.Modules.rightDerivedPushforward_commShift f) (1 : ℤ)

/-- Base change of the trace-duality morphism of a finite locally free sheaf `V` with values in
a finite locally free sheaf `ω` in degree minus one, for traces that correspond under base
change. -/
theorem schemeTraceDuality_baseChange {S C S' C' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S')
    (g : S' ⟶ S) (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (hg : schemeDerivedPullbackIsStrong g) (hg' : schemeDerivedPullbackIsStrong g')
    (V ω : C.Modules) [V.IsQuasicoherent] (ω' : C'.Modules)
    (β : (Scheme.Modules.pullback g').obj ω ⟶ ω')
    (hV : Scheme.Modules.isFiniteLocallyFree C V) (hω : Scheme.Modules.isFiniteLocallyFree C ω)
    (hV' : Scheme.Modules.isFiniteLocallyFree C' ((Scheme.Modules.pullback g').obj V))
    (hω' : Scheme.Modules.isFiniteLocallyFree C' ω')
    (hFD : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g').obj (SheafOfModules.dual V)))
    (hFω : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g').obj ω))
    (hD : _root_.Flat C.sheaf (SheafOfModules.dual V))
    (hD' : _root_.Flat C'.sheaf (SheafOfModules.dual ((Scheme.Modules.pullback g').obj V)))
    (tr : R[f].obj ((single[C, -1]).obj ω) ⟶ derivedStructureSheaf S)
    (tr' : R[f'].obj ((single[C', -1]).obj ω') ⟶ derivedStructureSheaf S')
    (htr : (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
        ((single[C, -1]).obj ω) ≫ R[f'].map (D[g', -1, ω] ≫ (single[C', -1]).map β) ≫ tr' =
      L[g].map tr ≫ (derivedPullbackStructureSheafIso g).hom)
    (hb : IsIso (schemeDerivedSheafBaseChange f f' g g' sq.w V)) :
    ((σ[g]).hom.app (R[f].obj ((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω))) ≫
        (schemeDerivedSheafBaseChange f f' g g' sq.w (SheafOfModules.dual V ⊗ ω) ≫
          R[f'].map ((single[C', 0]).map (schemeCoefficientPullback g' V ω ω' β)))⟦(1 : ℤ)⟧') ≫
        (τ[f']).inv.app _ ≫
          R[f'].map (schemeTraceCoefficientComparison ((Scheme.Modules.pullback g').obj V) ω'
            hV' hω') ≫
            schemeTraceVectorBundleDualityMorphism f' ((Scheme.Modules.pullback g').obj V) ω' tr' =
      L[g].map ((τ[f]).inv.app _ ≫
          R[f].map (schemeTraceCoefficientComparison V ω hV hω) ≫
            schemeTraceVectorBundleDualityMorphism f V ω tr) ≫
        schemeDualityBaseChangeRight g (schemeDerivedSheafBaseChange f f' g g' sq.w V) hb hg := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
  letI : SymmetricCategory (DerivedCategory S.Modules) := derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory C.Modules) := derived_symmetric_monoidal_tensor C.sheaf
  letI : SymmetricCategory (DerivedCategory S'.Modules) :=
    derived_symmetric_monoidal_tensor S'.sheaf
  letI : SymmetricCategory (DerivedCategory C'.Modules) :=
    derived_symmetric_monoidal_tensor C'.sheaf
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
  letI : MonoidalClosed (DerivedCategory C'.Modules) := schemeDerivedClosed C'
  letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
  letI : (L[f']).OplaxMonoidal := schemeDerivedPullbackOplax f'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : (L[g']).OplaxMonoidal := schemeDerivedPullbackOplax g'
  haveI := hb
  have hs := singleTensorShift_baseChange g' (schemePullbackDualComparison g' V) β hD
    (schemeFiniteLocallyFree_flat C ω hω) hFD hFω hD' (schemeFiniteLocallyFree_flat C' ω' hω')
  have hq := singleTensorPairing_baseChange g' (schemePullbackDualComparison g' V)
    ((ihom.ev V).app (𝟙_ C.Modules))
    ((ihom.ev ((Scheme.Modules.pullback g').obj V)).app (𝟙_ C'.Modules))
    (schemePullbackDualComparison_evaluation g' V) (schemeFiniteLocallyFree_flat C V hV) hD
    (schemeFiniteLocallyFree_flat C' _ hV') hFD hD'
  have hr := schemeDualCoefficientShift_baseChange f f' g g' sq V ω ω' β
  exact coefficientDuality_baseChange_of_oplax
    (T := ((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω))⟦(1 : ℤ)⟧)
    (T' := ((single[C', 0]).obj
      (SheafOfModules.dual ((Scheme.Modules.pullback g').obj V) ⊗ ω'))⟦(1 : ℤ)⟧)
    (Scheme.Modules.derivedAdjunction f)
    (Scheme.Modules.derivedAdjunction f') L[g'] L[g] hg'.1 hg'.2 hg.1 hg.2
    (schemeDerivedPullback_map_braiding g') (schemeDerivedPullback_map_braiding g)
    (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩)
    (schemeDerivedPushforwardBaseChange_lax_tensor f f' g g' ⟨sq.w⟩ hg hg')
    _ _ tr _ _ tr'
    ((σ[g']).hom.app ((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω)) ≫
      (D[g', 0, SheafOfModules.dual V ⊗ ω] ≫ (single[C', 0]).map
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g') (SheafOfModules.dual V) ω ≫
          (schemePullbackDualComparison g' V ⊗ₘ β)))⟦(1 : ℤ)⟧')
    (D[g', 0, SheafOfModules.dual V] ≫ (single[C', 0]).map (schemePullbackDualComparison g' V))
    (D[g', -1, ω] ≫ (single[C', -1]).map β) (D[g', 0, V])
    (derivedPullbackStructureSheafIso g).hom hs hq htr.symm
    (asIso (schemeDerivedSheafBaseChange f f' g g' sq.w V)) rfl _ _ _ hr
    _ (schemeTraceCoefficientComparison_eq_curry V ω hV hω hD)
    _ (schemeTraceCoefficientComparison_eq_curry _ ω' hV' hω' hD')
    _ (schemeTraceVectorBundleDualityMorphism_eq_evaluation f V ω tr)
    _ (schemeTraceVectorBundleDualityMorphism_eq_evaluation f' _ ω' tr')
    _ (schemeDualityBaseChangeRight_eq_dualityTargetTransport g _ hb hg)

end HodgeAtoms
