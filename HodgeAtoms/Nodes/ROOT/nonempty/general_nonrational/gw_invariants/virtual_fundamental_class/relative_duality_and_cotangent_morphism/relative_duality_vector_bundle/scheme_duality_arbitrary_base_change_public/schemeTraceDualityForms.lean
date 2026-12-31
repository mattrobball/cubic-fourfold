module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDegreeZeroPullbackComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeTraceVectorBundleDualityMorphism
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

/-- Base change of the shifted coefficient map into the direct image. -/
theorem schemeCoefficientShift_baseChange {S C S' C' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S')
    (g : S' ⟶ S) (g' : C' ⟶ C) (sq : IsPullback g' f' f g) {K : DerivedCategory C.Modules}
    {K' : DerivedCategory C'.Modules} (w : L[g'].obj K ⟶ K') :
    ((σ[g]).hom.app (R[f].obj K) ≫
        ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app K ≫
          R[f'].map w)⟦(1 : ℤ)⟧') ≫ (τ[f']).inv.app K' =
      L[g].map ((τ[f]).inv.app K) ≫
        (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app (K⟦(1 : ℤ)⟧) ≫
          R[f'].map ((σ[g']).hom.app K ≫ w⟦(1 : ℤ)⟧') := by
  have h1 := schemeDerivedPushforwardBaseChange_shift f f' g g' sq K
  have h2 := (τ[f']).inv.naturality w
  dsimp only [Functor.comp_map] at h1 h2
  rw [Functor.map_comp R[f'], reassoc_of% h1, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun k => (σ[g]).hom.app (R[f].obj K) ≫
    ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app K)⟦(1 : ℤ)⟧' ≫ k) h2

/-- Base change of the shifted coefficient map for the dual of a sheaf tensored with a second
sheaf, with the coefficient comparison written through the comparison of duals. -/
theorem schemeDualCoefficientShift_baseChange {S C S' C' : Scheme.{0}} (f : C ⟶ S)
    (f' : C' ⟶ S') (g : S' ⟶ S) (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (V ω : C.Modules) [V.IsQuasicoherent] (ω' : C'.Modules)
    (β : (Scheme.Modules.pullback g').obj ω ⟶ ω') :
    ((σ[g]).hom.app (R[f].obj ((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω))) ≫
        (schemeDerivedSheafBaseChange f f' g g' sq.w (SheafOfModules.dual V ⊗ ω) ≫
          R[f'].map ((single[C', 0]).map (schemeCoefficientPullback g' V ω ω' β)))⟦(1 : ℤ)⟧') ≫
        (τ[f']).inv.app _ =
      L[g].map ((τ[f]).inv.app ((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω))) ≫
        (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
          (((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω))⟦(1 : ℤ)⟧) ≫
          R[f'].map ((σ[g']).hom.app ((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω)) ≫
            (D[g', 0, SheafOfModules.dual V ⊗ ω] ≫ (single[C', 0]).map
              (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g') (SheafOfModules.dual V) ω ≫
                (schemePullbackDualComparison g' V ⊗ₘ β)))⟦(1 : ℤ)⟧') := by
  have h := schemeCoefficientShift_baseChange f f' g g' sq
    (D[g', 0, SheafOfModules.dual V ⊗ ω] ≫ (single[C', 0]).map
      (schemeCoefficientPullback g' V ω ω' β))
  have h0 : schemeDerivedSheafBaseChange f f' g g' sq.w (SheafOfModules.dual V ⊗ ω) ≫
        R[f'].map ((single[C', 0]).map (schemeCoefficientPullback g' V ω ω' β)) =
      (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
          ((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω)) ≫
        R[f'].map (D[g', 0, SheafOfModules.dual V ⊗ ω] ≫ (single[C', 0]).map
          (schemeCoefficientPullback g' V ω ω' β)) := by
    rw [Functor.map_comp]
    exact Category.assoc _ _ _
  rw [h0, h, schemeCoefficientPullback_def]

/-- Derived pullback of modules is compatible with the braidings, through its oplax tensor
comparison. -/
theorem schemeDerivedPullback_map_braiding {S S' : Scheme.{0}} (g : S' ⟶ S)
    (X Y : DerivedCategory S.Modules) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory S'.Modules) :=
      derived_symmetric_monoidal_tensor S'.sheaf
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    L[g].map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ L[g] Y X =
      Functor.OplaxMonoidal.δ L[g] X Y ≫ (β_ (L[g].obj X) (L[g].obj Y)).hom :=
  schemeDerivedPullbackBraided g X Y

/-- The trace-duality morphism of a sheaf, written with the derived tensor structures of
schemes. -/
theorem schemeTraceVectorBundleDualityMorphism_eq_evaluation {S C : Scheme.{0}} (f : C ⟶ S)
    (V ω : C.Modules)
    (tr : R[f].obj ((single[C, -1]).obj ω) ⟶ derivedStructureSheaf S) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
    letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
    schemeTraceVectorBundleDualityMorphism f V ω tr =
      traceDualityMorphism (Scheme.Modules.derivedAdjunction f)
        ((β_ ((ihom ((single[C, 0]).obj V)).obj (𝟙_ (DerivedCategory C.Modules)) ⊗
            (single[C, -1]).obj ω) ((single[C, 0]).obj V)).hom ≫
          (α_ ((single[C, 0]).obj V)
            ((ihom ((single[C, 0]).obj V)).obj (𝟙_ (DerivedCategory C.Modules)))
            ((single[C, -1]).obj ω)).inv ≫
          ((ihom.ev ((single[C, 0]).obj V)).app (𝟙_ (DerivedCategory C.Modules))) ▷
            (single[C, -1]).obj ω ≫ (λ_ ((single[C, -1]).obj ω)).hom) tr :=
  schemeTraceVectorBundleDualityMorphism_eq_traceDualityMorphism f V ω tr

end HodgeAtoms
