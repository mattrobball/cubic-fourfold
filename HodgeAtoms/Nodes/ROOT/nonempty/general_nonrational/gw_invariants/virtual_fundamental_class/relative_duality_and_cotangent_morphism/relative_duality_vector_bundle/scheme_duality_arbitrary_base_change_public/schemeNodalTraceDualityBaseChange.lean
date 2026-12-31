module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeNodalCoefficientBaseChangeShifted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceDualityBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.schemeNodalTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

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


local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

local notation "τ[" f "]" => @Functor.commShiftIso _ _ _ _ (Stacks.Duality.derivedPushforward f) ℤ
  _ _ _ (Scheme.Modules.rightDerivedPushforward_commShift f) (1 : ℤ)

/-- Dualizing line of the underlying nodal morphism. -/
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

/-- The pullback of a finite locally free sheaf is finite locally free. -/
theorem schemePullback_isFiniteLocallyFree {C C' : Scheme.{0}} (g : C' ⟶ C) {M : C.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree C M) :
    Scheme.Modules.isFiniteLocallyFree C' ((Scheme.Modules.pullback g).obj M) := by
  have hp := ((FiniteLocallyFreeSheaf.pullback g).obj ⟨M, hM⟩).property
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
  exact hp

/-- The dual of a finite locally free sheaf is finite locally free. -/
theorem schemeDual_isFiniteLocallyFree {C : Scheme.{0}} {M : C.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree C M) :
    Scheme.Modules.isFiniteLocallyFree C (SheafOfModules.dual M) := by
  letI := hM.1
  letI := hM.2
  exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := C.sheaf) M

/-- The nodal trace-duality morphisms of a finite locally free sheaf commute with base change. -/
theorem schemeNodalTraceDuality_baseChange {S C S' C' : Scheme.{0}} (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f] (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
    [CompactSpace S'] [QuasiSeparatedSpace S']
    (hg : schemeDerivedPullbackIsStrong g) (hg' : schemeDerivedPullbackIsStrong g')
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V)
    (hV' : Scheme.Modules.isFiniteLocallyFree C' ((Scheme.Modules.pullback g').obj V))
    (hω : Scheme.Modules.isFiniteLocallyFree C ω[f]) :
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    ∀ (hω' : Scheme.Modules.isFiniteLocallyFree C' ω[f'])
      (hb : IsIso (schemeDerivedSheafBaseChange f f' g g' sq.w V)),
    schemeNodalCoefficientBaseChangeShifted sq V hV ≫
        (τ[f']).inv.app _ ≫
          R[f'].map (schemeTraceCoefficientComparison ((Scheme.Modules.pullback g').obj V) ω[f']
            hV' hω') ≫
            schemeTraceVectorBundleDualityMorphism f' ((Scheme.Modules.pullback g').obj V) ω[f']
              (schemeNodalTraceBaseChange.choose f') =
      L[g].map ((τ[f]).inv.app _ ≫
          R[f].map (schemeTraceCoefficientComparison V ω[f] hV hω) ≫
            schemeTraceVectorBundleDualityMorphism f V ω[f]
              (schemeNodalTraceBaseChange.choose f)) ≫
        schemeDualityBaseChangeRight g (schemeDerivedSheafBaseChange f f' g g' sq.w V) hb hg := by
  letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  intro hω' hb
  haveI : V.IsFinitePresentation := hV.2
  have hD := schemeDual_isFiniteLocallyFree hV
  have h1 := (schemeNodalTraceBaseChange.choose_spec.choose_spec.2.2.1 f g g' f' sq).2.2
  have h2 : ∀ (M : C.Modules) (N : C'.Modules) (β : (Scheme.Modules.pullback g').obj M ⟶ N),
      D[g', -1, M] ≫ (single[C', -1]).map β =
        α[g'].app ((CochainComplex.singleFunctor C.Modules (-1)).obj M) ≫
          DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
            (Scheme.Modules.pullback g') (ComplexShape.up ℤ) (-1)).app M).hom ≫
              (CochainComplex.singleFunctor C'.Modules (-1)).map β) := by
    intro M N β
    rw [derivedSingleCochainComparison_eq_public, Functor.map_comp, Category.assoc]
    rfl
  exact schemeTraceDuality_baseChange f f' g g' sq hg hg' V ω[f] ω[f'] _ hV hω hV' hω'
    (schemeFiniteLocallyFree_flat _ _ (schemePullback_isFiniteLocallyFree g' hD))
    (schemeFiniteLocallyFree_flat _ _ (schemePullback_isFiniteLocallyFree g' hω))
    (schemeFiniteLocallyFree_flat _ _ hD)
    (schemeFiniteLocallyFree_flat _ _ (schemeDual_isFiniteLocallyFree hV'))
    _ _ ((congrArg (fun k => _ ≫ R[f'].map k ≫ _) (h2 _ _ _)).trans h1) hb

end HodgeAtoms
