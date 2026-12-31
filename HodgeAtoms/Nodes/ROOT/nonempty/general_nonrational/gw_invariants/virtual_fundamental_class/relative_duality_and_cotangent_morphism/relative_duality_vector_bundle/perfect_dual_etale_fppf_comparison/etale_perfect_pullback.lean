module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_affine_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The total left derived module pullback of an étale-locally perfect
quasi-coherent complex is represented by an étale-locally perfect complex. -/
@[blueprint "etale_perfect_pullback"]
theorem etalePerfectPullback
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (P : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory) :
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
    letI := derivedSheafLocallySmall (ringCatSheaf RX)
    letI : HasDerivedCategory.{u + 1} AX :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
    let RY := structureSheafCommRing Y.toSchPseudofunctor
    let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
    letI := derivedSheafLocallySmall (ringCatSheaf RY)
    letI : HasDerivedCategory.{u + 1} AY :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
    let eX := etaleDerivedModuleEquivalence X hX
    let eY := etaleDerivedModuleEquivalence Y hY
    let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P.obj.obj))
    ∃ hE : qcDerivedSubcategory Y.toSchPseudofunctor E,
      etaleLocallyPerfect Y.toSchPseudofunctor ⟨E, hE⟩ := by
  classical
  obtain ⟨I, U, hU, hLocal⟩ := P.property
  obtain ⟨J, V, hVcover, hCharts⟩ :=
    etalePerfectPullbackAffineCover g hX hY I U hU
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
  letI := derivedSheafLocallySmall (ringCatSheaf RX)
  letI : HasDerivedCategory.{u + 1} AX :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
  letI := derivedSheafLocallySmall (ringCatSheaf RY)
  letI : HasDerivedCategory.{u + 1} AY :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
  let eX := etaleDerivedModuleEquivalence X hX
  let eY := etaleDerivedModuleEquivalence Y hY
  let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P.obj.obj))
  have hE : qcDerivedSubcategory Y.toSchPseudofunctor E :=
    etalePerfectPullbackQc g hX hY P
  refine ⟨hE, ?_⟩
  change etaleLocallyPerfect Y.toSchPseudofunctor ⟨E, hE⟩
  change ∃ (J : Type (u + 2)) (V : J → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
    (etaleTopology Y.toSchPseudofunctor).CoversTop V ∧
    ∀ j, IsAffineEtaleObject (V j) ∧
      ∃ (a b : ℤ)
        (G : CochainComplex
          (SheafOfModules.{u + 1} ((structureSheaf Y.toSchPseudofunctor).over (V j))) ℤ),
        (∀ n : ℤ, (n < a ∨ b < n) → IsZero (G.X n)) ∧
        (∀ n : ℤ, a ≤ n → n ≤ b →
          SheafOfModules.isFiniteLocallyFree
            ((structureSheaf Y.toSchPseudofunctor).over (V j)) (G.X n)) ∧
        Nonempty ((Localization.lift
          (((SheafOfModules.overFunctor.{u + 1} (structureSheaf Y.toSchPseudofunctor) (V j)).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
          (sliceRestriction_inverts_quasiIso Y.toSchPseudofunctor (V j)) DerivedCategory.Q).obj E ≅
            DerivedCategory.Q.obj G)
  refine ⟨J, V, hVcover, ?_⟩
  intro j
  obtain ⟨hV, hLift⟩ := hCharts j
  obtain ⟨i, hs⟩ := hLift
  obtain ⟨hUaff, a, b, F, hFzero, hFfree, hFmodel⟩ := hLocal i
  obtain ⟨s⟩ := hs
  obtain ⟨a', b', G, hGzero, hGfree, hGmodel⟩ :=
    etalePerfectPullbackChartModel g hX hY P.obj.obj (U i) hUaff a b F
      hFzero hFfree hFmodel (V j) hV s
  exact ⟨hV, a', b', G, hGzero, hGfree, hGmodel⟩

end HodgeAtoms.Stack
