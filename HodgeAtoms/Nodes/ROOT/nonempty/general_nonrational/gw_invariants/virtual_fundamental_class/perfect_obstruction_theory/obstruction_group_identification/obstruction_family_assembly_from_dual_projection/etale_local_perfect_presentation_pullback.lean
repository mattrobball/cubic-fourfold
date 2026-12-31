module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_affine_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The total left derived module pullback of a complex with a fixed étale-local perfect
presentation in degrees `[a, b]` again has an étale-local perfect presentation in the same
degrees `[a, b]`. -/
theorem etaleLocalPerfectPresentation_pullback
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (P : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)))
    (a b : ℤ)
    (hP : etaleLocalPerfectPresentation X.toSchPseudofunctor P a b) :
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
    let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P))
    etaleLocalPerfectPresentation Y.toSchPseudofunctor E a b := by
  classical
  rw [etaleLocalPerfectPresentation_iff] at hP
  obtain ⟨I, U, hU, hLocal⟩ := hP
  obtain ⟨J, V, hVcover, hCharts⟩ :=
    etalePerfectPullbackAffineCover g hX hY I U hU
  rw [etaleLocalPerfectPresentation_iff]
  refine ⟨J, V, hVcover, ?_⟩
  intro j
  obtain ⟨hV, i, hLift⟩ := hCharts j
  obtain ⟨hUaff, F, hFzero, hFfree, hFmodel⟩ := hLocal i
  obtain ⟨s⟩ := hLift
  obtain ⟨G, hGzero, hGfree, hGmodel⟩ :=
    etalePerfectPullbackChartModelFixed g hX hY P (U i) hUaff a b F
      hFzero hFfree hFmodel (V j) hV s
  exact ⟨hV, G, hGzero, hGfree, hGmodel⟩

end HodgeAtoms.Stack
