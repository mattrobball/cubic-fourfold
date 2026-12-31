module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import StacksFrontier.CategoryTheory.Functor.NatIsoMonoEpi

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For one representable étale chart `v`, the ordinary module pullback along the induced
étale ringed-topos morphism is exact, and the derived pullback commutes with homology
naturally. -/
theorem etaleChartHomologyPullback
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {V : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack V) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hV : IsDeligneMumford (schemeStack V))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))] :
    PreservesFiniteLimits
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism v hX hV)) ∧
    PreservesFiniteColimits
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism v hX hV)) ∧
    ∀ n : ℤ, Nonempty
      (dmStackDerivedPullback v hX hV ⋙ DerivedCategory.homologyFunctor _ n ≅
        DerivedCategory.homologyFunctor _ n ⋙
          Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism v hX hV)) := by
  have hRepFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) v := by
    refine ⟨hv.1, hv.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hv.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  set η := inducedEtaleRingedToposMorphism v hX hV with hη
  -- Reproduce the `letI`s of `modulePullback` so the unfolding synthesises.
  let α := (sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map η.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology (schemeStack V).toSchPseudofunctor)).inv.app
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  have hFlat := HodgeAtoms.Stack.representableFlat_induces_ringedToposFlat v hX hV hRepFlat
  have hExact := (Sheaf.modulePullback_preserves_flat _ _ η).2 hFlat
  letI : PreservesFiniteLimits (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η) := hExact.1
  letI : PreservesFiniteColimits (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η) := hExact.2
  letI : (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η).Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ η)
  letI : Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        (ComplexShape.up ℤ)) :=
    (Classical.choose_spec (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ η)).2
  refine ⟨inferInstance, inferInstance, fun n => ⟨?_⟩⟩
  haveI : IsIso (Functor.leftDerivedLift
      (Functor.totalLeftDerived
        ((Sheaf.modulePullback
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          (ComplexShape.up ℤ)))
      (Functor.totalLeftDerivedCounit _ _ _)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        (ComplexShape.up ℤ))
      (Sheaf.modulePullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η).mapDerivedCategory
      (Sheaf.modulePullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η).mapDerivedCategoryFactorsh.hom) :=
    (Sheaf.ringedToposTotalLeftPullback_structures _ _ η).2.2.choose
  exact Functor.isoWhiskerRight
      (asIso (Functor.leftDerivedLift
        (Functor.totalLeftDerived
          ((Sheaf.modulePullback
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh
          (HomotopyCategory.quasiIso
            (SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
            (ComplexShape.up ℤ)))
        (Functor.totalLeftDerivedCounit _ _ _)
        (HomotopyCategory.quasiIso
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          (ComplexShape.up ℤ))
        (Sheaf.modulePullback
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η).mapDerivedCategory
        (Sheaf.modulePullback
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
          η).mapDerivedCategoryFactorsh.hom)).symm
      (DerivedCategory.homologyFunctor _ n) ≪≫
    (HodgeAtoms.Stack.homology_mapDerivedCategory
      (Sheaf.modulePullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor) η) n).choose

set_option backward.isDefEq.respectTransparency false in
/-- For a jointly surjective family of representable étale charts of a Deligne-Mumford
stack `X`, isomorphism on degree-zero homology and epimorphism on degree-minus-one
homology of a morphism `ψ` in the derived category of sheaves of modules on `X` are
detected on the derived chart pullbacks of `ψ`. No quasi-coherence or truncation
hypothesis on `ψ` is needed. -/
theorem etaleChartFamily_homologyBackward
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {ι : Type u} (Ui : ι → Scheme.{u})
    (u : ∀ i, StackInGroupoids.Hom (schemeStack (Ui i)) X)
    (huEt : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (u i))
    (joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ i, ∃ sp : SpaceRep (u i) t, ∃ y : Points sp.space,
        Points.map sp.toBase y = schemePoint T x)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (E F : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (ψ : E ⟶ F)
    (hψ : ∀ i [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)))],
      IsIso ((DerivedCategory.homologyFunctor _ 0).map
        ((dmStackDerivedPullback (u i) hX
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Ui i)))).map ψ)) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map
        ((dmStackDerivedPullback (u i) hX
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Ui i)))).map ψ))) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map ψ) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map ψ) := by
  have hVi : ∀ i, IsDeligneMumford (schemeStack (Ui i)) :=
    fun i => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Ui i))
  have hlimAll : ∀ i, PreservesFiniteLimits
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))) := by
    intro i
    letI := derivedSheafLocallySmall
      (ringCatSheaf (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor))
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    exact (etaleChartHomologyPullback hX (u i) (huEt i) (hVi i)).1
  have hcolimAll : ∀ i, PreservesFiniteColimits
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))) := by
    intro i
    letI := derivedSheafLocallySmall
      (ringCatSheaf (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor))
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    exact (etaleChartHomologyPullback hX (u i) (huEt i) (hVi i)).2.1
  have key : ∀ i, IsIso ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))).map
        ((DerivedCategory.homologyFunctor _ 0).map ψ)) ∧
      Epi ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))).map
        ((DerivedCategory.homologyFunctor _ (-1)).map ψ)) := by
    intro i
    letI := derivedSheafLocallySmall
      (ringCatSheaf (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor))
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    obtain ⟨_hlim, _hcolim, hiso⟩ := etaleChartHomologyPullback hX (u i) (huEt i) (hVi i)
    obtain ⟨e0⟩ := hiso 0
    obtain ⟨em1⟩ := hiso (-1)
    obtain ⟨h0i, hm1i⟩ := hψ i
    exact ⟨(NatIso.isIso_map_iff e0 ψ).mp h0i,
      (Stacks.CategoryTheory.NatIso.epi_map_iff em1 ψ).mp hm1i⟩
  haveI : ∀ i, PreservesFiniteLimits
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))) := hlimAll
  haveI : ∀ i, PreservesFiniteColimits
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))) := hcolimAll
  have hrefl := jointEtaleCharts_jointlyReflectIsomorphisms hX Ui u huEt joint hVi
  haveI : ∀ i, IsIso ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))).map
        ((DerivedCategory.homologyFunctor _ 0).map ψ)) := fun i => (key i).1
  haveI : ∀ i, Epi ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))).map
        ((DerivedCategory.homologyFunctor _ (-1)).map ψ)) := fun i => (key i).2
  haveI : ∀ i, PreservesColimit (Limits.span ((DerivedCategory.homologyFunctor _ (-1)).map ψ)
        ((DerivedCategory.homologyFunctor _ (-1)).map ψ))
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Ui i)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (u i) hX (hVi i))) := by
    intro i
    haveI := hcolimAll i
    infer_instance
  exact ⟨hrefl.isIso _, hrefl.epi _⟩

end HodgeAtoms
