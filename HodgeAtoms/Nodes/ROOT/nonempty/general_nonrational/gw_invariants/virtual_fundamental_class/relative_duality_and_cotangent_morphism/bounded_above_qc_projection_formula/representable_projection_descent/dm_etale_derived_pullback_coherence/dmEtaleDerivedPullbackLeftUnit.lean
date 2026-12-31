module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_left_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_right_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Left-unit coherence for small etale derived pullback: the comparison induced by
the left unitor of a stack morphism is the composition comparison for the morphism
followed by the identity morphism, whiskered by the identity comparison, followed
by the right unitor of functor composition. -/
@[blueprint "HodgeAtoms.Stack.dmEtaleDerivedPullbackLeftUnit"]
theorem dmEtaleDerivedPullbackLeftUnit
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))] :
    dmEtaleDerivedTwoMorphism hX hY
        (Bicategory.leftUnitor (a := Y.toSchPseudofunctor) (b := X.toSchPseudofunctor) f) =
      dmDerivedPullbackCompIso f (𝟙 Y.toSchPseudofunctor) hX hY hY ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback f hX hY)
          (dmDerivedPullbackIdentityIso Y hY) ≪≫
        Functor.rightUnitor _ := by
  haveI : ∀ φ : CategoryTheory.Sheaf.RingedToposMorphism
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor),
      (CategoryTheory.Sheaf.modulePullback _ _ φ).Additive :=
    fun φ => (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  haveI : ∀ φ : CategoryTheory.Sheaf.RingedToposMorphism
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor),
      Functor.HasLeftDerivedFunctor
        ((CategoryTheory.Sheaf.modulePullback _ _ φ).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ =>
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose_spec.2
  haveI : ∀ φ : CategoryTheory.Sheaf.RingedToposMorphism
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor),
      (CategoryTheory.Sheaf.modulePullback _ _ φ).Additive :=
    fun φ => (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  haveI : ∀ φ : CategoryTheory.Sheaf.RingedToposMorphism
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor),
      Functor.HasLeftDerivedFunctor
        ((CategoryTheory.Sheaf.modulePullback _ _ φ).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ =>
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose_spec.2
  haveI : ∀ φ : CategoryTheory.Sheaf.RingedToposMorphism
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor),
      (CategoryTheory.Sheaf.modulePullback _ _ φ).Additive :=
    fun φ => (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  haveI : ∀ φ : CategoryTheory.Sheaf.RingedToposMorphism
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor),
      Functor.HasLeftDerivedFunctor
        ((CategoryTheory.Sheaf.modulePullback _ _ φ).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ =>
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose_spec.2
  obtain ⟨c, hc_alpha, hc_eq⟩ := etaleRingedTopos_leftUnit hX hY f
  have htwo := dmEtaleDerivedTwoMorphism_eq hX hY
    (Bicategory.leftUnitor (a := Y.toSchPseudofunctor) (b := X.toSchPseudofunctor) f)
  have hcomp := dmDerivedPullbackCompIso_eq f (𝟙 Y.toSchPseudofunctor) hX hY hY
  have hid := dmDerivedPullbackIdentityIso_eq hY
  have hnat : CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1} c ≪≫
        CategoryTheory.Sheaf.totalPullbackCompositionComparison.{u + 1}
          (inducedEtaleRingedToposMorphism f hX hY)
          (CategoryTheory.Sheaf.RingedToposMorphism.id
            (structureSheafCommRing Y.toSchPseudofunctor)) =
      CategoryTheory.Sheaf.totalPullbackCompositionComparison.{u + 1}
          (inducedEtaleRingedToposMorphism f hX hY)
          (inducedEtaleRingedToposMorphism (𝟙 Y.toSchPseudofunctor) hY hY) ≪≫
        Functor.isoWhiskerLeft _
          (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
            (etaleRingedToposIdentityIso Y hY)) :=
    CategoryTheory.Sheaf.totalPullbackCompositionComparison_right_naturality
      (inducedEtaleRingedToposMorphism f hX hY) (etaleRingedToposIdentityIso Y hY) c hc_alpha
  have hunit : CategoryTheory.Sheaf.totalPullbackCompositionComparison.{u + 1}
          (inducedEtaleRingedToposMorphism f hX hY)
          (CategoryTheory.Sheaf.RingedToposMorphism.id
            (structureSheafCommRing Y.toSchPseudofunctor)) ≪≫
        Functor.isoWhiskerLeft _
          (CategoryTheory.Sheaf.totalPullbackIdentityComparison.{u + 1}
            (structureSheafCommRing Y.toSchPseudofunctor)) ≪≫
        Functor.rightUnitor _ =
      CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
        (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
          (inducedEtaleRingedToposMorphism f hX hY)) := by
    have htwo_coh : CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
          (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
            (inducedEtaleRingedToposMorphism f hX hY)) =
        Classical.choose
          (((CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.2).choose_spec).choose_spec)
          (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
            (inducedEtaleRingedToposMorphism f hX hY)) :=
      CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_eq_coherence
        (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
          (inducedEtaleRingedToposMorphism f hX hY))
    rw [htwo_coh]
    exact ((((CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.2).choose_spec).choose_spec).choose_spec.2.2.2.2
      (inducedEtaleRingedToposMorphism f hX hY)).2
  have htrans : CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
        (etaleRingedToposTwoCellIso hX hY
          (Bicategory.leftUnitor (a := Y.toSchPseudofunctor)
            (b := X.toSchPseudofunctor) f)) =
      CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
          (etaleRingedToposCompositionIso f (𝟙 Y.toSchPseudofunctor) hX hY hY) ≪≫
        CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1} c ≪≫
        CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
          (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
            (inducedEtaleRingedToposMorphism f hX hY)) := by
    have ht1 : CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
          ((etaleRingedToposCompositionIso f (𝟙 Y.toSchPseudofunctor) hX hY hY).trans
            (c.trans (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
              (inducedEtaleRingedToposMorphism f hX hY)))) =
        CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
            (etaleRingedToposCompositionIso f (𝟙 Y.toSchPseudofunctor) hX hY hY) ≪≫
          CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
            (c.trans (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
              (inducedEtaleRingedToposMorphism f hX hY))) :=
      CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_trans
        (etaleRingedToposCompositionIso f (𝟙 Y.toSchPseudofunctor) hX hY hY)
        (c.trans (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
          (inducedEtaleRingedToposMorphism f hX hY)))
    have ht2 : CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
          (c.trans (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
            (inducedEtaleRingedToposMorphism f hX hY))) =
        CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1} c ≪≫
          CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
            (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
              (inducedEtaleRingedToposMorphism f hX hY)) :=
      CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_trans c
        (CategoryTheory.Sheaf.RingedToposMorphism.rightUnitor
          (inducedEtaleRingedToposMorphism f hX hY))
    rw [hc_eq, ht1, ht2]
  refine Eq.trans htwo ?_
  refine Eq.trans htrans ?_
  rw [← hunit, hcomp, hid]
  rw [← Iso.trans_assoc
    (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1} c)
    (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{u + 1}
      (inducedEtaleRingedToposMorphism f hX hY)
      (CategoryTheory.Sheaf.RingedToposMorphism.id
        (structureSheafCommRing Y.toSchPseudofunctor))) _]
  rw [hnat]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc
    (Functor.isoWhiskerLeft _
      (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
        (etaleRingedToposIdentityIso Y hY)))
    (Functor.isoWhiskerLeft _
      (CategoryTheory.Sheaf.totalPullbackIdentityComparison.{u + 1}
        (structureSheafCommRing Y.toSchPseudofunctor)))
    (Functor.rightUnitor _),
    ← Functor.isoWhiskerLeft_trans]
  exact (Iso.trans_assoc _ _ _).symm

end HodgeAtoms.Stack
