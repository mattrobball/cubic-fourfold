module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_single_assoc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.iterated_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_single.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans



open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] _root_.Child1

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a module in degree `n`, precomposing with the inverse identity comparison and
the derived two-morphism comparison for a cell from the identity to `g`, then the
single pullback comparison along `g` and a module map `b`, is the single functor
applied to the ordinary identity and two-morphism comparisons followed by `b`. -/
theorem traceKernel_identity_single {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (g : StackInGroupoids.Hom X X)
    (a : Cell(X,X; Pseudofunctor.StrongTrans.id X.toSchPseudofunctor, g))
    (M N : DifferentialStackModules X) (b : dmModulePullbackObj hX hX g M ⟶ N) (n : ℤ)
    [HasDerivedCategory.{u+1} (DifferentialStackModules X)] :
    let D := DerivedCategory.singleFunctor (DifferentialStackModules X) n
    (dmDerivedPullbackIdentityIso X hX).inv.app (D.obj M) ≫
      (dmEtaleDerivedTwoMorphism hX hX a).hom.app (D.obj M) ≫
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hX) n M ≫ D.map b =
    D.map ((dmModulePullbackIdIso hX M).hom ≫ (dmModulePullbackTwoIso hX hX a M).hom ≫ b) := by
  intro D
  have h₁ := CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)
  have h₂ := CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hX)
  letI := h₁.choose
  letI := h₂.choose
  letI := h₁.choose_spec.2
  letI := h₂.choose_spec.2
  have hη : (dmDerivedPullbackIdentityIso X hX).hom.app (D.obj M) =
      ringedToposSinglePullbackComparison
        (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX) n M ≫
        D.map ((CategoryTheory.Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposIdentityIso X hX) ≪≫
          CategoryTheory.Sheaf.modulePullbackIdIso.{u+1}
            (structureSheafCommRing X.toSchPseudofunctor)).hom.app M) :=
    dmDerivedPullbackIdentityIso_single hX n M
  have key : (dmEtaleDerivedTwoMorphism hX hX a).hom.app (D.obj M) ≫
        ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hX) n M ≫ D.map b =
      ringedToposSinglePullbackComparison
        (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX) n M ≫
        D.map ((CategoryTheory.Sheaf.modulePullbackTwoIso.{u+1}
          (etaleRingedToposTwoCellIso hX hX a)).hom.app M ≫ b) := by
    rw [dmEtaleDerivedTwoMorphism_eq]
    exact ringedToposSinglePullbackComparison_two (etaleRingedToposTwoCellIso hX hX a) n M b
  have hmod : (CategoryTheory.Sheaf.modulePullbackTwoIso.{u+1}
        (etaleRingedToposTwoCellIso hX hX a)).hom.app M ≫ b =
      (CategoryTheory.Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposIdentityIso X hX) ≪≫
        CategoryTheory.Sheaf.modulePullbackIdIso.{u+1}
          (structureSheafCommRing X.toSchPseudofunctor)).hom.app M ≫
        (dmModulePullbackIdIso hX M).hom ≫ (dmModulePullbackTwoIso hX hX a M).hom ≫ b := by
    rw [dmModulePullbackIdIso_hom_eq, dmModulePullbackTwoIso_hom_eq, HodgeAtoms.etaleModuleTwoIso_eq,
      ← HodgeAtoms.etaleModuleIdIso_eq]
    simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have hmul : (dmDerivedPullbackIdentityIso X hX).hom.app (D.obj M) ≫
        ((dmDerivedPullbackIdentityIso X hX).inv.app (D.obj M) ≫
          (dmEtaleDerivedTwoMorphism hX hX a).hom.app (D.obj M) ≫
          ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hX) n M ≫ D.map b) =
      (dmDerivedPullbackIdentityIso X hX).hom.app (D.obj M) ≫
        D.map ((dmModulePullbackIdIso hX M).hom ≫ (dmModulePullbackTwoIso hX hX a M).hom ≫ b) := by
    calc (dmDerivedPullbackIdentityIso X hX).hom.app (D.obj M) ≫
          ((dmDerivedPullbackIdentityIso X hX).inv.app (D.obj M) ≫
            (dmEtaleDerivedTwoMorphism hX hX a).hom.app (D.obj M) ≫
            ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hX) n M ≫ D.map b)
        = (dmEtaleDerivedTwoMorphism hX hX a).hom.app (D.obj M) ≫
            ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hX) n M ≫ D.map b := by
          simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
      _ = ringedToposSinglePullbackComparison
            (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX) n M ≫
            D.map ((CategoryTheory.Sheaf.modulePullbackTwoIso.{u+1}
              (etaleRingedToposTwoCellIso hX hX a)).hom.app M ≫ b) := key
      _ = ringedToposSinglePullbackComparison
            (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX) n M ≫
            D.map ((CategoryTheory.Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposIdentityIso X hX) ≪≫
              CategoryTheory.Sheaf.modulePullbackIdIso.{u+1}
                (structureSheafCommRing X.toSchPseudofunctor)).hom.app M ≫
              (dmModulePullbackIdIso hX M).hom ≫ (dmModulePullbackTwoIso hX hX a M).hom ≫ b) := by
          rw [hmod]
      _ = ringedToposSinglePullbackComparison
            (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX) n M ≫
            D.map ((CategoryTheory.Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposIdentityIso X hX) ≪≫
              CategoryTheory.Sheaf.modulePullbackIdIso.{u+1}
                (structureSheafCommRing X.toSchPseudofunctor)).hom.app M) ≫
            D.map ((dmModulePullbackIdIso hX M).hom ≫ (dmModulePullbackTwoIso hX hX a M).hom ≫ b) := by
          simp only [Functor.map_comp]
      _ = (dmDerivedPullbackIdentityIso X hX).hom.app (D.obj M) ≫
            D.map ((dmModulePullbackIdIso hX M).hom ≫ (dmModulePullbackTwoIso hX hX a M).hom ≫ b) := by
          rw [hη, Category.assoc]
  have hcancel := congrArg (fun t => (dmDerivedPullbackIdentityIso X hX).inv.app (D.obj M) ≫ t) hmul
  simpa only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] using hcancel

end HodgeAtoms.Stack
