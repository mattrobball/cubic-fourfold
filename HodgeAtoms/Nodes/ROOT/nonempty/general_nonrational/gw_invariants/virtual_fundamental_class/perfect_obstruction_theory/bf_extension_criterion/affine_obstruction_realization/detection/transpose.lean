module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.transpose.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.transpose

import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.Algebra.Homology.QuasiIsoSingleLeftExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

open CategoryTheory.Sheaf
namespace HodgeAtoms.Stack

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- The derived transpose of a module evaluation is invertible on H⁰ if its
ordinary transpose is invertible. Higher direct images need not vanish. -/
theorem isIso_homology_ringedTopos_transpose (φ : RingedToposMorphism R S)
    [(moduleDirectImage φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (M : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf S))
    (k : (modulePullback R S φ).obj M ⟶ N)
    (hk : IsIso ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k)) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
      ((derivedPullbackDirectImageAdjunction R S φ).derivedAdj.homEquiv _ _
        (ringedToposSinglePullbackComparison φ 0 M ≫
          (DerivedCategory.singleFunctor _ 0).map k))) := by
  let hF : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let Gc := Functor.mapHomologicalComplex (moduleDirectImage φ) (ComplexShape.up ℤ)
  let QR := DerivedCategory.Q (C := ModR)
  let QS := DerivedCategory.Q (C := ModS)
  let WS := HomologicalComplex.quasiIso ModS (ComplexShape.up ℤ)
  let hReplace : ∀ X : CochainComplex ModS ℤ,
      ∃ (I : CochainComplex ModS ℤ) (i : X ⟶ I), QuasiIso i ∧ I.IsKInjective :=
    fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
  have _ : (Gc ⋙ QR).HasRightDerivedFunctor WS :=
    (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
  let β : Gc ⋙ QR ⟶ QS ⋙ unboundedTotalDirectImage φ := (Gc ⋙ QR).totalRightDerivedUnit QS WS
  let X0 : CochainComplex ModS ℤ := (HomologicalComplex.single ModS (ComplexShape.up ℤ) 0).obj N
  have hβ : IsIso ((DerivedCategory.homologyFunctor ModR 0).map (β.app X0)) := by
    obtain ⟨L, i, hi, hLinj, hLge⟩ :=
      CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective X0 0
    have hKinj : L.IsKInjective := CochainComplex.isKInjective_of_injective L 0
    have _ : QuasiIso i := hi
    have _ : IsIso (QS.map i) := Localization.inverts QS WS i hi
    have hβL : IsIso (β.app L) := by
      obtain ⟨_, _, _, _, _, _, hAll⟩ := kinjective_computation φ L
      exact (hAll L (𝟙 L) inferInstance hKinj).1
    have hnat : β.app X0 ≫ (unboundedTotalDirectImage φ).map (QS.map i) =
        QR.map (Gc.map i) ≫ β.app L := by
      simpa using (β.naturality i).symm
    have _ : Limits.PreservesLimitsOfSize.{0, 0} (moduleDirectImage φ) :=
      (modulePullbackDirectImageAdjunction R S φ).rightAdjoint_preservesLimits
    have hpres : Limits.PreservesFiniteLimits (moduleDirectImage φ) := inferInstance
    have hq0 : QuasiIsoAt (Gc.map i) 0 :=
      Stacks.LeftExactHomology.quasiIsoAt_zero_map_of_preservesFiniteLimits (moduleDirectImage φ) i
    have hHQ : IsIso ((DerivedCategory.homologyFunctor ModR 0).map (QR.map (Gc.map i))) := by
      have hfac := DerivedCategory.homologyFunctorFactors_hom_naturality (Gc.map i) 0
      have hHmap : IsIso (HomologicalComplex.homologyMap (Gc.map i) 0) :=
        (quasiIsoAt_iff_isIso_homologyMap (Gc.map i) 0).mp hq0
      have : IsIso ((DerivedCategory.homologyFunctor ModR 0).map (QR.map (Gc.map i)) ≫
          (DerivedCategory.homologyFunctorFactors ModR 0).hom.app (Gc.obj L)) := by
        rw [hfac]
        infer_instance
      exact IsIso.of_isIso_comp_right _
        ((DerivedCategory.homologyFunctorFactors ModR 0).hom.app (Gc.obj L))
    have hHnat := congrArg (DerivedCategory.homologyFunctor ModR 0).map hnat
    simp only [Functor.map_comp] at hHnat
    have : IsIso ((DerivedCategory.homologyFunctor ModR 0).map (β.app X0) ≫
        (DerivedCategory.homologyFunctor ModR 0).map
          ((unboundedTotalDirectImage φ).map (QS.map i))) := by
      rw [hHnat]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      ((DerivedCategory.homologyFunctor ModR 0).map
        ((unboundedTotalDirectImage φ).map (QS.map i)))
  have hcmp := isIso_homology_derivedSingleDirectImageComparison
    (moduleDirectImage φ) (unboundedTotalDirectImage φ) β N hβ
  rw [derivedPullbackDirectImageAdjunction_derivedAdj]
  have ht := HodgeAtoms.homEquiv_derivedSingleCochainComparison
    (modulePullbackDirectImageAdjunction R S φ)
    (ringedToposDerivedAdjunction R S φ (modulePullbackDirectImageAdjunction R S φ))
    (ringedToposPullbackCochainComparison R S φ) β
    (ringedToposDerivedAdjunction_squares R S φ (modulePullbackDirectImageAdjunction R S φ)).1 k
  exact (congrArg (fun z => IsIso ((DerivedCategory.homologyFunctor ModR 0).map z)) ht).mpr
    (by rw [Functor.map_comp]; infer_instance)

end HodgeAtoms.Stack
