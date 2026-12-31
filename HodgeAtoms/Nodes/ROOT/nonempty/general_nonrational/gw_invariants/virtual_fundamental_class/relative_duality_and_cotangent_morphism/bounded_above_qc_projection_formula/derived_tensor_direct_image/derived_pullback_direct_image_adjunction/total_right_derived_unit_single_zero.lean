module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.Algebra.Homology.QuasiIsoSingleLeftExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- If the derived direct image of a degree-zero single complex is concentrated in
degree zero, then the canonical comparison from the termwise direct image is invertible. -/
theorem isIso_totalRightDerivedUnit_single_zero
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (N : SheafOfModules.{w} (ringCatSheaf S)) :
    letI := _root_.Child1 φ
    (∀ q : ℤ, q ≠ 0 → Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj N)))) →
    let ModR := SheafOfModules.{w} (ringCatSheaf R)
    let ModS := SheafOfModules.{w} (ringCatSheaf S)
    let Gc := Functor.mapHomologicalComplex (moduleDirectImage φ) (ComplexShape.up ℤ)
    let QR := DerivedCategory.Q (C := ModR)
    let QS := DerivedCategory.Q (C := ModS)
    let WS := HomologicalComplex.quasiIso ModS (ComplexShape.up ℤ)
    let hReplace : ∀ X : CochainComplex ModS ℤ,
        ∃ (I : CochainComplex ModS ℤ) (i : X ⟶ I), QuasiIso i ∧ I.IsKInjective :=
      fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
    letI : (Gc ⋙ QR).HasRightDerivedFunctor WS :=
      (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
    let β : Gc ⋙ QR ⟶ QS ⋙ unboundedTotalDirectImage φ := (Gc ⋙ QR).totalRightDerivedUnit QS WS
    IsIso (β.app ((HomologicalComplex.single ModS (ComplexShape.up ℤ) 0).obj N)) := by
  intro hv
  let _ := _root_.Child1 φ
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
  rw [DerivedCategory.isIso_iff]
  intro q
  by_cases hq : q = 0
  · subst hq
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
  · have hZsrc : Limits.IsZero
        ((DerivedCategory.homologyFunctor ModR q).obj (QR.obj (Gc.obj X0))) := by
      refine Limits.IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors ModR q).app (Gc.obj X0))
      have hX : Limits.IsZero ((Gc.obj X0).X q) := by
        change Limits.IsZero ((moduleDirectImage φ).obj (X0.X q))
        exact (moduleDirectImage φ).map_isZero
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ hq)
      exact ShortComplex.isZero_homology_of_isZero_X₂ _ hX
    have hZtgt : Limits.IsZero
        ((DerivedCategory.homologyFunctor ModR q).obj
          ((unboundedTotalDirectImage φ).obj (QS.obj X0))) := hv q hq
    exact ⟨⟨0, hZsrc.eq_of_src _ _, hZtgt.eq_of_src _ _⟩⟩

end CategoryTheory.Sheaf
