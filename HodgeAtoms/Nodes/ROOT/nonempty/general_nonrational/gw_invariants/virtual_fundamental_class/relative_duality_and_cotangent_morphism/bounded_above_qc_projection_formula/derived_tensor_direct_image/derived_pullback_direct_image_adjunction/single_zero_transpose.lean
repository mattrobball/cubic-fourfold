module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.total_right_derived_unit_single_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_negative

/-!
# The derived direct image of a module without higher direct images

If the higher direct images of a module `N` vanish, its derived direct image is its direct image
in degree zero, and transposing maps between modules in degree zero is transposing maps of modules.
-/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Let `φ` be a morphism of small ringed topoi and `N` a module on the source whose derived direct
image has no cohomology in positive degrees. The derived direct image of `N` in degree zero is
isomorphic to `φ_* N` in degree zero, so that for every map `k : φ^* M ⟶ N` the transpose of the
composite `Lφ^* (M[0]) ⟶ (φ^* M)[0] ⟶ N[0]` corresponds to the transpose `M ⟶ φ_* N` of `k`. -/
@[blueprint "derived_direct_image_degree_zero_transpose"]
theorem exists_directImage_single_iso (φ : RingedToposMorphism R S)
    [(moduleDirectImage φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (N : SheafOfModules.{w} (ringCatSheaf S))
    (hv : ∀ q : ℤ, 0 < q → Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj N)))) :
    ∃ e : (unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj N) ≅
        (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj
          ((moduleDirectImage φ).obj N),
      ∀ (M : SheafOfModules.{w} (ringCatSheaf R)) (k : (modulePullback R S φ).obj M ⟶ N),
        (derivedPullbackDirectImageAdjunction R S φ).derivedAdj.homEquiv _ _
            (HodgeAtoms.Stack.ringedToposSinglePullbackComparison φ 0 M ≫
              (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).map k) ≫
            e.hom =
          (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).map
            ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k) := by
  letI hF : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let hReplace : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ,
      ∃ (I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) (i : X ⟶ I),
        QuasiIso i ∧ I.IsKInjective :=
    fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
  letI hR : (Functor.mapHomologicalComplex (moduleDirectImage φ) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).HasRightDerivedFunctor (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
  let β : Functor.mapHomologicalComplex (moduleDirectImage φ) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ unboundedTotalDirectImage φ :=
    (Functor.mapHomologicalComplex (moduleDirectImage φ) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  have hv' : ∀ q : ℤ, q ≠ 0 → Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj N))) :=
    fun q hq => (lt_or_gt_of_ne hq).elim
      (fun h => HodgeAtoms.Stack.relativeCechDescentModuleHigherVanishingNegative φ N q h) (hv q)
  have hβ : IsIso (β.app ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) :=
    isIso_totalRightDerivedUnit_single_zero φ N hv'
  haveI := HodgeAtoms.isIso_derivedSingleDirectImageComparison (moduleDirectImage φ)
    (unboundedTotalDirectImage φ) β N hβ
  refine ⟨(asIso (HodgeAtoms.derivedSingleDirectImageComparison (moduleDirectImage φ)
    (unboundedTotalDirectImage φ) β N)).symm, fun M k => ?_⟩
  rw [Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, derivedPullbackDirectImageAdjunction_derivedAdj]
  exact HodgeAtoms.homEquiv_derivedSingleCochainComparison (modulePullbackDirectImageAdjunction R S φ)
    (ringedToposDerivedAdjunction R S φ (modulePullbackDirectImageAdjunction R S φ))
    (ringedToposPullbackCochainComparison R S φ) β
    (ringedToposDerivedAdjunction_squares R S φ (modulePullbackDirectImageAdjunction R S φ)).1 k

end CategoryTheory.Sheaf
