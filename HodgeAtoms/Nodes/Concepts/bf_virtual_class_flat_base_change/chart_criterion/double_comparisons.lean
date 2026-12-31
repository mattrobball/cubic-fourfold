module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison
public import Mathlib.Algebra.Homology.Double
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_chart_transport
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
  (R : Sheaf J CommRingCat.{1}) (T : Sheaf K CommRingCat.{1})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (restrictionEt : modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
  (restrictionFl : modulePullback T (T.over V) rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)

set_option backward.isDefEq.respectTransparency false in
/-- Both the comparison on the negative term and the comparison of signed
duals on the slice are invertible for a two-term complex of vector bundles. -/
theorem chartDualComparisons_double_isIso
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ X : Over U, HasWeakSheafify ((J.over U).over X) AddCommGrpCat.{1}]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasPullbacks C] [(modulePullback (R.over U) (T.over V) vSlice).Additive]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    {Y Z : SheafOfModules.{1} (ringCatSheaf R)} (d : Y ⟶ Z)
    (hY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Y)
    (hZ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Z) :
    let P := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) U
    IsIso (chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X (-1))) ∧
      IsIso (pullbackCochainDualComparison (R.over U) (T.over V) vSlice
        ((res.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) := by
  intro P res
  have hf : ∀ i, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X i) := by
    intro i hi hi'
    rcases (show i = -1 ∨ i = 0 by omega) with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso
        (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).symm hY
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso
        (doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)).symm hZ
  have hr : ∀ i, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over U)) (res.obj (P.X i)) :=
    fun i hi hi' => (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over U))).prop_of_iso
      (restrictionEt.app _) (modulePullback_isFiniteLocallyFree rEt _ (hf i hi hi'))
  constructor
  · refine chartDualComparison_isIso_of U V R T v rEt rFl vSlice square restrictionEt restrictionFl _ ?_ ?_
    · let _ := modulePullbackMonoidal R (R.over U) rEt
      let X := P.X (-1)
      have : IsIso (TauCeti.dualTensorIhom X) :=
        isIso_dualTensorIhom_of_isFiniteLocallyFree R X (hf _ le_rfl (by decide))
      let _ : ExactPairing ((ihom X).obj (𝟙_ _)) X := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := X)
      exact monoidalInternalDualComparison_isIso (modulePullback R (R.over U) rEt) X ((ihom X).obj (𝟙_ _))
    · let _ := modulePullbackMonoidal (R.over U) (T.over V) vSlice
      let X : SheafOfModules.{1} (ringCatSheaf (R.over U)) := res.obj (P.X (-1))
      have : IsIso (TauCeti.dualTensorIhom X) :=
        isIso_dualTensorIhom_of_isFiniteLocallyFree (R.over U) X (hr _ le_rfl (by decide))
      let _ : ExactPairing ((ihom X).obj (𝟙_ _)) X := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := X)
      exact monoidalInternalDualComparison_isIso (modulePullback (R.over U) (T.over V) vSlice) X
        ((ihom X).obj (𝟙_ _))
  · refine pullbackCochainDualComparison_isIso (R.over U) (T.over V) vSlice _ (-1) 0 ?_ hr
    intro i hi
    exact res.map_isZero (isZero_double_X d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) i
      (by omega) (by omega))

end HodgeAtoms.Stack
