module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.inverse_point_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

/-!
# The comparison of duals on a chart, on sections
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify (J.over U) AddCommGrpCat.{u + 1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify (K.over V) AddCommGrpCat.{u + 1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (restrictionEt : modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
  (restrictionFl : modulePullback T (T.over V) rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)
  (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) U)
  (eFl : rFl.geometric.L ≅ K.overPullback (Type (u + 1)) V)

/-- The pullback of a section `m` of a module at `p`, restricted to the chart, is sent around the square of
the slices to the pullback at `q` of the pullback of `m` to the slice at the point of the identity. -/
private theorem chart_square_pointValue (hFl : isNormalizedSliceRestriction T V rFl eFl restrictionFl)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R)) {B : Over U} {W : Over V}
    (p : (v.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left))).obj.obj
      (op W.left))
    (q : (vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.obj
      (op W))
    (hpq : ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl p q) (m : N.val.obj (op B.left)) :
    ((modulePullbackCompIso rEt vSlice).hom.app N).val.app (op W)
        (((modulePullbackTwoIso.{u + 1} square).inv.app N).val.app (op W)
          (((modulePullbackCompIso v rFl).inv.app N).val.app (op W)
            ((restrictionFl.inv.app ((modulePullback R T v).obj N)).val.app (op W)
              (modulePullbackPointValue v N p m)))) =
      modulePullbackPointValue vSlice ((modulePullback R (R.over U) rEt).obj N) q
        (modulePullbackPointValue rEt N (sliceIdentityPoint R U rEt eEt B) m) := by
  have h1 := isNormalizedSliceRestriction_inv_app T V rFl eFl restrictionFl hFl ((modulePullback R T v).obj N)
    W (modulePullbackPointValue v N p m)
  have h2 := sheafOfModules_iso_inv_app ((modulePullbackCompIso v rFl).app N)
    (modulePullbackPointValue_compIso v rFl N p (sliceIdentityPoint T V rFl eFl W) m)
  have h3 := sheafOfModules_iso_inv_app ((modulePullbackTwoIso.{u + 1} square).app N)
    ((modulePullbackPointValue_twoIso square N _ m).trans
      (congrArg (fun z => modulePullbackPointValue (v.comp rFl) N z m)
        ((chartPointsMatch_iff U V R T v rEt rFl vSlice square eEt eFl p q).1 hpq)))
  have h4 := modulePullbackPointValue_compIso rEt vSlice N (sliceIdentityPoint R U rEt eEt B) q m
  refine Eq.trans (congrArg (fun z => ((modulePullbackCompIso rEt vSlice).hom.app N).val.app (op W) z) ?_) h4
  refine Eq.trans (congrArg (fun z => ((modulePullbackTwoIso.{u + 1} square).inv.app N).val.app (op W) z) ?_)
    h3
  exact (congrArg (fun z => ((modulePullbackCompIso v rFl).inv.app N).val.app (op W) z) h1).trans h2

/-- The comparison of duals on a chart sends the pullback of a section `x` of the dual of `N` at `p` to a dual
section, whose value at the pullback at `q` of a section `s` of `N` is the pullback at `q` of the value of `x`
at `s`, when `p` and `q` match. -/
theorem evaluateSheafDualSection_chartDualComparison
    (hEt : isNormalizedSliceRestriction R U rEt eEt restrictionEt)
    (hFl : isNormalizedSliceRestriction T V rFl eFl restrictionFl)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R)) {B : Over U} {W : Over V}
    (p : (v.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left))).obj.obj
      (op W.left))
    (q : (vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.obj
      (op W))
    (hpq : ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl p q) (s : N.val.obj (op B.left))
    (x : (SheafOfModules.dual N).val.obj (op B.left)) :
    evaluateSheafDualSection (T.over V) ((modulePullback (R.over U) (T.over V) vSlice).obj
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj N)) W
        (modulePullbackPointValue vSlice ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj N) q s)
        ((chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl N).val.app (op W)
          (modulePullbackPointValue v (SheafOfModules.dual N) p x)) =
      cotangentPulledBackRingSections vSlice.geometric vSlice.structureMap q
        (evaluateSheafDualSection R N B.left s x) := by
  let _ : (modulePullback R (R.over U) rEt).Monoidal := modulePullbackMonoidal R (R.over U) rEt
  let _ : (modulePullback (R.over U) (T.over V) vSlice).Monoidal :=
    modulePullbackMonoidal (R.over U) (T.over V) vSlice
  let i := sliceIdentityPoint R U rEt eEt B
  let y := modulePullbackPointValue rEt (SheafOfModules.dual N) i x
  let κ := monoidalInternalDualComparison (modulePullback R (R.over U) rEt) N
  let NU : SheafOfModules.{u + 1} (ringCatSheaf (R.over U)) :=
    (SheafOfModules.overFunctor (ringCatSheaf R) U).obj N
  let ρ : NU ⟶ (modulePullback R (R.over U) rEt).obj N := restrictionEt.inv.app N
  let z : (SheafOfModules.dual NU).val.obj (op B) :=
    ((pre ρ).app (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))))).val.app (op B)
      (κ.val.app (op B) y)
  have h1 := chart_square_pointValue U V R T v rEt rFl vSlice square restrictionFl eEt eFl hFl
    (SheafOfModules.dual N) p q hpq x
  have h2 : (chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl N).val.app (op W)
        (modulePullbackPointValue v (SheafOfModules.dual N) p x) =
      (monoidalInternalDualComparison (modulePullback (R.over U) (T.over V) vSlice) NU).val.app (op W)
        (modulePullbackPointValue vSlice (SheafOfModules.dual NU) q z) := by
    rw [chartDualComparison_eq]
    refine congrArg (fun t => (monoidalInternalDualComparison
      (modulePullback (R.over U) (T.over V) vSlice) NU).val.app (op W) t) ?_
    refine (congrArg (fun t => ((modulePullback (R.over U) (T.over V) vSlice).map
      (κ ≫ (pre ρ).app (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U)))))).val.app (op W) t) h1).trans ?_
    exact modulePullbackPointValue_naturality vSlice
      (κ ≫ (pre ρ).app (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))))) q y
  refine (congrArg (evaluateSheafDualSection (T.over V) ((modulePullback (R.over U) (T.over V) vSlice).obj NU) W
    (modulePullbackPointValue vSlice NU q s)) h2).trans ?_
  refine (evaluateSheafDualSection_pointValue vSlice NU q s z).trans ?_
  refine congrArg (cotangentPulledBackRingSections vSlice.geometric vSlice.structureMap q) ?_
  refine (evaluateSheafDualSection_pre ρ s (κ.val.app (op B) y)).trans ?_
  have h3 := isNormalizedSliceRestriction_inv_app R U rEt eEt restrictionEt hEt N B s
  refine (congrArg (fun t => evaluateSheafDualSection (R.over U) ((modulePullback R (R.over U) rEt).obj N) B t
    (κ.val.app (op B) y)) h3).trans ?_
  refine (evaluateSheafDualSection_pointValue rEt N i s x).trans ?_
  exact pulledBackRingSections_sliceIdentityPoint R U rEt eEt restrictionEt hEt B
    (evaluateSheafDualSection R N B.left s x)

end HodgeAtoms.Stack
