module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.boundary.frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.frame.exists_pre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.transpose

/-!
# Boundaries on a chart, read on sections of the dual
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

section Sections

variable {D : Type (u + 1)} [SmallCategory D] {K : GrothendieckTopology D} {T : Sheaf K CommRingCat.{u + 1}}
  [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]

/-- The value at a section `s` of the image under a map `κ` of a linear combination. -/
private theorem evaluate_map_sum {X M : SheafOfModules.{u + 1} (ringCatSheaf T)} (κ : X ⟶ SheafOfModules.dual M) {W : D}
    (s : M.val.obj (op W)) {I : Type*} [Fintype I] (e : I → (ringCatSheaf T).obj.obj (op W)) (y : I → X.val.obj (op W)) :
    evaluateSheafDualSection T M W s (κ.val.app (op W) (∑ i, e i • y i)) =
      ∑ i, e i * evaluateSheafDualSection T M W s (κ.val.app (op W) (y i)) := by
  let ev : (SheafOfModules.dual M).val.obj (op W) →+ (ringCatSheaf T).obj.obj (op W) :=
    AddMonoidHom.mk' (fun t => evaluateSheafDualSection T M W s t) fun t t' => evaluateSheafDualSection_add s t t'
  refine (congrArg ev (map_sum (κ.val.app (op W)).hom _ Finset.univ)).trans ?_
  refine (map_sum ev _ Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (congrArg ev ((κ.val.app (op W)).hom.map_smul (e i) (y i))).trans (evaluateSheafDualSection_smul _ s _)

end Sections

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


set_option backward.isDefEq.respectTransparency false in
/-- Let `N` be a module whose restriction to the chart has a frame `ι`, `π`, let `x i` be sections of the dual of `N` with the
values of `π i` on the frame, and let `β₁` be a map from the dual of `M` which, followed by the comparison of duals, is minus
the dual of the map adjoint to `g`. Then `β₁ m` is minus the sum of the products of the values of `m` at the sections
`g (s i)`, where `s i` are the sections of the frame, with the pullbacks of the sections `x i`. -/
theorem app_eq_sum_dualSections [(modulePullback (R.over U) (T.over V) vSlice).Additive]
    (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type (u + 1)) V)
    (hEt : isNormalizedSliceRestriction R U rEt eEt restrictionEt)
    (hFl : isNormalizedSliceRestriction T V rFl eFl restrictionFl)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R)) {M : SheafOfModules.{u + 1} (ringCatSheaf (T.over V))}
    (g : (show SheafOfModules.{u + 1} (ringCatSheaf (R.over U)) from
        (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).obj N) ⟶ (moduleDirectImage vSlice).obj M)
    (β₁ : (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))))).obj (op M) ⟶
      (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V).obj ((modulePullback R T v).obj
        ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op N))))
    (hβ₁ : β₁ ≫ chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl N =
      -(MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))))).map
        ((modulePullback (R.over U) (T.over V) vSlice).map g ≫
          (modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app M).op)
    (h₁ : IsIso (chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl N))
    {I : Type*} [Fintype I]
    (ι : I → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) ⟶
      (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).obj N))
    (π : I → ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).obj N ⟶
      𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))))) (h : ∑ i, π i ≫ ι i = 𝟙 _)
    {B : Over U} {W : Over V}
    (p : (v.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left))).obj.obj (op W.left))
    (q : (vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.obj (op W))
    (hpq : ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl p q)
    (x : I → (SheafOfModules.dual N).val.obj (op B.left))
    (hx : ∀ i k, evaluateSheafDualSection R N B.left
        ((ι k).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B))) (x i) =
      (π i).val.app (op B) ((ι k).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B))))
    (m : (SheafOfModules.dual M).val.obj (op W)) :
    β₁.val.app (op W) m =
      ∑ i, (-evaluateSheafDualSection (T.over V) M W (evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
            sheafCompose (K.over V) (forget AddCommGrpCat.{u + 1})).obj M)
          vSlice.geometric q ((g.val.app (op B)).hom
            ((ι i).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B))))) m) •
        (show ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V).obj ((modulePullback R T v).obj
            (SheafOfModules.dual N))).val.obj (op W) from
          modulePullbackPointValue v (SheafOfModules.dual N) p (x i)) := by
  let κ : (show SheafOfModules.{u + 1} (ringCatSheaf (T.over V)) from
      (SheafOfModules.overFunctor (ringCatSheaf T) V).obj _) ⟶ _ :=
    chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl N
  refine (module_app_bijective κ h₁ W).1 ?_
  have hneg : ∀ i, evaluateSheafDualSection (T.over V) ((modulePullback (R.over U) (T.over V) vSlice).obj
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj N)) W
          (modulePullbackPointValue vSlice ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj N) q
            ((ι i).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B)))) ((β₁ ≫ κ).val.app (op W) m) = _ :=
    fun i => (congrArg (fun k => evaluateSheafDualSection (T.over V) _ W _ (k.val.app (op W) m)) hβ₁).trans
      (evaluateSheafDualSection_neg_transpose vSlice g q _ m)
  refine evaluateSheafDualSection_ext_frame vSlice ι π h q _ _ fun k => ?_
  refine (evaluate_eq_sum_frame vSlice ι π h q _ ((β₁ ≫ κ).val.app (op W) m)).trans ?_
  refine Eq.trans ?_ (evaluate_map_sum κ _ _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg₂ (fun a b : (ringCatSheaf (T.over V)).obj.obj (op W) => a * b) (hneg i) ?_
  refine Eq.trans ?_ (evaluateSheafDualSection_chartDualComparison U V R T v rEt rFl vSlice square restrictionEt
    restrictionFl eEt eFl hEt hFl N p q hpq _ (x i)).symm
  exact congrArg (cotangentPulledBackRingSections vSlice.geometric vSlice.structureMap q) (hx i k).symm

set_option backward.isDefEq.respectTransparency false in
/-- Let `P` be a complex of modules and `z` a section of the pullback of the dual of its term in degree minus one. Then
`z`, as a section of the pullback of the dual complex in degree one, is a boundary exactly when it is the
image of a section of the pullback of the dual of the term in degree zero. -/
theorem exists_boundary_iff_section [(modulePullback R T v).Additive]
    (P : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ) (W : D)
    (z : ((modulePullback R T v).obj ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X (-1))))).val.obj (op W)) :
    (∃ a : ((((modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P))).X 0).val.obj (op W),
        ((((modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P))).d 0 1).val.app (op W) a =
        ((modulePullback R T v).map (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1 :
          ((sheafCochainDual R).obj (op P)).X 1 ≅ (MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X (-1)))).inv).val.app (op W) z) ↔
    ∃ a : ((modulePullback R T v).obj ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X 0)))).val.obj (op W),
      ((modulePullback R T v).map ((pre (P.d (-1) 0)).app
        (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R))))).val.app (op W) a = z := by
  obtain ⟨r, hr, hd⟩ := exists_pulledDual_d_zero_one R T v P
  exact exists_app_eq_iff r hr _ _ inferInstance _ hd W _

end HodgeAtoms.Stack
