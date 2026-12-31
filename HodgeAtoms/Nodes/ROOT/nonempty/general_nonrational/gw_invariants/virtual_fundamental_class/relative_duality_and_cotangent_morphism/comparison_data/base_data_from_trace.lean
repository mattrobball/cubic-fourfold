module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Build the base comparison data for the universal stable-map square from the nodal trace
clause and the comparison-level target-map data. -/
noncomputable def universalCotangentMorphismDescentBaseData_of_trace
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hProper : IsProperStack (TauCeti.Stack.twoFiberProduct.fst p q))
    (hFlat : IsRepresentableWith (HoldsViaSome @Flat)
      (TauCeti.Stack.twoFiberProduct.fst p q))
    (hLFP : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation)
      (TauCeti.Stack.twoFiberProduct.fst p q))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : let π : StackInGroupoids.Hom (twoFibreProductStack p q) (stableMapDMRealization Y n β).X := TauCeti.Stack.twoFiberProduct.fst p q; hasAffineNodalSchemeCharts π)
    (hNorm : IsNormalizedSchemeTraceFamily tr)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hRepP : IsRepresentableWith (fun _ _ _ => True) p)
    (hFlatQ : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hPullback : twoFibreProductObjectwiseCartesian p q)
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hLift : ∀ F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F →
      IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hBase : ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
      let y : (TauCeti.Stack.twoFiberProduct p q).obj ⟨op T.left⟩ :=
        (eAbs.app ⟨op T.left⟩).toFunctor.obj ((iU.app ⟨op T⟩).toFunctor.obj x)
      let z : C.toSchPseudofunctor.obj ⟨op T.left⟩ :=
        ((TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T.left⟩).toFunctor.obj y
      ((h.app ⟨op T.left⟩).toFunctor.obj z).down.as = T.hom) :
    UniversalCotangentMorphismDescentBaseData Y n β p q h iU eAbs := by
  classical
  letI := degreeStableMapProperty_isClosed Y n β
  let S : Scheme.{0} := Spec (.of ℂ)
  let F := targetMapFromPoints Y n β p q eAbs heAbs
  have hOn := targetMapFromPoints_onComparison Y n β p q iU eAbs hiU heAbs
  let U := twoFibreProductStack p q
  let η : StackInGroupoids.Hom U (schemeStack S) := F.vcomp (schemeStackMap Y.structureMap)
  let θ : StackInGroupoids.Hom U (schemeStack S) :=
    (TauCeti.Stack.twoFiberProduct.snd p q : StackInGroupoids.Hom U C).vcomp h
  have hηpoint : ∀ (T : Scheme.{0}) (u : U.toSchPseudofunctor.obj ⟨op T⟩),
      ((η.app ⟨op T⟩).toFunctor.obj u).down.as =
        targetMapPoint Y n β p q eAbs heAbs ⟨op T⟩ u ≫ Y.structureMap := by
    intro T u
    change (((schemeStackMap Y.structureMap).app ⟨op T⟩).toFunctor.obj
        ((F.app ⟨op T⟩).toFunctor.obj u)).down.as = _
    rw [targetMapFromPoints_app_obj Y n β p q eAbs heAbs ⟨op T⟩ u]
    rfl
  have hθpoint : ∀ (T : Scheme.{0}) (u : U.toSchPseudofunctor.obj ⟨op T⟩),
      ((θ.app ⟨op T⟩).toFunctor.obj u).down.as =
        ((h.app ⟨op T⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T⟩).toFunctor.obj u)).down.as := by
    intro T u
    rfl
  have heq : η = θ := by
    apply strongTrans_eq_of_pt (C := Scheme.{0}) (P := yoneda.obj S)
    intro T u
    change ((η.app ⟨op T⟩).toFunctor.obj u).down.as =
      ((θ.app ⟨op T⟩).toFunctor.obj u).down.as
    rw [hηpoint T u, hθpoint T u]
    have hEqT : (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence := heAbs T
    letI : (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence := hEqT
    let z : (sliceExtension (tautologicalCurve Y n β).1).obj ⟨op T⟩ :=
      Functor.objPreimage (eAbs.app ⟨op T⟩).toFunctor u
    let ez : (eAbs.app ⟨op T⟩).toFunctor.obj z ≅ u :=
      Functor.objObjPreimageIso (eAbs.app ⟨op T⟩).toFunctor u
    obtain ⟨k, x0, ⟨ix⟩⟩ := exists_sliceLift_of_isSliceInclusion hiU z
    let T0 : Over S := Over.mk k
    let u00 : (TauCeti.Stack.twoFiberProduct p q).obj ⟨op T⟩ :=
      (eAbs.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op T0⟩).toFunctor.obj x0)
    let eiso : (eAbs.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op T0⟩).toFunctor.obj x0) ≅ u :=
      (eAbs.app ⟨op T⟩).toFunctor.mapIso ix ≪≫ ez
    let eDown : (show U.toSchPseudofunctor.obj ⟨op T⟩ from u00) ≅
        (show U.toSchPseudofunctor.obj ⟨op T⟩ from u) :=
      (ULiftHom.down (C := U.toSchPseudofunctor.obj ⟨op T⟩)).mapIso eiso
    have hstepL : targetMapPoint Y n β p q eAbs heAbs ⟨op T⟩ u =
        targetMapPoint Y n β p q eAbs heAbs ⟨op T⟩ u00 :=
      (targetMapPoint_eq_of_hom Y n β p q eAbs heAbs ⟨op T⟩ eDown.hom).symm
    have hstepR : ((h.app ⟨op T⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T⟩).toFunctor.obj u)).down.as =
        ((h.app ⟨op T⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T⟩).toFunctor.obj
            (show U.toSchPseudofunctor.obj ⟨op T⟩ from u00))).down.as := by
      rw [← hθpoint T u, ← hθpoint T (show U.toSchPseudofunctor.obj ⟨op T⟩ from u00)]
      exact (schemeStack_point_eq_of_iso θ eDown).symm
    rw [hstepL, hstepR]
    have hTPu00 : targetMapPoint Y n β p q eAbs heAbs ⟨op T⟩ u00 =
        universalTargetCodomainPoint Y
          (((universalTargetMorphism Y n β).app ⟨op T0⟩).toFunctor.obj x0) := by
      have h1 := targetMapPoint_eq_of_preimage_obj Y n β p q eAbs heAbs ⟨op T⟩
        ((iU.app ⟨op T0⟩).toFunctor.obj x0)
      exact h1.trans (sliceExtensionTargetPoint_iU Y n β iU hiU T0 x0)
    obtain ⟨v, hv, hptv⟩ := exists_universalTargetMorphism_obj Y n β T0 x0
    have hpointv : universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app ⟨op T0⟩).toFunctor.obj x0) = v := by
      rw [hptv]
      exact universalTargetCodomainPoint_of_ulift Y (T := ⟨op T0⟩) v
    have hLHS : targetMapPoint Y n β p q eAbs heAbs ⟨op T⟩ u00 ≫ Y.structureMap =
        T0.hom := by
      rw [hTPu00, hpointv]
      exact hv
    have hRHS : ((h.app ⟨op T⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T⟩).toFunctor.obj
            (show U.toSchPseudofunctor.obj ⟨op T⟩ from u00))).down.as = T0.hom := by
      simpa [T0, u00] using hBase T0 x0
    rw [hLHS, hRHS]
  exact {
    hM := hM
    hU := hU
    hB := hB
    hC := hC
    hY := schemeStack_isDeligneMumford Y.scheme
    hS := schemeStack_isDeligneMumford S
    hp' := twoFibreProductSnd_isRepresentableWith p q hRepP
    F := F
    eF := eqToIso heq
    tr := tr
    system := system
    hc := hc
    absoluteLiftComparison := hOn
    normalizedTrace := hNorm
    proper := hProper
    flat := hFlat
    locallyOfFinitePresentation := hLFP
    hFlatQ := hFlatQ
    hPullback := hPullback }

end HodgeAtoms.Stack
