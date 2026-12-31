module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.ProjIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_component_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_very_ample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.postcomp_iff
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_h1_finite
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_point_finite
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.RestrictBase
public import StacksFrontier.AlgebraicGeometry.AmpleFibreLimit.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.StableCurveOverAmple
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.ComponentCriterion
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NoetherianFibre
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
public import StacksFrontier.AlgebraicGeometry.ComponentDegrees.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
public import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
import StacksFrontier.AlgebraicGeometry.AmpleThickeningLimit.Unconditional
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.euler_degree_pullback_finite_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_curve_degree_eq_euler_char_below_sub
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

/-- On a geometric fibre, the stable-map polarization is ample: its degree on every
reduced component is positive by fibre positivity, transported through the
normalization of the component, so the component criterion for ampleness applies. -/
private theorem stableMapPolarization_isAmple_on_geometric_fibre
    {B0 S1 Y1 : Scheme.{0}} (q : Y1 ⟶ B0) (t : S1 ⟶ B0) {n : ℕ}
    (v : PrestableMap (pullback.snd q t) n) (H : InvertibleSheaf Y1)
    (hgenus : GenusZero v.curve.toBase)
    [Stacks.Ample.IsInvertibleModule v.curve.total
      (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj]
    (hfibrePosPow : ∀ {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S1) (m : ℕ),
      1 ≤ m →
      ∀ (w : Set ↥(pullback v.curve.toBase s))
        (hw : w ∈ irreducibleComponents ↥(pullback v.curve.toBase s)),
        let g := (pullback v.curve.toBase s).fromSpecResidueField hw.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd v.curve.toBase s⟩
        1 ≤ InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback ν).obj
            (TauCeti.tensorPow
              ((InvertibleSheaf.pullback (pullback.fst v.curve.toBase s)).obj
                (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H)) m))) :
    ∀ {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S1),
      Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple (pullback v.curve.toBase s)
        ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
          (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj) := by
      intro K _ _ s
      let A : InvertibleSheaf v.curve.total :=
        stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H
      haveI hAinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
          v.curve.total.presheaf
          (Stacks.structureSheafRing v.curve.total.toRingedSpace).property A.obj :=
        inferInstanceAs (Stacks.Ample.IsInvertibleModule v.curve.total
          (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj)
      let X : Scheme := pullback v.curve.toBase s
      letI : X.Over (Spec (.of K)) := ⟨pullback.snd v.curve.toBase s⟩
      haveI : TauCeti.AlgebraicGeometry.PrestableFamily (X ↘ Spec (.of K)) :=
        TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd v.curve.toBase s
      haveI hFC : FamilyOfCurves (X ↘ Spec (.of K)) :=
        TauCeti.AlgebraicGeometry.PrestableFamily.familyOfCurves (X ↘ Spec (.of K))
      have hgenusX : GenusZero (X ↘ Spec (.of K)) :=
        GenusZero.of_isPullback (IsPullback.of_hasPullback v.curve.toBase s) hgenus
      have hdim : topologicalKrullDim X ≤ 1 :=
        ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field
          (X ↘ Spec (.of K))).mp inferInstance).2
      haveI : AlgebraicGeometry.IsProper (X ↘ Spec (.of K)) :=
        inferInstanceAs (AlgebraicGeometry.IsProper (pullback.snd v.curve.toBase s))
      haveI : AlgebraicGeometry.IsNoetherian X :=
        Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field K
          (X ↘ Spec (.of K))
      let As : InvertibleSheaf X :=
        (InvertibleSheaf.pullback (pullback.fst v.curve.toBase s)).obj A
      haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
          X.toRingedSpace.presheaf (Stacks.structureSheafRing X.toRingedSpace).property
          As.obj :=
        @Stacks.Modules.isInvertible_pullback _ _ (pullback.fst v.curve.toBase s) A.obj hAinv
      show Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple X As.obj
      rw [Stacks.AlgebraicGeometry.isAmple_iff_forall_invertibleCurveDegree_reducedComponent_pos
        K (X ↘ Spec (.of K)) hdim As.obj]
      intro ζ
      set w := genericPoints.component
        ⟨ζ.val, (Stacks.AlgebraicGeometry.ComponentDegrees.mem_genericPointsOne_iff.mp
          ζ.property).1⟩ with hw_def
      have hw : (w : Set X) ∈ irreducibleComponents X := w.property
      letI : (X.irreducibleComponent (w : Set X) hw).Over (Spec (.of K)) :=
        ⟨X.irreducibleComponentι (w : Set X) hw ≫ (X ↘ Spec (.of K))⟩
      letI : (X.fromSpecResidueField hw.1.genericPoint).normalization.Over (Spec (.of K)) :=
        ⟨(X.fromSpecResidueField hw.1.genericPoint).fromNormalization ≫ (X ↘ Spec (.of K))⟩
      obtain ⟨ν, hcurveC, hcurveN, hfin, hmod, hover, hcompat⟩ :=
        HodgeAtoms.component_generic_normalization_is_modification K (X ↘ Spec (.of K)) hw
      haveI : Scheme.IsCurveOver (X := X.irreducibleComponent (w : Set X) hw) K := hcurveC
      haveI : Scheme.IsCurveOver
          (X := (X.fromSpecResidueField hw.1.genericPoint).normalization) K := hcurveN
      haveI : IsFinite ν := hfin
      haveI : TauCeti.AlgebraicGeometry.IsModification ν := hmod
      haveI : ν.IsOver (Spec (.of K)) := hover
      have hpos1 : (1 : ℤ) ≤ ((InvertibleSheaf.pullback
            (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj As).eulerDegree K := by
        have h : (1 : ℤ) ≤ ((InvertibleSheaf.pullback
              (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj
            (TauCeti.tensorPow As 1)).eulerDegree K :=
          hfibrePosPow s 1 (le_refl 1) (w : Set X) hw
        rwa [InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso
          ((InvertibleSheaf.pullback
            (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).mapTensorPowIso As 1 ≪≫
            MonoidalCategory.rightUnitor _))] at h
      letI : (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ).Over
          (Spec (.of K)) :=
        ⟨(Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
          (X ↘ Spec (.of K))⟩
      haveI : AlgebraicGeometry.IsIntegral
          (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ) :=
        Stacks.AlgebraicGeometry.ComponentDegrees.isIntegral_reducedComponent X ζ
      haveI : IsProper ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
          (X ↘ Spec (.of K))) :=
        Stacks.AlgebraicGeometry.ComponentDegrees.isProper_reducedComponentι_comp K
          (X ↘ Spec (.of K)) ζ
      haveI hcurveZ : (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ).IsCurveOver K :=
        Scheme.isCurveOver_iff.mpr ⟨inferInstance,
          inferInstanceAs (IsProper
            ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
              (X ↘ Spec (.of K)))),
          Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_reducedComponent X ζ⟩
      haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
          (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ).toRingedSpace.presheaf
          (Stacks.structureSheafRing
            (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ).toRingedSpace).property
          ((AlgebraicGeometry.Scheme.Modules.pullback
            (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj As.obj) :=
        Stacks.Modules.isInvertible_pullback _ _
      have hdegZ : Stacks.AlgebraicGeometry.invertibleCurveDegree K
            ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
              (X ↘ Spec (.of K)))
            (Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_reducedComponent_le
              X hdim ζ)
            ((AlgebraicGeometry.Scheme.Modules.pullback
              (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj As.obj)
          = ((InvertibleSheaf.pullback
              (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj As).eulerDegree K := by
        rw [InvertibleSheaf.eulerDegree_eq_sub_unit]
        exact HodgeAtoms.BlowupCoefficientRings.invertibleCurveDegree_eq_eulerCharBelow_sub _ _
      have hξC : (X.irreducibleComponentι (w : Set X) hw)
          (genericPoint (X.irreducibleComponent (w : Set X) hw)) = ζ.val := by
        haveI : AlgebraicGeometry.IsIntegral (X.irreducibleComponent (w : Set X) hw) :=
          inferInstance
        have hr : Set.range (X.irreducibleComponentι (w : Set X) hw).base = (w : Set X) := by
          show Set.range ((X.irreducibleComponentIdeal (w : Set X) hw).subschemeι).base =
            (w : Set X)
          rw [Scheme.IdealSheafData.range_subschemeι,
            Hironaka.Resolution.support_irreducibleComponentIdeal']
        have hw2 : (w : Set X) = closure ({ζ.val} : Set X) := rfl
        set η := (X.irreducibleComponentι (w : Set X) hw)
          (genericPoint (X.irreducibleComponent (w : Set X) hw)) with hη_def
        have hclosure : closure ({η} : Set X) = closure ({ζ.val} : Set X) := by
          rw [hη_def, ← Set.image_singleton,
            (X.irreducibleComponentι (w : Set X) hw).isClosedEmbedding.closure_image_eq,
            genericPoint_closure, Set.image_univ, hr, hw2]
        exact isGenericPoint_closure.eq (hclosure ▸ isGenericPoint_closure)
      obtain ⟨ψ, hψiso, hψ⟩ :=
        Stacks.AlgebraicGeometry.ComponentDegrees.exists_isIso_hom_to_reducedComponent
          (X.irreducibleComponentι (w : Set X) hw) ζ hξC
      haveI : IsIso ψ := hψiso
      haveI : ψ.IsOver (Spec (.of K)) := ⟨by
        show ψ ≫ ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
            (X ↘ Spec (.of K)))
          = (X.irreducibleComponentι (w : Set X) hw) ≫ (X ↘ Spec (.of K))
        rw [← Category.assoc, hψ]⟩
      have hdegZC : ((InvertibleSheaf.pullback
            (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj As).eulerDegree K
          = ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj As).eulerDegree K := by
        have e2 : (InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj As ≅
            (InvertibleSheaf.pullback ψ).obj ((InvertibleSheaf.pullback
              (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj As) := by
          rw [← hψ]
          exact (InvertibleSheaf.pullbackComp ψ
            (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).symm.app As
        rw [InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso e2),
          HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.eulerDegree_pullback_of_isModification
            K ψ ((InvertibleSheaf.pullback
              (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj As)]
      have hdegC : ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj As).eulerDegree K
          = ((InvertibleSheaf.pullback
              (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj As).eulerDegree K := by
        have e1 : (InvertibleSheaf.pullback
              (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj As ≅
            (InvertibleSheaf.pullback ν).obj
              ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj As) := by
          rw [← hcompat]
          exact (InvertibleSheaf.pullbackComp ν (X.irreducibleComponentι (w : Set X) hw)).symm.app As
        rw [InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso e1)]
        exact (HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.eulerDegree_pullback_of_isModification
          K ν ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj As)).symm
      calc (0 : ℤ) < ((InvertibleSheaf.pullback
              (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj As).eulerDegree K :=
            lt_of_lt_of_le zero_lt_one hpos1
        _ = ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj As).eulerDegree K :=
            hdegC.symm
        _ = ((InvertibleSheaf.pullback
              (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj As).eulerDegree K :=
            hdegZC.symm
        _ = Stacks.AlgebraicGeometry.invertibleCurveDegree K
              ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
                (X ↘ Spec (.of K)))
              (Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_reducedComponent_le
                X hdim ζ)
              ((AlgebraicGeometry.Scheme.Modules.pullback
                (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj As.obj) :=
            hdegZ.symm

/-- The stable-map polarization is ample on the fibre over a point of the base:
ampleness on the geometric fibre over the algebraic closure of the residue field
descends along the field extension. -/
private theorem stableMapPolarization_isAmple_on_fibre
    {B0 S1 Y1 : Scheme.{0}} (q : Y1 ⟶ B0) (t : S1 ⟶ B0) {n : ℕ}
    (v : PrestableMap (pullback.snd q t) n) (H : InvertibleSheaf Y1)
    [Stacks.Ample.IsInvertibleModule v.curve.total
      (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj]
    (hfibreAmpleGeo : ∀ {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S1),
      Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple (pullback v.curve.toBase s)
        ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
          (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj))
    (s : S1) :
    Stacks.Ample.IsAmple (v.curve.toBase.fiber s)
      (Stacks.AmpleLocallyClosed.pullbackModule (v.curve.toBase.fiberι s)
        (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj) := by
  let A : InvertibleSheaf v.curve.total :=
    stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H
  haveI hAinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      v.curve.total.presheaf
      (Stacks.structureSheafRing v.curve.total.toRingedSpace).property A.obj :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule v.curve.total
      (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj)
  let κ := S1.residueField s
  let K := AlgebraicClosure κ
  let φ : CommRingCat.of κ ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap κ K)
  let g : Spec (.of K) ⟶ S1 := Spec.map φ ≫ S1.fromSpecResidueField s
  let Xs : Scheme := v.curve.toBase.fiber s
  letI : Xs.Over (Spec (.of κ)) := v.curve.toBase.fiberOverSpecResidueField s
  let zπ : Xs ⟶ Spec (.of κ) := Xs ↘ Spec (.of κ)
  have hgeo : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple (pullback v.curve.toBase g)
      ((AlgebraicGeometry.Scheme.Modules.pullback
        (pullback.fst v.curve.toBase g)).obj A.obj) :=
    hfibreAmpleGeo g
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      Xs.toRingedSpace.presheaf (Stacks.structureSheafRing Xs.toRingedSpace).property
      ((AlgebraicGeometry.Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj A.obj) :=
    Stacks.Modules.isInvertible_pullback _ _
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback zπ (Spec.map φ)).toRingedSpace.presheaf
      (Stacks.structureSheafRing (pullback zπ (Spec.map φ)).toRingedSpace).property
      ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst zπ (Spec.map φ))).obj
        ((AlgebraicGeometry.Scheme.Modules.pullback
          (v.curve.toBase.fiberι s)).obj A.obj)) :=
    Stacks.Modules.isInvertible_pullback _ _
  have hdesc := (Stacks.AlgebraicGeometry.C1590Private.isAmple_iff_isAmple_pullback_of_isPullback
    zπ (pullback.fst zπ (Spec.map φ)) (pullback.snd zπ (Spec.map φ))
    (IsPullback.of_hasPullback zπ (Spec.map φ))
    ((AlgebraicGeometry.Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj A.obj)).mpr
  let e : pullback zπ (Spec.map φ) ≅ pullback v.curve.toBase g :=
    pullbackLeftPullbackSndIso v.curve.toBase (S1.fromSpecResidueField s) (Spec.map φ)
  have htri : pullback.fst zπ (Spec.map φ) ≫ v.curve.toBase.fiberι s =
      e.hom ≫ pullback.fst v.curve.toBase g :=
    (pullbackLeftPullbackSndIso_hom_fst (f := v.curve.toBase)
      (g := S1.fromSpecResidueField s) (g' := Spec.map φ)).symm
  have hmod : (AlgebraicGeometry.Scheme.Modules.pullback
        (pullback.fst zπ (Spec.map φ))).obj
        ((AlgebraicGeometry.Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj A.obj) ≅
      (AlgebraicGeometry.Scheme.Modules.pullback e.hom).obj
        ((AlgebraicGeometry.Scheme.Modules.pullback
          (pullback.fst v.curve.toBase g)).obj A.obj) :=
    (AlgebraicGeometry.Scheme.Modules.pullbackComp (pullback.fst zπ (Spec.map φ))
        (v.curve.toBase.fiberι s)).app A.obj ≪≫
      (AlgebraicGeometry.Scheme.Modules.pullbackCongr htri).app A.obj ≪≫
      (AlgebraicGeometry.Scheme.Modules.pullbackComp e.hom
        (pullback.fst v.curve.toBase g)).symm.app A.obj
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback v.curve.toBase g).toRingedSpace.presheaf
      (Stacks.structureSheafRing (pullback v.curve.toBase g).toRingedSpace).property
      ((AlgebraicGeometry.Scheme.Modules.pullback
        (pullback.fst v.curve.toBase g)).obj A.obj) :=
    Stacks.Modules.isInvertible_pullback _ _
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback zπ (Spec.map φ)).toRingedSpace.presheaf
      (Stacks.structureSheafRing (pullback zπ (Spec.map φ)).toRingedSpace).property
      ((AlgebraicGeometry.Scheme.Modules.pullback e.hom).obj
        ((AlgebraicGeometry.Scheme.Modules.pullback
          (pullback.fst v.curve.toBase g)).obj A.obj)) :=
    Stacks.Modules.isInvertible_pullback _ _
  have hX' : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple (pullback zπ (Spec.map φ))
      ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst zπ (Spec.map φ))).obj
        ((AlgebraicGeometry.Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj A.obj)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.isAmple_of_iso hmod.symm
      (Stacks.AlgebraicGeometry.Scheme.Modules.isAmple_pullback_of_isIso e.hom _ hgeo)
  have hXs : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple Xs
      ((AlgebraicGeometry.Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj A.obj) :=
    hdesc hX'
  haveI : Stacks.Ample.IsInvertibleModule Xs
      ((AlgebraicGeometry.Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj A.obj) :=
    Stacks.Modules.isInvertible_pullback _ _
  have h1 : Stacks.Ample.IsAmple Xs
      ((AlgebraicGeometry.Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj A.obj) :=
    Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple Xs _ hXs
  exact Stacks.AmpleThickeningLimit.isAmple_of_iso'
    ((Stacks.ProjectiveBundleQuotients.pullbackIso (v.curve.toBase.fiberι s)).app A.obj) h1

/-- The stable-map polarization is relatively ample once it is ample on every
geometric fibre: ampleness descends to residue-field fibres along the algebraic
closure, spreads to a neighbourhood of each point of the base, and glues. -/
private theorem stableMapPolarization_isRelativelyAmple_of_fibreAmpleGeo
    {B0 S1 Y1 : Scheme.{0}} (q : Y1 ⟶ B0) (t : S1 ⟶ B0) {n : ℕ}
    (v : PrestableMap (pullback.snd q t) n) (H : InvertibleSheaf Y1)
    [Stacks.Ample.IsInvertibleModule v.curve.total
      (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj]
    (hfibreAmpleGeo : ∀ {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S1),
      Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple (pullback v.curve.toBase s)
        ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
          (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj)) :
    Stacks.RelativeAmple.IsRelativelyAmple v.curve.toBase
      (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj := by
  let A : InvertibleSheaf v.curve.total :=
    stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H
  haveI hAinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      v.curve.total.presheaf
      (Stacks.structureSheafRing v.curve.total.toRingedSpace).property A.obj :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule v.curve.total
      (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj)
  haveI : IsProper v.curve.toBase := inferInstance
  refine Stacks.RelativeAmpleRestrictBase.isRelativelyAmple_of_forall_exists_isRelativelyAmple
    v.curve.toBase A.obj inferInstance (fun s => ?_)
  exact Stacks.AmpleFibreLimit.exists_mem_isRelativelyAmple_of_isAmple_fibre
    v.curve.toBase A.obj s (stableMapPolarization_isAmple_on_fibre q t v H hfibreAmpleGeo s)

/-- The stable-map polarization of a genus-zero stable map is relatively ample, and its
tensor powers have vanishing positive fibre cohomology. For a stable map v over S₁ to
Y₁ ×_{B₀} S₁, with Y₁ carrying an invertible sheaf H whose pullback to every
algebraically-closed-field fibre of Y₁ over B₀ is very ample, the invertible sheaf
ω(D) ⊗ f^*(H^3) is invertible as a Stacks module (assumed) and relatively ample for the
curve family, and every tensor power has subsingleton (zero) positive cohomology on every
fibre of the curve family. -/
@[blueprint "stable_map_polarization_relatively_ample"]
theorem stableMapPolarizationRelativelyAmple {B0 S1 Y1 : Scheme.{0}} (q : Y1 ⟶ B0)
    (t : S1 ⟶ B0) {n : ℕ} (v : PrestableMap (pullback.snd q t) n) (H : InvertibleSheaf Y1)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B0),
      @HodgeAtoms.IsVeryAmple K _ (pullback q s) ⟨pullback.snd q s⟩
        ((InvertibleSheaf.pullback (pullback.fst q s)).obj H))
    (hgenus : GenusZero v.curve.toBase) (hstable : v.IsStableMap)
    [Stacks.Ample.IsInvertibleModule v.curve.total
      (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj] :
    Stacks.RelativeAmple.IsRelativelyAmple v.curve.toBase
        (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj ∧
      ∀ (m : ℕ) (s : S1) (i : ℕ), 1 ≤ i →
        Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj
            (TauCeti.tensorPow (stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H).obj
              m)) i) := by
  classical
  let A : InvertibleSheaf v.curve.total :=
    stableMapPolarization v.curve (v.map ≫ pullback.fst q t) H
  -- Changing the target of a stable-map polarization: the target factor is a pullback.
  have htarget : ∀ {S Y Y' : Scheme} {n : ℕ} (P : PointedPrestableFamily S n)
      (f : P.total ⟶ Y') (H : InvertibleSheaf Y) (h : Y' ⟶ Y),
      stableMapPolarization P (f ≫ h) H ≅
        stableMapPolarization P f ((InvertibleSheaf.pullback h).obj H) := by
    intro S Y Y' n P f H h
    dsimp only [stableMapPolarization]
    refine InvertibleSheaf.tensorProductCongrRight ?_
    let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
    let H'₃ := InvertibleSheaf.tensorProduct
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback h).obj H)
        ((InvertibleSheaf.pullback h).obj H)) ((InvertibleSheaf.pullback h).obj H)
    have e3 : (InvertibleSheaf.pullback h).obj H₃ ≅ H'₃ :=
      (InvertibleSheaf.pullbackTensorProductIso h (InvertibleSheaf.tensorProduct H H) H) ≪≫
        InvertibleSheaf.tensorProductCongrLeft (InvertibleSheaf.pullbackTensorProductIso h H H)
    exact (InvertibleSheaf.pullbackComp f h).symm.app H₃ ≪≫ (InvertibleSheaf.pullback f).mapIso e3
  -- Component degree positivity of every positive tensor power on a geometric fibre.
  have hfibrePosPow : ∀ {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S1) (m : ℕ),
      1 ≤ m →
      ∀ (w : Set ↥(pullback v.curve.toBase s))
        (hw : w ∈ irreducibleComponents ↥(pullback v.curve.toBase s)),
        let g := (pullback v.curve.toBase s).fromSpecResidueField hw.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd v.curve.toBase s⟩
        1 ≤ InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback ν).obj
            (TauCeti.tensorPow
              ((InvertibleSheaf.pullback (pullback.fst v.curve.toBase s)).obj A) m)) := by
    intro K _ _ s m hm w hw
    dsimp only
    let g := (pullback v.curve.toBase s).fromSpecResidueField hw.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd v.curve.toBase s⟩
    haveI : IsFinite ν :=
      isFinite_fromNormalization_fromSpecResidueField K (pullback.snd v.curve.toBase s)
        hw.1.genericPoint
    haveI : AlgebraicGeometry.IsIntegral g.normalization :=
      Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField hw.1.genericPoint
    haveI hProp : IsProper (g.normalization ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper (ν ≫ (pullback.snd v.curve.toBase s)))
    haveI hRelDim : RelativeDimensionLE 1 (g.normalization ↘ Spec (.of K)) := by
      have h : RelativeDimensionLE (0 + 1) (ν ≫ (pullback.snd v.curve.toBase s)) := inferInstance
      exact h
    -- The fibre target and its stable map.
    let Ys : Scheme := pullback q (s ≫ t)
    let eY : pullback (pullback.snd q t) s ≅ Ys := pullbackLeftPullbackSndIso q t s
    let Hs : InvertibleSheaf Ys := (InvertibleSheaf.pullback (pullback.fst q (s ≫ t))).obj H
    letI : Ys.Over (Spec (.of K)) := ⟨pullback.snd q (s ≫ t)⟩
    have hHs : IsVeryAmple K Ys Hs := hH K (s ≫ t)
    have hYsnd : eY.hom ≫ pullback.snd q (s ≫ t) = pullback.snd (pullback.snd q t) s :=
      pullbackLeftPullbackSndIso_hom_snd (f := q) (g := t) (g' := s)
    let F : PrestableMap (pullback.snd q (s ≫ t)) n := (v.pullback s).postcomp eY.hom hYsnd
    have hgenusF : GenusZero F.curve.toBase :=
      GenusZero.of_isPullback (IsPullback.of_hasPullback v.curve.toBase s) hgenus
    have hstableF : F.IsStableMap :=
      (isStableMap_postcomp_iff (v.pullback s) eY.hom hYsnd).mpr (hstable.pullback s)
    have hpos := stableMapPolarization_componentDegree_pos (K := K) n F.curve F.map F.w Hs hHs
      hgenusF hstableF w hw
    -- The pulled-back polarization is the fibre polarization, up to tensor-product coherence.
    let As : InvertibleSheaf (pullback v.curve.toBase s) :=
      (InvertibleSheaf.pullback (pullback.fst v.curve.toBase s)).obj A
    have h1 : As ≅ stableMapPolarization F.curve (F.map ≫ pullback.fst q (s ≫ t)) H := by
      have hfst : pullback.fst v.curve.toBase s ≫ v.map =
          (v.pullback s).map ≫ pullback.fst (pullback.snd q t) s :=
        (PrestableMap.pullback_map_fst (F := v) (g := s)).symm
      have hfaux : pullback.fst v.curve.toBase s ≫ (v.map ≫ pullback.fst q t) =
          ((v.pullback s).map ≫ eY.hom) ≫ pullback.fst q (s ≫ t) :=
        (Category.assoc (pullback.fst v.curve.toBase s) v.map (pullback.fst q t)).symm.trans
          ((congrArg (fun z => z ≫ pullback.fst q t) hfst).trans
            ((Category.assoc (v.pullback s).map (pullback.fst (pullback.snd q t) s)
                (pullback.fst q t)).trans
              ((congrArg (fun z => (v.pullback s).map ≫ z)
                (pullbackLeftPullbackSndIso_hom_fst (f := q) (g := t) (g' := s)).symm).trans
                (Category.assoc (v.pullback s).map eY.hom
                  (pullback.fst q (s ≫ t))).symm)))
      have hf : pullback.fst v.curve.toBase s ≫ (v.map ≫ pullback.fst q t) =
          F.map ≫ pullback.fst q (s ≫ t) := hfaux
      exact Stack.stableMapPolarizationPullbackIso v.curve F.curve
        (IsPullback.of_hasPullback v.curve.toBase s)
        (fun idx => PointedPrestableFamily.pullback_marking_fst v.curve s idx) hf H
    have h2 : stableMapPolarization F.curve (F.map ≫ pullback.fst q (s ≫ t)) H ≅
        stableMapPolarization F.curve F.map Hs :=
      htarget F.curve F.map H (pullback.fst q (s ≫ t))
    have hAF : stableMapPolarization F.curve F.map Hs ≅ As := (h1 ≪≫ h2).symm
    -- The m-th tensor power has degree at least m times a positive degree.
    have htp : (InvertibleSheaf.pullback ν).obj (TauCeti.tensorPow As m) ≅
        TauCeti.tensorPow ((InvertibleSheaf.pullback ν).obj As) m :=
      (InvertibleSheaf.pullback ν).mapTensorPowIso As m
    have hpow : InvertibleSheaf.eulerDegree K
          (TauCeti.tensorPow ((InvertibleSheaf.pullback ν).obj As) m) =
        (m : ℤ) * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj As) := by
      rw [← LineBundleClass.eulerDegree_mk K
          (TauCeti.tensorPow ((InvertibleSheaf.pullback ν).obj As) m),
        LineBundleClass.mk_tensorPow,
        LineBundleClass.eulerDegree_pow_of_isIntegral,
        LineBundleClass.eulerDegree_mk]
    have hAFdeg : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj As) =
        InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback ν).obj (stableMapPolarization F.curve F.map Hs)) :=
      InvertibleSheaf.eulerDegree_congr K
        ((ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback ν).mapIso hAF.symm))
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hmd : (m : ℤ) * 1 ≤ (m : ℤ) * InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback ν).obj (stableMapPolarization F.curve F.map Hs)) :=
      mul_le_mul_of_nonneg_left hpos (by positivity)
    have hgoal : 1 ≤ InvertibleSheaf.eulerDegree K
        (TauCeti.tensorPow ((InvertibleSheaf.pullback ν).obj As) m) := by
      rw [hpow, hAFdeg]
      linarith
    rw [InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso htp)]
    exact hgoal
  -- Vanishing of the first cohomology of every tensor power on a geometric fibre.
  have hfibreH1 : ∀ {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S1) (m : ℕ),
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
          (TauCeti.tensorPow A.obj m)) 1) := by
    intro K _ _ s m
    let Xs := pullback v.curve.toBase s
    letI : Xs.Over (Spec (.of K)) := ⟨pullback.snd v.curve.toBase s⟩
    haveI : TauCeti.AlgebraicGeometry.PrestableFamily (Xs ↘ Spec (.of K)) :=
      TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd v.curve.toBase s
    have hgenusXs : GenusZero (Xs ↘ Spec (.of K)) :=
      GenusZero.of_isPullback (IsPullback.of_hasPullback v.curve.toBase s) hgenus
    let As : InvertibleSheaf Xs := (InvertibleSheaf.pullback (pullback.fst v.curve.toBase s)).obj A
    have htp : (InvertibleSheaf.pullback (pullback.fst v.curve.toBase s)).obj
          (TauCeti.tensorPow A m) ≅ TauCeti.tensorPow As m :=
      (InvertibleSheaf.pullback (pullback.fst v.curve.toBase s)).mapTensorPowIso A m
    rcases m with _ | m
    · have e : (Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
            (TauCeti.tensorPow A.obj 0) ≅ SheafOfModules.unit Xs.ringCatSheaf := by
        rw [TauCeti.tensorPow_zero]
        exact Stacks.AlgebraicGeometry.pullbackObjUnitIsoUnit (pullback.fst v.curve.toBase s)
      exact (Scheme.Modules.subsingleton_cohomology_congr e 1).mpr
        (genusZeroCurve_structure_sheaf_h1_vanishing hgenusXs)
    · have hpos := hfibrePosPow s (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      have hc := genusZeroCurve_cohomology_of_componentDegree_pos hgenusXs
        (TauCeti.tensorPow As (m + 1)) (by
          intro w hw
          exact hpos w hw)
      have e' : (Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
            (TauCeti.tensorPow A.obj (m + 1)) ≅ (TauCeti.tensorPow As (m + 1)).obj :=
        eqToIso (congrArg (fun Q =>
            (Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj Q)
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj A (m + 1)).symm) ≪≫
          eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
            (pullback.fst v.curve.toBase s) (TauCeti.tensorPow A (m + 1))) ≪≫
          (ObjectProperty.ι _).mapIso htp
      exact (Scheme.Modules.subsingleton_cohomology_congr e' 1).mpr hc.1
  -- Vanishing of the cohomology above one on a geometric fibre.
  have hfibreHi : ∀ {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S1) (m i : ℕ),
      2 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
          (TauCeti.tensorPow A.obj m)) i) := by
    intro K _ _ s m i hi
    let Xs := pullback v.curve.toBase s
    letI : Xs.Over (Spec (.of K)) := ⟨pullback.snd v.curve.toBase s⟩
    haveI hpf : TauCeti.AlgebraicGeometry.PrestableFamily (Xs ↘ Spec (.of K)) :=
      TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd v.curve.toBase s
    haveI hFC : FamilyOfCurves (Xs ↘ Spec (.of K)) :=
      TauCeti.AlgebraicGeometry.PrestableFamily.familyOfCurves (Xs ↘ Spec (.of K))
    have hdim : topologicalKrullDim Xs ≤ 1 :=
      ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field
        (Xs ↘ Spec (.of K))).mp inferInstance).2
    have hz := Stacks.AlgebraicGeometry.isZero_cohomologyOverField_two_le K
      (pullback.snd v.curve.toBase s) hdim
      ((Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
        (TauCeti.tensorPow A.obj m)) i hi
    have h1 : CategoryTheory.Limits.IsZero (Stacks.Hgroup Xs.ringCatSheaf ⊤ i
        ((Scheme.Modules.pullback (pullback.fst v.curve.toBase s)).obj
          (TauCeti.tensorPow A.obj m))) :=
      (Stacks.AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup K
        (pullback.snd v.curve.toBase s) _ i).mp hz
    exact (Stacks.Cohomology.ModuleComparison.isZero_hgroupTop_iff_subsingleton_sheafH
      Xs.ringCatSheaf i _).mp h1
  constructor
  · exact stableMapPolarization_isRelativelyAmple_of_fibreAmpleGeo q t v H
      (stableMapPolarization_isAmple_on_geometric_fibre q t v H hgenus hfibrePosPow)
  · intro m s i hi
    let κ := S1.residueField s
    let K := AlgebraicClosure κ
    let φ : CommRingCat.of κ ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap κ K)
    let g : Spec (.of K) ⟶ S1 := Spec.map φ ≫ S1.fromSpecResidueField s
    let Xs : Scheme := v.curve.toBase.fiber s
    letI : Xs.Over (Spec (.of κ)) := v.curve.toBase.fiberOverSpecResidueField s
    let zπ : Xs ⟶ Spec (.of κ) := Xs ↘ Spec (.of κ)
    haveI hNqc : (TauCeti.tensorPow A.obj m).IsQuasicoherent := by
      have h : ((TauCeti.tensorPow A m).obj).IsQuasicoherent :=
        TauCeti.AlgebraicGeometry.InvertibleSheaf.isQuasicoherent_obj _
      rwa [TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj] at h
    haveI hMqc : ((Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj
        (TauCeti.tensorPow A.obj m)).IsQuasicoherent :=
      AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback (v.curve.toBase.fiberι s) _
    haveI : Module.FaithfullyFlat κ K := Module.FaithfullyFlat.of_flat_of_isLocalHom
    haveI : CompactSpace ↥Xs :=
      QuasiCompact.compactSpace_of_compactSpace (Xs ↘ Spec (.of κ))
    haveI : IsProper (Xs ↘ Spec (.of κ)) :=
      inferInstanceAs (IsProper (pullback.snd v.curve.toBase (S1.fromSpecResidueField s)))
    haveI : QuasiSeparatedSpace ↥Xs :=
      Stacks.AlgebraicGeometry.quasiSeparatedSpace_of_isProper (Xs ↘ Spec (.of κ))
    have hsq : IsPullback (pullback.fst zπ (Spec.map φ)) (pullback.snd zπ (Spec.map φ))
        zπ (Spec.map φ) := IsPullback.of_hasPullback _ _
    have hbc := TauCeti.AlgebraicGeometry.subsingleton_cohomology_pullback_iff_of_isPullback
      (R := κ) (R' := K) hsq
      ((Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj (TauCeti.tensorPow A.obj m)) i
    refine hbc.mp ?_
    let Y : Scheme := pullback zπ (Spec.map φ)
    let e : Y ≅ pullback v.curve.toBase g :=
      pullbackLeftPullbackSndIso v.curve.toBase (S1.fromSpecResidueField s) (Spec.map φ)
    have htri : pullback.fst zπ (Spec.map φ) ≫ v.curve.toBase.fiberι s =
        e.hom ≫ pullback.fst v.curve.toBase g :=
      (pullbackLeftPullbackSndIso_hom_fst (f := v.curve.toBase)
        (g := S1.fromSpecResidueField s) (g' := Spec.map φ)).symm
    have hmod : (Scheme.Modules.pullback (pullback.fst zπ (Spec.map φ))).obj
          ((Scheme.Modules.pullback (v.curve.toBase.fiberι s)).obj (TauCeti.tensorPow A.obj m)) ≅
        (Scheme.Modules.pullback e.hom).obj
          ((Scheme.Modules.pullback (pullback.fst v.curve.toBase g)).obj
            (TauCeti.tensorPow A.obj m)) :=
      (Scheme.Modules.pullbackComp (pullback.fst zπ (Spec.map φ))
          (v.curve.toBase.fiberι s)).app (TauCeti.tensorPow A.obj m) ≪≫
        (Scheme.Modules.pullbackCongr htri).app (TauCeti.tensorPow A.obj m) ≪≫
        (Scheme.Modules.pullbackComp e.hom (pullback.fst v.curve.toBase g)).symm.app
          (TauCeti.tensorPow A.obj m)
    have hgeo : Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (pullback.fst v.curve.toBase g)).obj
          (TauCeti.tensorPow A.obj m)) i) := by
      rcases Nat.lt_or_eq_of_le hi with h2 | h1
      · exact hfibreHi g m i h2
      · rw [← h1]
        exact hfibreH1 g m
    letI : Y.Over (Spec (.of K)) := ⟨pullback.snd zπ (Spec.map φ)⟩
    letI : (pullback v.curve.toBase g).Over (Spec (.of K)) :=
      ⟨pullback.snd v.curve.toBase g⟩
    have hspec : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
      rw [show algebraMap K K = RingHom.id K from rfl, CommRingCat.ofHom_id, Spec.map_id]
    have hsq' : IsPullback e.hom (Y ↘ Spec (.of K)) (pullback v.curve.toBase g ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
      rw [hspec]
      exact IsPullback.of_horiz_isIso
        ⟨by
          rw [Category.comp_id]
          exact pullbackLeftPullbackSndIso_hom_snd (f := v.curve.toBase)
            (g := S1.fromSpecResidueField s) (g' := Spec.map φ)⟩
    haveI : CompactSpace ↥(pullback v.curve.toBase g) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd v.curve.toBase g)
    haveI : QuasiSeparatedSpace ↥(pullback v.curve.toBase g) :=
      Stacks.AlgebraicGeometry.quasiSeparatedSpace_of_isProper (pullback.snd v.curve.toBase g)
    haveI : ((Scheme.Modules.pullback (pullback.fst v.curve.toBase g)).obj
        (TauCeti.tensorPow A.obj m)).IsQuasicoherent :=
      AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback _ _
    have hiso : Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback e.hom).obj
          ((Scheme.Modules.pullback (pullback.fst v.curve.toBase g)).obj
            (TauCeti.tensorPow A.obj m))) i) ↔
        Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback (pullback.fst v.curve.toBase g)).obj
            (TauCeti.tensorPow A.obj m)) i) :=
      TauCeti.AlgebraicGeometry.subsingleton_cohomology_pullback_iff_of_isPullback
        (R := K) (R' := K) hsq' _ i
    exact (Scheme.Modules.subsingleton_cohomology_congr hmod i).mpr (hiso.mpr hgeo)

end HodgeAtoms.HilbertGraph
