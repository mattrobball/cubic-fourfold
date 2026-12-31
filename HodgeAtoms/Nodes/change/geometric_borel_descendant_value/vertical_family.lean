module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.degree_zero_family_map_factors_through_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.def.concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.GeometricFibresDirectImage
import StacksFrontier.AlgebraicGeometry.Morphisms.ConstantOnFibres
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A family of maps with contracted class lies over a unique map to the base.
No stability of the projected curves is required. -/
theorem contractedFamilyFactorsThroughBase (Y B : SmoothProjectiveComplexVariety)
    (f : Y.over ⟶ B.over) (n : ℕ) (U : Over (Spec (.of ℂ))) [LocallyOfFiniteType U.hom]
    (ξ : MarkedMapObject Y.structureMap U.hom n)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hξ : (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op U⟩ ξ)
    (hβ : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) β = 0) :
    ∃! y : U ⟶ B.over,
      ξ.of.obj.map ≫ pullback.fst Y.structureMap U.hom ≫ f.left =
        ξ.of.obj.curve.toBase ≫ y.left := by
  have : IsGrothendieckProjective Y.structureMap :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have : IsGrothendieckProjective B.structureMap :=
    smoothProjectiveComplexVariety_isGrothendieckProjective B
  let θ (T : Over (Spec (.of ℂ))) : pullback Y.structureMap T.hom ⟶
      pullback B.structureMap T.hom :=
    pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
      (by rw [Category.assoc, show f.left ≫ B.structureMap = Y.structureMap from f.w,
        pullback.condition])
  have hs (T) : θ T ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hf (T) : θ T ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left := pullback.lift_fst _ _ _
  let post (T : Over (Spec (.of ℂ))) (η : MarkedMapObject Y.structureMap T.hom n) :
      MarkedMapObject B.structureMap T.hom n :=
    ⟨⟨(PrestableMap.postcompFunctor (n := n) (θ T) (hs T)).obj η.of.obj, η.of.property⟩⟩
  have criterion (V : SmoothProjectiveComplexVariety) [IsGrothendieckProjective V.structureMap]
      (η : MarkedMapObject V.structureMap U.hom n)
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
      (markedMapDegreeObjectProperty V.structureMap n γ).prop ⟨op U⟩ η ↔
      ∀ s : ComplexPoint U, markedMapFibreDegree V.scheme V.structureMap n
        ((markedMapPull V.structureMap n s).obj η) = γ := by
    obtain ⟨loci, -, -, -, hl, -⟩ := arbitraryBaseDescentGlues V.scheme V.structureMap n U η
    have h := arbitraryBaseDescentComparisons V.scheme V.structureMap n U η loci hl
    refine (homologicalDegreeSubstackCondition_iff V.scheme V.structureMap n U η γ).symm.trans
      ((h.2.2.2.2 γ).trans ((h.2.2.1 γ).trans ?_))
    refine forall_congr' fun s => ?_
    have he := complexFiberClass_eq_markedMapFibreDegree V.scheme V.structureMap U n η s
    exact iff_of_eq (congrArg (fun z => z = γ) (he.trans
      (congrArg (markedMapFibreDegree V.scheme V.structureMap n)
        (markedMapSlicePseudofunctor_map_obj V.structureMap n s η))))
  have hz : (markedMapDegreeObjectProperty B.structureMap n 0).prop ⟨op U⟩ (post U ξ) := by
    apply (criterion B _ _).mpr
    intro s
    let T := Over.mk (𝟙 (Spec (.of ℂ)))
    let η := (markedMapPull Y.structureMap n s).obj ξ
    have hp := markedMapFibreDegree_postcomp_hom Y.structureMap B.structureMap
      f.left f.w (θ T) (hs T) (hf T) n η
    have he : markedMapFibreDegree B.scheme B.structureMap n
        ((markedMapPull B.structureMap n s).obj (post U ξ)) =
        markedMapFibreDegree B.scheme B.structureMap n (post T η) := by
      refine markedMapFibreDegree_eq_of_source_curve_iso B.scheme B.structureMap n n
        (η := (markedMapPull B.structureMap n s).obj (post U ξ)) (η' := post T η)
        (Iso.refl _) ?_
      apply Over.OverMorphism.ext
      change 𝟙 _ ≫ (η.of.obj.map ≫ θ T) ≫ pullback.fst B.structureMap T.hom =
        ((markedMapPull B.structureMap n s).obj (post U ξ)).of.obj.map ≫
          pullback.fst B.structureMap T.hom
      rw [Category.id_comp, Category.assoc, hf, ← Category.assoc]
      have a := MarkedMapPrestack.pull_map_fst s ξ
      have b := MarkedMapPrestack.pull_map_fst s (post U ξ)
      refine Eq.trans (congrArg (fun v => v ≫ f.left) a) (Eq.trans ?_ b.symm)
      change (pullback.fst ξ.of.obj.curve.toBase s.left ≫ ξ.of.obj.map ≫
          pullback.fst Y.structureMap U.hom) ≫ f.left =
        pullback.fst ξ.of.obj.curve.toBase s.left ≫ (ξ.of.obj.map ≫ θ U) ≫ pullback.fst B.structureMap U.hom
      rw [Category.assoc, Category.assoc, Category.assoc, hf]
    exact he.trans (hp.trans ((congrArg
      (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f))
      ((criterion Y ξ β).mp hξ s)).trans hβ))
  obtain ⟨y, hy, eq⟩ := degreeZeroFamilyMapFactorsThroughBase B n U (post U ξ) hz
  have fac : ξ.of.obj.map ≫ pullback.fst Y.structureMap U.hom ≫ f.left =
      ξ.of.obj.curve.toBase ≫ y := by
    rw [← hf, ← Category.assoc]
    change (post U ξ).of.obj.map ≫ _ = _
    rw [eq, Category.assoc, pullback.lift_fst]
    rfl
  refine ⟨Over.homMk y hy, fac, ?_⟩
  intro y' hy'
  apply Over.OverMorphism.ext
  let π := ξ.of.obj.curve.toBase
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have : GeometricallyReduced π := AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsIso π.c :=
    (Stacks.AlgebraicGeometry.ProperFlatStructureSheaf.isIso_c_and_isIso_c_of_isPullback π).1
  exact Stacks.AlgebraicGeometry.Scheme.Hom.ext_of_comp_eq_comp π
    (fun _ => inferInstance) (hy'.symm.trans fac)

end HodgeAtoms
