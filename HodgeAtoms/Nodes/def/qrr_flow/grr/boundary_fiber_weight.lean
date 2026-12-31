module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.fibre_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HilbertGraph
set_option backward.isDefEq.respectTransparency false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- For a fixed homology class the degree of a target line bundle is independent of the family
and geometric point. -/
theorem qrrFiberDegreeFixed (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : H₂(Y)) (H : InvertibleSheaf Y.scheme) :
    ∃ d : ℤ, ∀ (T : Over (Spec (.of ℂ))) (ξ : MarkedMapObject Y.structureMap T.hom n),
      (degreeStableMapProperty Y n β).prop ⟨op T⟩ ξ →
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      fiberEulerDegree ξ.of.obj.curve.toBase
        (ξ.of.obj.map ≫ pullback.fst Y.structureMap T.hom) H K s = d := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
  let : SecondCountableTopology (ComplexPoint Y.over) :=
    @ComplexPoint.secondCountableTopology Y.over _ _
      (SmoothOfRelativeDimension.smooth hd.choose Y.over.hom)
  let X := TopCat.of (ComplexPoint Y.over)
  let c := algebraicLineBundleFirstChernClass Y.over hd.choose H
  refine ⟨(X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom c)).hom
    (IntegralKronecker.homologyComparison X 2 β), ?_⟩
  intro T ξ h K _ _ s
  let t : Over.mk (s ≫ T.hom) ⟶ T := Over.homMk s
  let η := ((markedMapSlicePseudofunctor Y.structureMap n).map t.op.toLoc).toFunctor.obj ξ
  have := degreeStableMapProperty_isClosed Y n β
  have hη : (degreeStableMapProperty Y n β).prop ⟨op (Over.mk (s ≫ T.hom))⟩ η :=
    Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj (P := degreeStableMapProperty Y n β)
      h t.op.toLoc
  let : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hp := fiberEulerDegree_markedMapPull_iso Y.structureMap (n := n) t ξ η (Iso.refl _) H K
    (𝟙 (Spec (.of K)))
  rw [Category.id_comp] at hp
  exact hp.symm.trans (stableMap_fibre_eulerDegree_eq_kronecker Y n β H K _ η
    ((homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap n _ η β).mpr
      (degreeStableMapProperty_degree hη)))

/-- The weight on each component of a geometric fibre is strictly positive. -/
theorem qrrFiberWeightPositive (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : H₂(Y)) (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1)
    [AlgebraicGeometry.IsClosedImmersion i.left]
    (T : Over (Spec (.of ℂ))) (ξ : MarkedMapObject Y.structureMap T.hom n)
    (h : (degreeStableMapProperty Y n β).prop ⟨op T⟩ ξ)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left) :
    let C := (ξ.of.obj.pullback s).curve
    let p := pullback.fst ξ.of.obj.curve.toBase s
    let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap T.hom
    let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
    let L := (InvertibleSheaf.pullback (p ≫ f)).obj H
    ∀ v : irreducibleComponents C.total,
      let x := v.property.1.genericPoint
      let g := C.total.fromSpecResidueField x
      letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ C.toBase⟩
      0 < (-2 : ℤ) + HodgeAtoms.specialPointCount C x +
        3 * ((InvertibleSheaf.pullback g.fromNormalization).obj L).eulerDegree K := by
  let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  obtain ⟨d, hd⟩ := qrrFiberDegreeFixed Y n β H
  have : Nonempty T.left := ⟨s (IsLocalRing.closedPoint K)⟩
  have ht := (stableMapPolarization_fiberDegree n d Y N i T ξ (degreeStableMapProperty_stable h)
    ξ.of.property (hd T ξ h)).2.2 K s
  dsimp only
  intro v
  obtain ⟨_, _, hdeg, hpos⟩ := ht.2.2 v.val v.property
  have key := lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (hpos.trans hdeg.le)
  simp only [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp] at key ⊢
  exact key
end HodgeAtoms
