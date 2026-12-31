module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

set_option quotPrecheck false
local notation "obj(" X "," T ")" => (StackOver.X X).toSchPseudofunctor.obj ⟨op T⟩
local notation "app(" f "," T ")" => (Pseudofunctor.StrongTrans.app (Over.Hom.left f) ⟨op T⟩).toFunctor
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- A stable family on a nonempty scheme has a represented homology degree and lies in the stable range. -/
theorem qrrRepresentedFamily {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {T : Scheme.{0}} [Nonempty T] (u : obj(M(Y,n,β),T)) :
    (β ≠ 0 ∨ 3 ≤ n) ∧ ∃ c, β ∈ representedStableMapHomologyClasses Y.over c := by
  let B := Over.mk (𝟙 B₀)
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 B₀))
  have he : Nonempty ((degreeStableMapProperty Y n β).prop ⟨op B⟩).FullSubcategory := by
    by_contra! h
    obtain ⟨t⟩ := (inferInstance : Nonempty T)
    exact (stableMap_points_empty_of_no_complex_family Y n β h).false
      (StackPoints.ofObj (X := M(Y,n,β).X) u t)
  constructor
  · by_cases h : β = 0
    · subst β
      exact Or.inr (le_of_not_gt fun hn => (degreeZero_unstable_no_complex_family Y n hn).false he.some)
    · exact Or.inl h
  obtain ⟨ξ⟩ := he
  have : IsGrothendieckProjective Y.structureMap :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let x : GenusZeroStableMap Y.over n β B :=
    ⟨⟨ξ.obj,degreeStableMapProperty_stable ξ.property⟩,
      markedMapDegreeLocus_eq_univ_of_prop Y.scheme Y.structureMap n B ξ.obj β
        (degreeStableMapProperty_degree ξ.property)⟩
  refine ⟨⟨_,markedMapPointImageCycle_mem_effective Y.over.hom n x.toStableMap.obj⟩,?_⟩
  apply representedStableMapHomologyClassesAtArity_subset Y.over n
  exact (mem_representedStableMapHomologyClassesAtArity Y.over n _ β).mpr ⟨x,rfl⟩

/-- Two lifts of the ambient branches to a closed target have equal values at their attaching markings. -/
theorem qrrLiftMatched {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n+1} {I : Finset (Fin n)} {a b : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I a b)
    {x y : H₂(F)} {f : StackOver.Hom M(F,I.card+1,x) M(A,I.card+1,a)}
    {g : StackOver.Hom M(F,Iᶜ.card+2,y) M(A,Iᶜ.card+2,b)}
    (hf : QrrFlowGRRPostcomp j f) (hg : QrrFlowGRRPostcomp j g)
    {T : Scheme.{0}} (w : obj(D.U,T))
    {u : obj(M(F,I.card+1,x),T)} {v : obj(M(F,Iᶜ.card+2,y),T)}
    (hu : app(f,T).obj u ≅ app(D.left,T).obj w)
    (hv : app(g,T).obj v ≅ app(D.right,T).obj w) :
    Nonempty (((ev(F,I.card+1,x,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj u ≅
      ((ev(F,Iᶜ.card+2,y,0)).app ⟨op T⟩).toFunctor.obj v) := by
  obtain ⟨c⟩ := D.matched.twoCell
  let e := ((ev(A,I.card+1,a,Fin.last I.card)).app ⟨op T⟩).toFunctor.mapIso hu ≪≫
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op T⟩)).app w ≪≫
      ((ev(A,Iᶜ.card+2,b,0)).app ⟨op T⟩).toFunctor.mapIso hv.symm
  refine ⟨eqToIso ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj F.scheme) (op T)).injective ?_)⟩
  apply (cancel_mono j.left).mp
  exact (qrrFlowGRRPostcomp_evaluation hf _ T u).trans
    ((congrArg (pt (yoneda.obj A.scheme) (T := T)) (eq_of_hom_schemeFibre e.hom)).trans
      (qrrFlowGRRPostcomp_evaluation hg _ T v).symm)

end HodgeAtoms
