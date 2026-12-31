module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.comp_triangle.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
open Stack
open AlgebraicTopology.Singular
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

/-- The product evaluation of the stable maps, at a mark, on a family given by a map of
slice stacks: it is the marked point of the family of that map followed by the map to the target. -/
theorem bigJFixed_slice_point (W : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint W.over)) (X : FppfSliceStack S)
    (p : X.val ⟶ Degree(W, n, β)) (T : Scheme.{0})
    (a : (OnBase X).X.toSchPseudofunctor.obj ⟨op T⟩) (i : Fin n) :
    let g := ((Pseudofunctor.CoGrothendieck.map p).obj a.1).fiber.obj.of.obj
    pt (yoneda.obj (schemePower W.over n).left)
      (((evaluationProductMorphism W n β).left.app ⟨op T⟩).toFunctor.obj
        (((real(X,W,n,β,p) : StackOver.Hom (OnBase X) M(W,n,β)).left.app ⟨op T⟩).toFunctor.obj a)) ≫
      WidePullback.π (fun _ : Fin n => W.over.hom) i =
    eqToHom a.2.symm ≫ g.curve.marking i ≫ g.map ≫ pullback.fst W.structureMap a.1.base.hom := by
  intro g
  have h := StackOver.ofSliceMap_obj_val X.property.1
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} W n β) X.property.2
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} W n β) p T a
  refine (stableMapEvaluation_coordinate W n β T _ i).trans ?_
  generalize (((real(X,W,n,β,p) : StackOver.Hom (OnBase X) M(W,n,β)).left.app ⟨op T⟩).toFunctor.obj a) = v at h ⊢
  obtain ⟨v1,v2⟩ := v
  subst h
  rfl

end HodgeAtoms
