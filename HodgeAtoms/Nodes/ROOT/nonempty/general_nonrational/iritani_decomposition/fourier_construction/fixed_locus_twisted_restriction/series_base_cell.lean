module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "base" => Spec (CommRingCat.of ℂ)
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p
local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _ j p

/-- A map from a stack `Q` over the base to the stack of stable maps to `F`, followed by the
evaluation at a mark and by the structure map of `F`, is isomorphic to the structure map of `Q`. -/
theorem bigJFixed_series_base_cell {Q : StackOver base} {F : SmoothProjectiveComplexVariety}
    {n : ℕ} (d : H₂(F)) (x : StackOver.Hom Q M(F,n,d)) (l : Fin n) :
    Nonempty (Cell(Q.X,schemeStack base;
      (x.left.vcomp value(F,n,d,l)).vcomp (schemeStackMap F.structureMap), Q.toBase)) := by
  have h1 : (schemeStackMap (WidePullback.π (fun _ : Fin n => F.over.hom) l)).vcomp
      (schemeStackMap F.structureMap) = schemeStackMap (schemePower F.over n).hom := by
    rw [← schemeStackMap_comp_eq]
    exact congrArg schemeStackMap (WidePullback.π_arrow (fun _ : Fin n => F.over.hom) l)
  have h2 : (Over.Hom.left (evaluationProductMorphism F n d)).vcomp
      (schemeStackMap (schemePower F.over n).hom) = M(F,n,d).toBase := 
      Over.w (evaluationProductMorphism F n d)
  have h3 : x.left.vcomp M(F,n,d).toBase = Q.toBase := Over.w x
  have k1 : Cell(M(F,n,d).X,schemeStack base;
      value(F,n,d,l).vcomp (schemeStackMap F.structureMap), M(F,n,d).toBase) :=
    Bicategory.associator (B := SchPseudofunctor.{0})
      (Over.Hom.left (evaluationProductMorphism F n d))
      (schemeStackMap (WidePullback.π (fun _ : Fin n => F.over.hom) l))
      (schemeStackMap F.structureMap) ≪≫
    eqToIso ((congrArg (fun z => (Over.Hom.left (evaluationProductMorphism F n d)).vcomp z) h1).trans h2)
  exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) x.left value(F,n,d,l)
      (schemeStackMap F.structureMap) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left k1 ≪≫ eqToIso h3⟩

end HodgeAtoms.Stack
