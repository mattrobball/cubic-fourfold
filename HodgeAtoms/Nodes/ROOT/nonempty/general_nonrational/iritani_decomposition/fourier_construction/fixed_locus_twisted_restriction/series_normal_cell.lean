module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_cell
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
local notation "cen(" F "," n "," d ")" => (⟨Degree(F,n,d),
  HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F n d,
  HilbertGraph.homologicalDegreeComponent_isStack.{0} F n d⟩ : FppfSliceStack base)

/-- A map into a stack over a scheme, followed by the identification given by an equality of
stacks over that scheme, is isomorphic to the same map read with the other stack as target. -/
theorem bigJFixed_eqToHom_left_cell {S : Scheme.{0}} {C D : StackOver S} (e : C = D)
    {Q : StackInGroupoids.{0}} (a : StackInGroupoids.Hom Q D.X) (b : StackInGroupoids.Hom Q C.X)
    (h : HEq a b) :
    Nonempty (Cell(Q,C.X; a.vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left, b)) := by
  subst e
  obtain rfl := eq_of_heq h
  exact ⟨Bicategory.rightUnitor (B := SchPseudofunctor.{0}) a⟩

/-- On a test stack `Q` over a stack `X` with a map `cn` to the stack of stable maps to `F`,
a map `pD` isomorphic to `cn`, followed by the evaluation at a mark, is isomorphic to the map of
`Q` to the stable maps given by the slice map of `cn`, followed by the same evaluation. -/
theorem bigJFixed_series_normal_cell {Q : StackOver base} {F : SmoothProjectiveComplexVariety}
    {n : ℕ} (d : H₂(F)) (X : FppfSliceStack base) (ι : StackOver.Hom Q (OnBase X))
    (cn : StackOver.Hom (OnBase X) (OnBase cen(F,n,d)))
    (pD : StackInGroupoids.Hom (OnBase X).X (OnBase cen(F,n,d)).X)
    (h : Nonempty Cell((OnBase X).X,(OnBase cen(F,n,d)).X;cn.left,pD))
    (e : M(F,n,d) = OnBase cen(F,n,d)) (l : Fin n) :
    Nonempty (Cell(Q.X,schemeStack F.scheme;
      (((ι.left.vcomp pD).vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left).vcomp
        (evaluationProductMorphism F n d).left).vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin n => F.over.hom) l)),
      (atQ(ι,real(X,F,n,d,sliceMapOfStackOverHom (F := X) (H := cen(F,n,d)) cn)) :
        StackOver.Hom Q M(F,n,d)).left.vcomp value(F,n,d,l))) := by
  obtain ⟨c1⟩ := bigJFixed_series_cell (H := cen(F,n,d)) ι cn pD h
  obtain ⟨c2⟩ := bigJFixed_eqToHom_left_cell e (ι.left.vcomp pD) (ι.left.vcomp pD) HEq.rfl
  exact ⟨Bicategory.associator (B := SchPseudofunctor.{0})
      ((ι.left.vcomp pD).vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left)
      (Over.Hom.left (evaluationProductMorphism F n d))
      (schemeStackMap (WidePullback.π (fun _ : Fin n => F.over.hom) l)) ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (c2 ≪≫ c1.symm) value(F,n,d,l)⟩

end HodgeAtoms.Stack
