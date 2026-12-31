module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_node
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling_base
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
open AlgebraicTopology.Singular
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
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p
local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ j p

/-- On a test stack over an ordered gluing, the evaluation of arm `j` at its last mark is
isomorphic to the evaluation of the centre at the mark where the arm is attached, followed by
the inclusion. -/
theorem bigJFixed_series_node_cell {Q : StackOver S} {Y F : SmoothProjectiveComplexVariety}
    (f : F.over ⟶ Y.over) {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
    (d : H₂(F)) (β : Fin n → H₂(Y)) (total : H₂(Y)) (X : FppfSliceStack S)
    (p : X.val ⟶ Degree(F, m+1, d))
    (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
    (gl : X.val ⟶ Degree(Y, h₀+1, total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (lift : ∀ (U : Over S) j,
      MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (glued : bigJFixed_isOrderedGluing f u σ d β total X p q gl tag lift)
    (ι : StackOver.Hom Q (OnBase X)) (j : Fin n) :
    Nonempty (Cell(Q.X,schemeStack Y.scheme;
      (atQ(ι,real(X,Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j,q j)) :
        StackOver.Hom Q M(Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j)).left.vcomp
        ev(Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j,𝟙 Y.over,
          Fin.last (Finset.univ.filter fun a => σ a = u j).card),
      (atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left.vcomp
        ev(F,m+1,d,f,(u j).castSucc))) := by
  refine ⟨schemeStackStrongTransIso ?_⟩
  intro V w
  rcases V with ⟨V⟩
  cases V with | op T =>
  let a : (OnBase X).X.toSchPseudofunctor.obj ⟨op T⟩ := (ι.left.app ⟨op T⟩).toFunctor.obj w
  have sA := bigJFixed_slice_point Y ((Finset.univ.filter fun a => σ a = u j).card+1) (β j) X (q j) T a
    (Fin.last (Finset.univ.filter fun a => σ a = u j).card)
  have sF := bigJFixed_slice_point F (m+1) d X p T a (u j).castSucc
  have nd := bigJFixed_ordered_node f u σ d β total X p q gl tag lift glued a.1 j
  have e1 := congrArg (· ≫ Over.Hom.left (𝟙 Y.over)) sA
  have e2 := congrArg (· ≫ f.left) sF
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine (Category.comp_id _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (eqToHom a.2.symm ≫ ·) ?_
  refine nd.symm.trans ?_
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack
