module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_node_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_base_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_pull
public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms.Stack

set_option quotPrecheck false
attribute [local instance] degreeStableMapProperty_isClosed
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p
local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _ j p
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y F : SmoothProjectiveComplexVariety}
    (K : D[schemeStack Y.scheme]) {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj K ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj K)
    (f : F.over ⟶ Y.over) {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
    (d : H₂(F)) (β : Fin n → H₂(Y)) (total : H₂(Y)) (X : FppfSliceStack base)
    (p : X.val ⟶ Degree(F, m+1, d))
    (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
    (gl : X.val ⟶ Degree(Y, h₀+1, total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 base) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (lift : ∀ (U : Over base) j,
      MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)

seal dmStackDerivedPullback in
/-- On any test stack over an ordered gluing, the attaching marks on the centre
and the arms have common evaluations carrying the action pulled from the fixed target. -/
theorem bigJFixed_class_rank_nodes
    (glued : bigJFixed_isOrderedGluing f u σ d β total X p q gl tag lift)
    (ι : StackOver.Hom Q (OnBase X))
    (l : (dmStackDerivedPullback (schemeStackMap f.left) (SDM Y.scheme) (schemeStack_isDeligneMumford F.scheme)).obj K ⟶
      (dmStackDerivedPullback (schemeStackMap f.left) (SDM Y.scheme) (schemeStack_isDeligneMumford F.scheme)).obj K)
    (hl : bigJFixed_node_action (schemeStack_isDeligneMumford F.scheme) (SDM Y.scheme) hW pr[J,Y] act (actFst (G := J) YS(Y).toBase)
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) K α
      (schemeStackMap f.left) l) :
    ∃ (t : Fin n → I(Q,Y))
      (_L : ∀ j, Cell(Q.X,schemeStack Y.scheme;
        (atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left.vcomp
          ev(F,m+1,d,f,(u j).castSucc),t j))
      (_R : ∀ j, Cell(Q.X,schemeStack Y.scheme;
        (atQ(ι,real(X,Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j,q j)) :
          StackOver.Hom Q M(Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j)).left.vcomp
          ev(Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j,𝟙 Y.over,
            Fin.last (Finset.univ.filter fun a => σ a = u j).card),t j))
      (opZ : ∀ j, (dmStackDerivedPullback (t j) (SDM Y.scheme) hQ.1).obj K ⟶
        (dmStackDerivedPullback (t j) (SDM Y.scheme) hQ.1).obj K),
      (∀ j, bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act (actFst (G := J) YS(Y).toBase)
        (Q.toBase.vcomp (schemeStackMap pt.left)) K α (t j) (opZ j)) := by
  classical
  let xF : StackOver.Hom Q M(F,m+1,d) := atQ(ι,real(X,F,m+1,d,p))
  let rr : Fin n → StackInGroupoids.Hom Q.X (schemeStack F.scheme) :=
    fun j => xF.left.vcomp value(F,m+1,d,(u j).castSucc)
  let cc := fun j => Bicategory.associator (B := SchPseudofunctor.{0}) xF.left
    value(F,m+1,d,(u j).castSucc) (schemeStackMap f.left)
  let ee := fun j => (dmDerivedPullbackCompIso (schemeStackMap f.left) (rr j) (SDM Y.scheme) (schemeStack_isDeligneMumford F.scheme) hQ.1).symm ≪≫
    dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 (cc j)
  have hp := fun j => (Bicategory.associator (B := SchPseudofunctor.{0}) (rr j)
      (schemeStackMap F.structureMap) (schemeStackMap pt.left)).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (bigJFixed_series_base_cell d xF (u j).castSucc).some (schemeStackMap pt.left)
  exact ⟨fun j => xF.left.vcomp ev(F,m+1,d,f,(u j).castSucc), fun j => Iso.refl _,
    fun j => (bigJFixed_series_node_cell f u σ d β total X p q gl tag lift glued ι j).some,
    fun j => (ee j).inv.app K ≫
      (dmStackDerivedPullback (rr j) (schemeStack_isDeligneMumford F.scheme) hQ.1).map l ≫ (ee j).hom.app K,
    fun j => bigJFixed_node_pull (schemeStack_isDeligneMumford F.scheme) (SDM Y.scheme) hW _ _ _ _ K α (schemeStackMap f.left) l hl
      hQ.1 (rr j) (Q.toBase.vcomp (schemeStackMap pt.left)) (hp j) _ (cc j)⟩

end HodgeAtoms.Stack
