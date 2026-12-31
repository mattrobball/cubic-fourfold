module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_value_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.value_paste
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism
set_option cleanup.letToHave false
variable
    {Q B : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (hB : IsSeparatedDMFiniteType B)
    {Y W : SmoothProjectiveComplexVariety}
    (Z : D[schemeStack Y.scheme]) {k : ℕ} {β : H₂(W)} (i : W.over ⟶ Y.over)
    (x : StackOver.Hom Q M(W,k,β)) (g : StackOver.Hom B M(W,k,β))
    (l : StackInGroupoids.Hom B.X Q.X) (c : Cell(B.X,M(W,k,β).X; l.vcomp x.left,g.left))
    (T : PrestableTheory W k β) (μ : T.CurveModel)
    (F : StackInGroupoids.Hom (twoFibreProductStack T.p T.q) (schemeStack Y.scheme))
    {A : D[Q.X]} {B₀ : D[B.X]}
      (u₁ : A ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj ((R*(fst(T.p,T.q),T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z)))
      (u₂ : B₀ ≅ (dmStackDerivedPullback g.left T.theory.hM hB.1).obj ((R*(fst(T.p,T.q),T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z)))
    (v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
        (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))
      (w : ∀ (j : Fin k) (t : StackInGroupoids.Hom B.X (schemeStack Y.scheme)),
      Cell(B.X,schemeStack Y.scheme; g.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
        (B₀ ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hB.1).obj Z))

seal stableMapDMRealization in
/-- The evaluation of a marked section commutes with the prescribed
comparison of pulled section complexes, even with different models of the marking. -/
theorem bigJFixed_model_value_pull :
    bigJFixed_model_marks hQ Z i x A v T μ F u₁ →
    bigJFixed_model_marks hB Z i g (B₀) w T μ F u₂ →
    ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (u : StackInGroupoids.Hom B.X (schemeStack Y.scheme))
      (a : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)),t))
      (b : Cell(B.X,schemeStack Y.scheme; g.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)),u))
      (d : Cell(B.X,schemeStack Y.scheme; l.vcomp t,u)),
      (dmStackDerivedPullback l hQ.1 hB.1).map (v j t a) ≫ (dmEtaleDerivedTriangleComparison t l u d hQ.1 (SDM Y.scheme) hB.1).hom.app Z =
        ((dmStackDerivedPullback l hQ.1 hB.1).mapIso u₁ ≪≫
          (dmEtaleDerivedTriangleComparison x.left l g.left c hQ.1 T.theory.hM hB.1).app _ ≪≫
          u₂.symm).hom ≫ w j u b := by
  intro hv hw j t u a b d
  obtain ⟨s,c₁,η,hs,h₁⟩ := (bigJFixed_model_marks_iff hQ Z i x _ v T μ F u₁).mp hv j
  obtain ⟨r,c₂,ε,hr,h₂⟩ := (bigJFixed_model_marks_iff hB Z i g _ w T μ F u₂).mp hw j
  have eq := bigJFixed_model_value_unique T μ j Z F s r c₁ c₂ η ε hs hr
  erw [Iso.trans_hom,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,Category.assoc]
  erw [h₁ t a,h₂ u b,eq,Functor.map_comp,Category.assoc,u₂.inv_hom_id_assoc]
  refine congrArg (fun z => (dmStackDerivedPullback l hQ.1 hB.1).map u₁.hom ≫ z) ?_
  exact bigJFixed_value_paste (SDM Y.scheme) T.theory.hM hQ.1 hB.1 _ x.left l g.left
    t u c a d b Z (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) (fst(T.p,T.q)) F r c₂ ε Z)

end HodgeAtoms.Stack
