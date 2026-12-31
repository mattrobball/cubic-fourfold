module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.side_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_value_pull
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
    {A : D[Q.X]} {A' : D[B.X]}
    (u₁ : A ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj ((R*(fst(T.p,T.q),T.theory.hM,T.theory.hU)).obj ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z)))
    (u₂ : A' ≅ (dmStackDerivedPullback g.left T.theory.hM hB.1).obj ((R*(fst(T.p,T.q),T.theory.hM,T.theory.hU)).obj ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z)))
    (v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
        (A ⟶
          (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))
    (w : ∀ (j : Fin k) (t : StackInGroupoids.Hom B.X (schemeStack Y.scheme)),
      Cell(B.X,schemeStack Y.scheme; g.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
        (A' ⟶
          (dmStackDerivedPullback t (SDM Y.scheme) hB.1).obj Z))

seal stableMapDMRealization in
/-- The actual marked sections of a side of the product, at one mark. The side
`Q` and the ordered part `B` both map to the stack of stable maps, compatibly
along `l`, and `B` maps to the product `P` along `h`. The value at the mark of a
summand of the sections of `Q`, restricted to the fixed target and pulled back
through `P`, is the value at the mark of the sections of `B` on the pulled back
summand, restricted to the fixed target in the coordinate `pr` of its power. -/
theorem bigJFixed_marked_side_value
    (hv : bigJFixed_model_marks hQ Z i x A v T μ F u₁)
    (hw : bigJFixed_model_marks hB Z i g A' w T μ F u₂)
    -- the product, the fixed target and the coordinate of its power
    {P C : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (hC : IsDeligneMumford C)
    {F₁ : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack F₁) (schemeStack Y.scheme))
    (ev : StackInGroupoids.Hom Q.X (schemeStack F₁)) (y : StackInGroupoids.Hom P Q.X)
    (h : StackInGroupoids.Hom B.X P) (q : StackInGroupoids.Hom P (schemeStack F₁))
    (pr : StackInGroupoids.Hom C (schemeStack F₁)) (uB : StackInGroupoids.Hom B.X C)
    (c₁ : Cell(B.X,Q.X; h.vcomp y,l)) (ε : Cell(P,schemeStack F₁; y.vcomp ev,q))
    (η : Cell(B.X,schemeStack F₁; h.vcomp q,uB.vcomp pr))
    (δ : Cell(B.X,schemeStack F₁; l.vcomp ev,uB.vcomp pr))
    (j : Fin k)
    (ζ : Cell(Q.X,schemeStack Y.scheme;
      x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)),ev.vcomp p))
    (ζ' : Cell(B.X,schemeStack Y.scheme;
      g.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)),(uB.vcomp pr).vcomp p))
    (ηY : Cell(B.X,schemeStack Y.scheme; l.vcomp (ev.vcomp p),(uB.vcomp pr).vcomp p))
    {N₁ : D[schemeStack F₁]}
    (r : (dmStackDerivedPullback p (SDM Y.scheme) (SDM F₁)).obj Z ⟶ N₁)
    {G : D[Q.X]} (R : Retract G A)
    {Z₀ : D[P]} (z : Z₀ ≅ (dmStackDerivedPullback y hQ.1 hP).obj G) :
    let e := (dmStackDerivedPullback l hQ.1 hB.1).mapIso u₁ ≪≫
      (dmEtaleDerivedTriangleComparison x.left l g.left c hQ.1 T.theory.hM hB.1).app _ ≪≫ u₂.symm
    let a := R.i ≫ v j (ev.vcomp p) ζ ≫
      (dmDerivedPullbackCompIso p ev (SDM Y.scheme) (SDM F₁) hQ.1).hom.app Z ≫
        (dmStackDerivedPullback ev (SDM F₁) hQ.1).map r
    (dmStackDerivedPullback h hP hB.1).map (z.hom ≫ (dmStackDerivedPullback y hQ.1 hP).map a ≫
        ((dmDerivedPullbackCompIso ev y (SDM F₁) hQ.1 hP).symm ≪≫
          dmEtaleDerivedTwoMorphism (SDM F₁) hP ε).hom.app N₁) ≫
      (dmEtaleDerivedTriangleComparison q h (uB.vcomp pr) η hP (SDM F₁) hB.1).hom.app N₁ ≫
      (dmDerivedPullbackCompIso pr uB (SDM F₁) hC hB.1).hom.app N₁ =
    ((dmStackDerivedPullback h hP hB.1).mapIso z ≪≫
        (dmEtaleDerivedTriangleComparison y h l c₁ hP hQ.1 hB.1).app G).hom ≫
      ((R.map (dmStackDerivedPullback l hQ.1 hB.1)).trans e.retract).i ≫
      (w j ((uB.vcomp pr).vcomp p) ζ' ≫
        (dmDerivedPullbackCompIso p (uB.vcomp pr) (SDM Y.scheme) (SDM F₁) hB.1).hom.app Z ≫
        (dmDerivedPullbackCompIso pr uB (SDM F₁) hC hB.1).hom.app
          ((dmStackDerivedPullback p (SDM Y.scheme) (SDM F₁)).obj Z)) ≫
      (dmStackDerivedPullback uB hC hB.1).map
        ((dmStackDerivedPullback pr (SDM F₁) hC).map r) := by
  intro e a
  have hm := bigJFixed_model_value_pull hQ hB Z i x g l c T μ F u₁ u₂ v w hv hw j _ _ ζ ζ' ηY
  exact bigJFixed_side_value (SDM Y.scheme) (SDM F₁) hQ.1 hP hB.1 hC p ev y h l q pr uB c₁ ε η δ ηY
    Z r R e (v j (ev.vcomp p) ζ) (w j ((uB.vcomp pr).vcomp p) ζ')
    hm z

end HodgeAtoms.Stack
