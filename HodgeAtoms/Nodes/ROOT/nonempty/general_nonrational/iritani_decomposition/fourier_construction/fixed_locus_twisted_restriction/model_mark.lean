module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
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

set_option cleanup.letToHave false

/-- A single change of base computes every marked value on the local curve. -/
theorem bigJFixed_model_mark
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y W : SmoothProjectiveComplexVariety}
  (Z : D[schemeStack Y.scheme]) (hZ : IsBundleComplex Z) {k : ℕ} {β : H₂(W)} (i : W.over ⟶ Y.over)
  (x : StackOver.Hom Q M(W,k,β))
  (E : D[Q.X])
  (v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
      (E ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))
  (T : PrestableTheory W k β) :
  let M₀ := M(W,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∀ (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
  (e : E ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj
    ((R*(π,T.theory.hM,T.theory.hU)).obj ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z))),
  ∀ {V : StackInGroupoids.{0}} (hV : IsDeligneMumford V)
    (p : StackInGroupoids.Hom V Q.X) (L : StackInGroupoids.Hom V U)
    (sq : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π x.left L p)
    (G : StackInGroupoids.Hom V (schemeStack Y.scheme)) (_ε : Cell(V,schemeStack Y.scheme; L.vcomp F,G)),
  ∃ u : E ≅ (R*(p,hQ.1,hV)).obj ((dmStackDerivedPullback G (SDM Y.scheme) hV).obj Z),
  ∀ j : Fin k,
  let y := value(W,k,β,j).vcomp (schemeStackMap i.left)
  ∀ (s : StackInGroupoids.Hom M₀ U)
    (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π))
    (η : Cell(M₀,schemeStack Y.scheme; s.vcomp F, y)),
    (∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
    v j t ζ = e.hom ≫ (dmStackDerivedPullback x.left T.theory.hM hQ.1).map
      (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π F s c η Z) ≫
      ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z) →
    ∀ (r : StackInGroupoids.Hom Q.X V)
    (d : Cell(Q.X,Q.X; Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor, r.vcomp p))
    (κ : Cell(Q.X,U; r.vcomp L, x.left.vcomp s))
    (_hπ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d x.left ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) r p x.left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r (cartesianSquareCell sq).symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) r L π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) x.left).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) x.left s π).symm)
    (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t))
    (η' : Cell(Q.X,schemeStack Y.scheme; r.vcomp G,t)),
    v j t ζ = u.hom ≫ mapValue hQ.1 hV (SDM Y.scheme) p G r d η' Z := by
  intro M₀ U π F e V hV p L sq G ε
  have hbc := (mapBaseChange_isIso T.theory.hM T.theory.hU hQ.1 hV
    (bigJFixed_universal_nodal T) F sq ε hZ).1
  refine ⟨e ≪≫ @asIso _ _ _ _ _ hbc,?_⟩
  intro j y s c η hv r d κ hπ t ζ η'
  refine (hv t ζ).trans ?_
  have h := mapValue_baseChange T.theory.hM T.theory.hU hQ.1 hV (SDM Y.scheme)
    π F L (cartesianSquareCell sq).symm ε s c r d κ hπ η η' ζ (schemeStack_cell_eq _ _) Z
  exact (congrArg (fun f => e.hom ≫ f) h).trans (Category.assoc e.hom _ _).symm

end HodgeAtoms.Stack
