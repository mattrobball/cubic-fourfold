module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_values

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


variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y W : SmoothProjectiveComplexVariety}
  (Z : D[schemeStack Y.scheme]) {k : ℕ} {β : H₂(W)} (i : W.over ⟶ Y.over)
  (x : StackOver.Hom Q M(W,k,β)) (T : PrestableTheory W k β) (μ : T.CurveModel)
  (E : D[Q.X])
  (e : E ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj
    ((R*(fst(T.p,T.q),T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback (T.theory.F.vcomp (schemeStackMap i.left)) (SDM Y.scheme) T.theory.hU).obj Z)))

seal stableMapDMRealization in
/-- Values on a map to the centre use the same pulled markings after composing into the ambient target. -/
theorem bigJFixed_centre_values :
    ∃ v, bigJFixed_model_marks hQ Z i x E v T μ (T.theory.F.vcomp (schemeStackMap i.left)) e := by
  let π : StackInGroupoids.Hom (twoFibreProductStack T.p T.q) M(W,k,β).X := fst(T.p,T.q)
  let H := dmStackDerivedPullback x.left T.theory.hM hQ.1
  let F := T.theory.F.vcomp (schemeStackMap i.left)
  choose r b hm he using bigJFixed_actual_mark μ
  let s (j : Fin k) := pulledCurveSection T.p (r j) (b j)
  let c (j : Fin k) := pulledCurveSection_over T.p (r j) (b j)
  let y (j : Fin k) := value(W,k,β,j).vcomp (schemeStackMap i.left)
  let η (j : Fin k) : Cell(M(W,k,β).X,schemeStack Y.scheme; (s j).vcomp F,y j) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) (s j) T.theory.F (schemeStackMap i.left)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (he j).some (schemeStackMap i.left)
  let v (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (y j),t)) :=
    e.hom ≫ H.map (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π F (s j) (c j) (η j) Z) ≫
      ((dmDerivedPullbackCompIso (y j) x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z
  refine ⟨v, (bigJFixed_model_marks_iff ..).mpr ?_⟩
  intro M₀ U π₀ j
  exact ⟨s j,c j,η j,hm j,fun _ _ => rfl⟩

end HodgeAtoms.Stack
