module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction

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

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))


variable {Y : SmoothProjectiveComplexVariety} {β β₁ : H₂(Y)} {k n₁ : ℕ}
    {Q D : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (Z : D[schemeStack Y.scheme])
    {P : PrestableTheory Y k β} {P₁ : PrestableTheory Y n₁ β₁}
    (g : StackOver.Hom Q M(Y,k,β)) (x : StackOver.Hom Q M(Y,n₁,β₁))
    (q : StackOver.Hom Q D) (γ : StackOver.Hom D P.base) (a₁ : StackOver.Hom D P₁.base)
    (d : Cell(Q.X, P.B; g.left.vcomp P.p, q.left.vcomp γ.left))
    (e₁ : Cell(Q.X, P₁.B; x.left.vcomp P₁.p, q.left.vcomp a₁.left))
    (j : StackInGroupoids.Hom (twoFibreProductStack a₁.left P₁.q)
      (twoFibreProductStack γ.left P.q))
    (c : Cell(twoFibreProductStack a₁.left P₁.q, D.X;
      pulledCurves a₁.left P₁.q, j.vcomp (pulledCurves γ.left P.q)))
    {A B : D[Q.X]}
    (ew : A ≅ (dmStackDerivedPullback g.left P.theory.hM hQ.1).obj
      ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj Z)))
    (eb : B ≅ (dmStackDerivedPullback x.left P₁.theory.hM hQ.1).obj
      ((R*(fst(P₁.p,P₁.q),P₁.theory.hM,P₁.theory.hU)).obj
        ((dmStackDerivedPullback P₁.theory.F (SDM Y.scheme) P₁.theory.hU).obj Z)))
    (l : A ⟶ B)

/-- Recover the two family squares and the comparison with the restriction to the component. -/
theorem bigJFixed_model_restriction_iff :
    bigJFixed_model_restriction hQ Z g x q γ a₁ d e₁ j c ew eb l ↔
    let π := pulledCurves γ.left P.q
    let πL := pulledCurves a₁.left P₁.q
    let U := twoFibreProductStack q.left π
    let L := twoFibreProductStack q.left πL
    let π₀ : StackInGroupoids.Hom U Q.X := fst(q.left,π)
    let π₁ : StackInGroupoids.Hom L Q.X := fst(q.left,πL)
    let proj : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) M(Y,k,β).X := fst(P.p,P.q)
    let K := pulledFamilyMap P.p P.q q.left g.left γ.left d
    let proj₁ : StackInGroupoids.Hom (twoFibreProductStack P₁.p P₁.q) M(Y,n₁,β₁).X := fst(P₁.p,P₁.q)
    let K₁ := pulledFamilyMap P₁.p P₁.q q.left x.left a₁.left e₁
    let f := K.vcomp P.theory.F
    let f₁ := K₁.vcomp P₁.theory.F
    ∃ (hU : IsDeligneMumford U) (hL : IsDeligneMumford L)
      (sq : TwoCartesianSquareAt (Y := U.toSchPseudofunctor) proj g.left K π₀)
      (sq₁ : TwoCartesianSquareAt (Y := L.toSchPseudofunctor) proj₁ x.left K₁ π₁)
      (ε : Cell(L,schemeStack Y.scheme; (pulledCurvePiece q.left j c).vcomp f,f₁)),
      bigJFixed_coherent_square P.p P.q q.left g.left γ.left d sq ∧
      bigJFixed_coherent_square P₁.p P₁.q q.left x.left a₁.left e₁ sq₁ ∧
      let m := ew.hom ≫ mapBaseChange P.theory.hM P.theory.hU hU (SDM Y.scheme)
        proj P.theory.F K hQ.1 (cartesianSquareCell sq).symm (Iso.refl _) Z
      let m₁ := eb.hom ≫ mapBaseChange P₁.theory.hM P₁.theory.hU hL (SDM Y.scheme)
        proj₁ P₁.theory.F K₁ hQ.1 (cartesianSquareCell sq₁).symm (Iso.refl _) Z
      l ≫ m₁ = m ≫ mapRestriction hQ.1 hU hL (SDM Y.scheme) π₀ f (pulledCurvePiece q.left j c)
        (pulledCurvePiece_over q.left j c) ε Z := Iff.rfl

end HodgeAtoms.Stack
