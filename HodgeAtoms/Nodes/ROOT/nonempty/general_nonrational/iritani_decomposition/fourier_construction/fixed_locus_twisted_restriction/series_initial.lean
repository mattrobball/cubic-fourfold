module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin.api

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
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z



variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y : SmoothProjectiveComplexVariety}
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (x : StackOver.Hom Q M(F,m,β))
    {B : D[Q.X]} (b : ∀ j (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(F,m,β,i,j),s) → (B ⟶ tg(Y,hQ,complexDual K,s)))
    (H : RelativeDmCotangentPresentation Q.toBase)
    {k : ℕ} {δ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ)) (P : PrestableTheory Y k δ)
    (μ : P.CurveModel) (ρ : Fin k ≃ Fin m)
    {U : D[Q.X]} (w : ∀ j (s : I(Q,Y)),
        Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,δ,𝟙 Y.over,j),s) →
          (U ⟶ tg(Y,hQ,complexDual K,s)))
    (ew : U ≅ (dmStackDerivedPullback g.left P.theory.hM hQ.1).obj
        ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
          ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))
    (j : U ≅ B) (Z : BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) U)

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- Retain the relabelled curve at the centre of the comparison. -/
theorem bigJFixed_series_initial
    (hmarks : bigJFixed_model_marks (Y := Y) (W := Y) (k := k) (β := δ) hQ (complexDual K)
      (𝟙 Y.over) g U w P μ P.theory.F ew)
    (hm : bigJFixed_based_model hQ A φY P g ew (Iso.refl _) Z.t Z.l Z.ψ H Z.p Z.m)
    (he : ∀ l s (ε : Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,δ,𝟙 Y.over,l),s))
        (η : Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(F,m,β,i,ρ l),s)),
        w l s ε = j.hom ≫ b (ρ l) s η) :
    let L := CoGrothendieck.map g.left
    let R := CoGrothendieck.map x.left
    ∀ u : L ⋙ stableMapCurve Y k δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) →
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) →
      (∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1) →
    bigJFixed_series_origin hQ A φY i x b H
      ⟨Z.G,Z.P,Z.p,Z.t,Z.m,Z.l,complexDualMap j.hom ≫ Z.ψ⟩ := by
  intro L R u hb ht hl
  exact (bigJFixed_series_origin_iff ..).mpr
    ⟨k,δ,g,P,μ,ρ,u,hb,ht,hl,U,w,ew,j,Z.ψ,hmarks,hm,rfl,he⟩

end HodgeAtoms.Stack
