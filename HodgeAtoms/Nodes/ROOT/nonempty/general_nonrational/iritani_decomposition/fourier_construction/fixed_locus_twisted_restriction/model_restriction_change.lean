module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction.api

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


seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- Express a restriction in the pullbacks of the two specified
section complexes, with identity identifications on those pullbacks. -/
theorem bigJFixed_model_restriction_change
    (hr : bigJFixed_model_restriction hQ Z g x q γ a₁ d e₁ j c ew eb l) :
    bigJFixed_model_restriction hQ Z g x q γ a₁ d e₁ j c (Iso.refl _) (Iso.refl _)
      (ew.inv ≫ l ≫ eb.hom) := by
  obtain ⟨hU,hL,sq,sq₁,ε,hs,hs₁,hl⟩ := (bigJFixed_model_restriction_iff ..).mp hr
  refine (bigJFixed_model_restriction_iff ..).mpr ⟨hU,hL,sq,sq₁,ε,hs,hs₁,?_⟩
  have conj {A B C D X Y : D[Q.X]} (u : A ≅ C) (v : B ≅ D) (l : A ⟶ B)
      {m : C ⟶ X} {n : D ⟶ Y} {f : X ⟶ Y}
      (e : l ≫ v.hom ≫ n = (u.hom ≫ m) ≫ f) :
      (u.inv ≫ l ≫ v.hom) ≫ (Iso.refl D).hom ≫ n = ((Iso.refl C).hom ≫ m) ≫ f := by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.id_comp, Category.assoc,
      Category.assoc, e, Category.assoc, u.inv_hom_id_assoc]
  exact conj ew eb l hl

end HodgeAtoms.Stack
