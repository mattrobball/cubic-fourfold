module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_arrow_square

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
open CategoryTheory.Bicategory

open TauCeti.AlgebraicGeometry.Spaces
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β



variable {Y : SmoothProjectiveComplexVariety} {β β₁ : H₂(Y)} {k n₁ : ℕ}
    {Q D : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (AX : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φY : K ≅ AX.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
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
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))
    (eb : B ≅ (dmStackDerivedPullback x.left P₁.theory.hM hQ.1).obj
      ((R*(fst(P₁.p,P₁.q),P₁.theory.hM,P₁.theory.hU)).obj
        ((dmStackDerivedPullback P₁.theory.F (SDM Y.scheme) P₁.theory.hU).obj (complexDual K))))
    (l : A ⟶ B)

    (hD : IsAlgebraicStack D.X) (R : RelativeDmCotangentPresentation q.left)
    (χ : complexDual A ⟶ R.cotangentObject hQ.1 hD)
    (χ₁ : complexDual B ⟶ R.cotangentObject hQ.1 hD)

include hK in
seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- The obstruction arrows over the common base agree after dualizing
the restriction on sections for that cut. -/
theorem bigJFixed_common_arrow_square
    (ha : bigJFixed_common_arrow hQ AX φY P g ew q γ d hD R χ)
    (hb : bigJFixed_common_arrow hQ AX φY P₁ x eb q a₁ e₁ hD R χ₁)
    (hr : bigJFixed_model_restriction hQ (complexDual K) g x q γ a₁ d e₁ j c ew eb l) :
    complexDualMap l ≫ χ = χ₁ := by
  obtain ⟨G,ψ,hψ,rfl⟩ := (bigJFixed_common_arrow_iff ..).mp ha
  obtain ⟨G₁,ψ₁,hψ₁,rfl⟩ := (bigJFixed_common_arrow_iff ..).mp hb
  exact bigJFixed_test_arrow_square hQ AX hK φY g x q γ a₁ d e₁ j c ew eb l G G₁ ψ ψ₁ hψ hψ₁ hr hD R

end HodgeAtoms.Stack
