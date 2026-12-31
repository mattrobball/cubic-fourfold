module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_arrow_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_cut_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction_change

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

    (G : RelativeDmCotangentPresentation (g.left.vcomp P.p))
    (G₁ : RelativeDmCotangentPresentation (x.left.vcomp P₁.p))
    (ψ : complexDual A ⟶ G.cotangentObject hQ.1 P.theory.hB)
    (ψ₁ : complexDual B ⟶ G₁.cotangentObject hQ.1 P₁.theory.hB)

include hK in
seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- The dual of the prescribed component restriction fits into the
obstruction square over the common curve base. -/
theorem bigJFixed_test_arrow_square
    (p : bigJFixed_test_arrow hQ AX φY P g ew G ψ)
    (p₁ : bigJFixed_test_arrow hQ AX φY P₁ x eb G₁ ψ₁)
    (hr : bigJFixed_model_restriction hQ (complexDual K) g x q γ a₁ d e₁ j c ew eb l)
    (hD : IsAlgebraicStack D.X) (R : RelativeDmCotangentPresentation q.left) :
    complexDualMap l ≫ ψ ≫ bigJFixed_loop_map (X := Q.X) (C := P.B) (D := D.X)
        (p := g.left.vcomp P.p) (q := q.left) hQ.1 P.theory.hB hD γ.left
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp P.p)) ≪≫ d) G R =
      ψ₁ ≫ bigJFixed_loop_map (X := Q.X) (C := P₁.B) (D := D.X)
        (p := x.left.vcomp P₁.p) (q := q.left) hQ.1 P₁.theory.hB hD a₁.left
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (x.left.vcomp P₁.p)) ≪≫ e₁) G₁ R := by
  obtain ⟨Θ,hχ,hΘ,h⟩ := bigJFixed_test_arrow_factor hQ AX φY P g ew G ψ q γ d hD R p
  obtain ⟨Θ₁,hχ₁,hΘ₁,h₁⟩ := bigJFixed_test_arrow_factor hQ AX φY P₁ x eb G₁ ψ₁ q a₁ e₁ hD R p₁
  have orig := bigJFixed_model_restriction_change hQ (complexDual K) g x q γ a₁ d e₁ j c ew eb l hr
  exact bigJFixed_dual_cut_factor ew eb l h h₁
    (bigJFixed_model_morphism P P₁ q g x γ a₁ d e₁ hQ hD R AX hK φY Θ Θ₁ hΘ hΘ₁
      hχ hχ₁ j c _ orig)

end HodgeAtoms.Stack
