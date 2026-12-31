module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction.api

public section

set_option autoImplicit false
set_option cleanup.letToHave false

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


/-- The two relative obstruction morphisms agree over the common base after the dual of the actual restriction of sections. -/
theorem bigJFixed_model_morphism {Y : SmoothProjectiveComplexVariety} {k n : ℕ} {β α : H₂(Y)}
    (P : PrestableTheory Y k β) (P₁ : PrestableTheory Y n α) {Q D : StackOver base}
    (q : StackOver.Hom Q D) (g : StackOver.Hom Q M(Y,k,β)) (x : StackOver.Hom Q M(Y,n,α))
    (γ : StackOver.Hom D P.base) (a : StackOver.Hom D P₁.base)
    (d : Cell(Q.X,P.B;g.left.vcomp P.p,q.left.vcomp γ.left))
    (e : Cell(Q.X,P₁.B;x.left.vcomp P₁.p,q.left.vcomp a.left))
    (hQ : IsSeparatedDMFiniteType Q) (hD : IsAlgebraicStack D.X)
    (R : RelativeDmCotangentPresentation q.left)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack) :
    let Z := complexDual K
    let proj : St (twoFibreProductStack P.p P.q) ⟶ St M(Y,k,β).X := fst(P.p,P.q)
    let proj₁ : St (twoFibreProductStack P₁.p P₁.q) ⟶ St M(Y,n,α).X := fst(P₁.p,P₁.q)
    let W := (R*(proj,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj Z)
    let W₁ := (R*(proj₁,P₁.theory.hM,P₁.theory.hU)).obj
      ((dmStackDerivedPullback P₁.theory.F (SDM Y.scheme) P₁.theory.hU).obj Z)
    let H := dmStackDerivedPullback g.left P.theory.hM hQ.1
    let H₁ := dmStackDerivedPullback x.left P₁.theory.hM hQ.1
    let C := twoFibreProductStack γ.left P.q
    let C₁ := twoFibreProductStack a.left P₁.q
    let π := pulledCurves γ.left P.q
    let πL := pulledCurves a.left P₁.q
    ∀ (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅ complexDual W)
      (Θ₁ : DerivedCategory.Q.obj P₁.theory.pot.resolution ≅ complexDual W₁),
    bigJFixed_curve_recovery P.theory A φY Θ →
    bigJFixed_curve_recovery P₁.theory A φY Θ₁ →
    ∀ (hχ : IsIso (dualPullback P.theory.hM hQ.1 g.left W))
      (hχ₁ : IsIso (dualPullback P₁.theory.hM hQ.1 x.left W₁))
      (i : St C₁ ⟶ St C) (c : Cell(C₁,D.X;πL,i.vcomp π))
      (l : H.obj W ⟶ H₁.obj W₁),
    bigJFixed_model_restriction hQ Z g x q γ a d e i c (Iso.refl _) (Iso.refl _) l →
    complexDualMap l ≫ @inv _ _ _ _ (dualPullback P.theory.hM hQ.1 g.left W) hχ ≫
      H.map (Θ.inv ≫ P.theory.pot.morphism) ≫
        (RelativeDmCotangentDescent P.theory.hM hQ.1 P.theory.hB hD P.p q.left g.left γ.left d P.theory.pot.presentation R).val =
    @inv _ _ _ _ (dualPullback P₁.theory.hM hQ.1 x.left W₁) hχ₁ ≫
      H₁.map (Θ₁.inv ≫ P₁.theory.pot.morphism) ≫
        (RelativeDmCotangentDescent P₁.theory.hM hQ.1 P₁.theory.hB hD P₁.p q.left x.left a.left e P₁.theory.pot.presentation R).val := by
  intro Z proj proj₁ W W₁ H H₁ C C₁ π πL Θ Θ₁ hΘ hΘ₁ hχ hχ₁ i c l hr
  obtain ⟨hU,hL,sq,sq₁,ε,hs,hs₁,hl⟩ := (bigJFixed_model_restriction_iff ..).mp hr
  exact bigJFixed_piece_morphism P P₁ q g x γ a d e hQ hD R A hK φY Θ Θ₁ hΘ hΘ₁
    hU hL sq sq₁ hs hs₁ hχ hχ₁ i c ε l hl

end HodgeAtoms.Stack
