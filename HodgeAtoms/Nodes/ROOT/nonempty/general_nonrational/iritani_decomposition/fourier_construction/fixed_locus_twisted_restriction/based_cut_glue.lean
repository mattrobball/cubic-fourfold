module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.joint_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_cut.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_recell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_arrow_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_pair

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



open Opposite CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped MonoidalCategory ZeroObject
local notation "Ground" => Spec (CommRingCat.of ℂ)
attribute [local irreducible] stackFiniteLocallyFree_toEtale

variable {Y : SmoothProjectiveComplexVariety}
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {k : ℕ} {β : H₂(Y)} (P : PrestableTheory Y k β) (g : StackOver.Hom Q M(Y,k,β))
    {U : D[Q.X]}
    (ew : U ≅ (dmStackDerivedPullback g.left P.theory.hM hQ.1).obj
      ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))
    (v : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p))
    {G D₀ : D[Q.X]} (t : G ⟶ D₀) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    {n₁ : ℕ} {β₁ : H₂(Y)} (P₁ : PrestableTheory Y n₁ β₁) (x : StackOver.Hom Q M(Y,n₁,β₁))
    {B₁ : D[Q.X]}
    (eb : B₁ ≅ (dmStackDerivedPullback x.left P₁.theory.hM hQ.1).obj
      ((R*(fst(P₁.p,P₁.q),P₁.theory.hM,P₁.theory.hU)).obj
        ((dmStackDerivedPullback P₁.theory.F (SDM Y.scheme) P₁.theory.hU).obj (complexDual K))))
    (v₁ : Cell(Q.X,P₁.B;x.left.vcomp P₁.p,x.left.vcomp P₁.p))
    {G₁ D₁ : D[Q.X]} (t₁ : G₁ ⟶ D₁) (l₁ : G₁ ⟶ G₁) (ψ₁ : complexDual B₁ ⟶ G₁)
    {n₂ : ℕ} {β₂ : H₂(Y)} (P₂ : PrestableTheory Y n₂ β₂) (y : StackOver.Hom Q M(Y,n₂,β₂))
    {B₂ : D[Q.X]}
    (ec : B₂ ≅ (dmStackDerivedPullback y.left P₂.theory.hM hQ.1).obj
      ((R*(fst(P₂.p,P₂.q),P₂.theory.hM,P₂.theory.hU)).obj
        ((dmStackDerivedPullback P₂.theory.F (SDM Y.scheme) P₂.theory.hU).obj (complexDual K))))
    (v₂ : Cell(Q.X,P₂.B;y.left.vcomp P₂.p,y.left.vcomp P₂.p))
    {G₂ D₂ : D[Q.X]} (t₂ : G₂ ⟶ D₂) (l₂ : G₂ ⟶ G₂) (ψ₂ : complexDual B₂ ⟶ G₂)
    {D : StackOver base} (q : StackOver.Hom Q D) (γ : StackOver.Hom D P.base)
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    (μ : P.CurveModel) (μ₁ : P₁.CurveModel) (μ₂ : P₂.CurveModel)
    (a₁ : StackOver.Hom D P₁.base) (a₂ : StackOver.Hom D P₂.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, P₁.B; x.left.vcomp P₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, P₂.B; y.left.vcomp P₂.p, q.left.vcomp a₂.left))
    (d : Cell(Q.X, P.B; g.left.vcomp P.p, q.left.vcomp γ.left))
    (N : OneNodeFamily (pulledCurves γ.left P.q) (pulledCurves a₁.left P₁.q) (pulledCurves a₂.left P₂.q))
    (hD : SmoothAlgebraicStackOfDimension D ((n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3)))
    (η : Cell(Q.X,D.X;q.left,q.left))
    (B : RelativeDmCotangentPresentation Q.toBase)
    (p : B.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G)
    (p₁ : B.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G₁)
    (p₂ : B.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G₂)
    (m : D₀ ⟶ (B.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧)
    (m₁ : D₁ ⟶ (B.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧)
    (m₂ : D₂ ⟶ (B.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧)
    (a : U ⟶ B₁) (b : U ⟶ B₂)
    (pt : Over.mk (𝟙 Ground) ⟶ (splitTorusOver Ground (ULift.{0} (Fin 1))).X)
    (hpt : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map pt.left.op) (splitTorusMonomial Ground v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (A₁ A₂ : StackFiniteLocallyFreeModule Q.X) (κ : Fin 1 →₀ ℤ)

include hD hpt in
seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- The given joint cut and its sections yield the comparison with absolute maps. -/
theorem bigJFixed_based_cut_glue
    (hK : IsBundleComplex K)
    (cart : IsTwoCartesian a₁.left a₂.left P₁.base.toBase P₂.base.toBase)
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel)
      (m₂ := μ₂.toCurveStackModel) H)
    (hd : d ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η γ.left = v ≪≫ d)
    (he₁ : e₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η a₁.left = v₁ ≪≫ e₁)
    (he₂ : e₂ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η a₂.left = v₂ ≪≫ e₂)
    (hm : bigJFixed_based_model hQ A φY P g ew v t l ψ B p m)
    (hm₁ : bigJFixed_based_model hQ A φY P₁ x eb v₁ t₁ l₁ ψ₁ B p₁ m₁)
    (hm₂ : bigJFixed_based_model hQ A φY P₂ y ec v₂ t₂ l₂ ψ₂ B p₂ m₂)
    (ha : bigJFixed_model_restriction hQ (complexDual K) g x q γ a₁ d e₁ N.l N.overL ew eb a)
    (hb : bigJFixed_model_restriction hQ (complexDual K) g y q γ a₂ d e₂ N.r N.overR ew ec b)
    (s₁' : BigJFixedSurvivor (x.left.vcomp P₁.p) v₁ μ₁.b i₁ A₁ (fun _ _ => 1))
    (s₂' : BigJFixedSurvivor (y.left.vcomp P₂.p) v₂ μ₂.b i₂ A₂ (fun R u =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap pt.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial Ground κ))) :
    let V₀ := fun (M : StackFiniteLocallyFreeModule Q.X) =>
      (SheafOfModules.restrictScalars (structureSheafComparison Q.X).hom).obj
        (stackFiniteLocallyFree_toEtale M)
    bigJFixed_based_cut (Q := Q.X) (I := Fin 1 →₀ ℤ)
      (fun ι X => derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap pt.left)) ι) X)
      (fun ι => ((DerivedCategory.singleFunctor _ 0).obj
        (if ι = κ then V₀ A₁ ⊗ V₀ A₂ else 0))⟦(1 : ℤ)⟧)
      p t l ψ p₁ t₁ l₁ ψ₁ t₂ l₂ ψ₂ m₂ a b := by
  have eQ : Cell(Q.X,schemeStack base;
      (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp Q.toBase,q.left.vcomp D.toBase) :=
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) Q.toBase) ≪≫
      eqToIso (Over.w q).symm
  have cut := bigJFixed_joint_transition (T := P) (T₁ := P₁) (T₂ := P₂)
    (γ := γ) (a₁ := a₁) (a₂ := a₂) (i₁ := i₁) (i₂ := i₂) (e := e)
    hQ.1 g q d μ μ₁ μ₂ hD cart H N gl pt hpt η
    e₁ e₂ v₁ v₂ he₁ he₂ A₁ A₂ κ s₁' s₂'
  refine cut.elim fun E cut => cut.elim fun F cut => cut.elim fun G' cut =>
    cut.elim fun R cut => cut.elim fun U' cut => cut.elim fun V cut =>
    cut.elim fun W cut => cut.elim fun r cut => ?_
  obtain ⟨ea,ef,ht,hl,ho,hp⟩ := bigJFixed_based_recell hQ A φY P g ew v t l ψ B p m
    q γ d hD.1 R η eQ hm hd F G' U' W cut.1
  obtain ⟨j,c₁,c₂,hj,hl₁,hl₂,ho₁,ho₂,hp₁,ext⟩ := bigJFixed_based_pair
    hQ A φY P₁ x eb v₁ t₁ l₁ ψ₁ P₂ y ec v₂ t₂ l₂ ψ₂ q a₁ a₂ e₁ e₂ hD R η
    B p₁ m₁ p₂ m₂ eQ cart hm₁ hm₂ he₁ he₂ _ V cut.2.1
  have lft := bigJFixed_common_arrow_square hQ A hK φY g x q γ a₁ d e₁
    N.l N.overL ew eb a hD.1 R _ _ ho ho₁ ha
  have rgt := bigJFixed_common_arrow_square hQ A hK φY g y q γ a₂ d e₂
    N.r N.overR ew ec b hD.1 R _ _ ho ho₂ hb
  exact (bigJFixed_based_cut_iff ..).mpr
    ⟨_,_,_,_,ea,ef,_,_,_,_,_,r,j,c₁,c₂,ht,hl,cut.2.2.2,hj,hl₁,hl₂,lft,rgt,hp.trans hp₁.symm,ext⟩

end HodgeAtoms.Stack
