module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.joint_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_cut_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_cut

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
    {n₁ : ℕ} {β₁ : H₂(Y)} (P₁ : PrestableTheory Y n₁ β₁) (x : StackOver.Hom Q M(Y,n₁,β₁))
    {B₁ : D[Q.X]}
    (eb : B₁ ≅ (dmStackDerivedPullback x.left P₁.theory.hM hQ.1).obj
      ((R*(fst(P₁.p,P₁.q),P₁.theory.hM,P₁.theory.hU)).obj
        ((dmStackDerivedPullback P₁.theory.F (SDM Y.scheme) P₁.theory.hU).obj (complexDual K))))
    (v₁ : Cell(Q.X,P₁.B;x.left.vcomp P₁.p,x.left.vcomp P₁.p))
    {n₂ : ℕ} {β₂ : H₂(Y)} (P₂ : PrestableTheory Y n₂ β₂) (y : StackOver.Hom Q M(Y,n₂,β₂))
    {n : ℕ} (W : Fin (n+2) → D[Q.X])
    (ec : W (Fin.last (n+1)) ≅ (dmStackDerivedPullback y.left P₂.theory.hM hQ.1).obj
      ((R*(fst(P₂.p,P₂.q),P₂.theory.hM,P₂.theory.hU)).obj
        ((dmStackDerivedPullback P₂.theory.F (SDM Y.scheme) P₂.theory.hU).obj (complexDual K))))
    (v₂ : Cell(Q.X,P₂.B;y.left.vcomp P₂.p,y.left.vcomp P₂.p))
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
    (F : BigJFixedBasedPiece (B.cotangentObject hQ.1 (SDM base).isAlgebraicStack) U)
    (E : BigJFixedBasedPiece (B.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B₁)
    (R : ∀ j : Fin (n+1), BigJFixedBasedPiece (B.cotangentObject hQ.1 (SDM base).isAlgebraicStack)
      (W j.succ))
    (a : U ⟶ B₁) (b : U ⟶ W (Fin.last (n+1)))
    (pt : Over.mk (𝟙 Ground) ⟶ (splitTorusOver Ground (ULift.{0} (Fin 1))).X)
    (hpt : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map pt.left.op) (splitTorusMonomial Ground v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (A₁ A₂ : Fin (n+1) → StackFiniteLocallyFreeModule Q.X) (κ : Fin (n+1) → Fin 1 →₀ ℤ)
    {C : BigJFixedBasedPiece (B.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (W 0)}
    {res : ∀ i, U ⟶ W i} {res₁ : ∀ i : Fin (n+1), B₁ ⟶ W i.castSucc}

include hD hpt in
seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- At a cut, the actual restrictions on sections extend the
comparison for the prefix by the character of the two attaching lines. -/
theorem bigJFixed_series_glue
    (hK : IsBundleComplex K)
    (cart : IsTwoCartesian a₁.left a₂.left P₁.base.toBase P₂.base.toBase)
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel)
      (m₂ := μ₂.toCurveStackModel) H)
    (hd : d ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η γ.left = v ≪≫ d)
    (he₁ : e₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η a₁.left = v₁ ≪≫ e₁)
    (he₂ : e₂ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η a₂.left = v₂ ≪≫ e₂)
    (hm : bigJFixed_based_model hQ A φY P g ew v F.t F.l F.ψ B F.p F.m)
    (hm₁ : bigJFixed_based_model hQ A φY P₁ x eb v₁ E.t E.l E.ψ B E.p E.m)
    (hm₂ : bigJFixed_based_model hQ A φY P₂ y ec v₂ (R (Fin.last n)).t (R (Fin.last n)).l
      (R (Fin.last n)).ψ B (R (Fin.last n)).p (R (Fin.last n)).m)
    (ha : bigJFixed_model_restriction hQ (complexDual K) g x q γ a₁ d e₁ N.l N.overL ew eb a)
    (hb : bigJFixed_model_restriction hQ (complexDual K) g y q γ a₂ d e₂ N.r N.overR ew ec b)
    (s₁' : BigJFixedSurvivor (x.left.vcomp P₁.p) v₁ μ₁.b i₁ (A₁ (Fin.last n)) (fun _ _ => 1))
    (s₂' : BigJFixedSurvivor (y.left.vcomp P₂.p) v₂ μ₂.b i₂ (A₂ (Fin.last n)) (fun R u =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap pt.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial Ground (κ (Fin.last n))))) :
    let V₀ := fun (M : StackFiniteLocallyFreeModule Q.X) =>
      (SheafOfModules.restrictScalars (structureSheafComparison Q.X).hom).obj
        (stackFiniteLocallyFree_toEtale M)
    let s := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap pt.left)) ι) X
    let L := fun (j : Fin (n+1)) (ι : Fin 1 →₀ ℤ) => ((DerivedCategory.singleFunctor _ 0).obj
      (if ι = κ j then V₀ (A₁ j) ⊗ V₀ (A₂ j) else 0))⟦(1 : ℤ)⟧
    bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack Q) (fun i => W i.castSucc)
      C (fun j => R j.castSucc) E s (fun j => L j.castSucc) res₁ →
    (∀ i : Fin (n+1), res i.castSucc = a ≫ res₁ i) → res (Fin.last (n+1)) = b →
    bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack Q) W C R F s L res := by
  intro V₀ s L ih hs hb'
  have ha₁ := bigJFixed_based_perfect hQ A φY P₁ x eb v₁ E.t E.l E.ψ B E.p E.m hm₁
  have ha₂ := bigJFixed_based_perfect hQ A φY P₂ y ec v₂ _ _ _ B _ _ hm₂
  have tr₂ := bigJFixed_based_triangle hQ A φY P₂ y ec v₂ _ _ _ B _ _ hm₂
  have step := bigJFixed_based_cut_glue hQ A φY P g ew v F.t F.l F.ψ
    P₁ x eb v₁ E.t E.l E.ψ P₂ y ec v₂ _ _ _ q γ μ μ₁ μ₂ a₁ a₂ H e₁ e₂ d N hD η B
    F.p E.p _ F.m E.m _ a b pt hpt (A₁ (Fin.last n)) (A₂ (Fin.last n)) (κ (Fin.last n))
    hK cart gl hd he₁ he₂ hm hm₁ hm₂ ha hb s₁' s₂'
  exact bigJFixed_series_cut hQ R F s L (fun _ {_ _} f => derivedUnitAction_naturality f)
    ha₂ ha₁ tr₂ hs hb' step ih

end HodgeAtoms.Stack
