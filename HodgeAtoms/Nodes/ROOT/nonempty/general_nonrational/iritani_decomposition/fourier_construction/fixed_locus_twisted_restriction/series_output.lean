module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_output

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



variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) {Y : SmoothProjectiveComplexVariety}
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj (complexDual K))
    {n k : ℕ} (m : Fin (n+1) → ℕ) (u : Fin n ↪ Fin (m 0)) (v : ∀ j : Fin n, Fin (m j.succ))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    {W : Fin (n+1) → SmoothProjectiveComplexVariety} (f : ∀ i, (W i).over ⟶ Y.over)
    (β : ∀ i, H₂(W i)) (z₀ : ∀ i, StackOver.Hom Q M(W i,m i,β i))
    (B : Fin (n+1) → D[Q.X]) (d : ∀ i, B i ⟶ B i)
    (b : ∀ i j (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;(z₀ i).left.vcomp ev(W i,m i,β i,f i,j),s) →
        (B i ⟶ tg(Y,hQ,complexDual K,s)))
    (H : RelativeDmCotangentPresentation Q.toBase)
    (Ar : ∀ j : Fin n, BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack)
      (B j.succ))
    (sI : (Fin 1 →₀ ℤ) → ∀ X : D[Q.X], X ⟶ X) (Lc : Fin n → (Fin 1 →₀ ℤ) → D[Q.X])
    {Δ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,Δ)) (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    (ω : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p))

/-- The marked normalization, its evaluations and the comparison of domains
are realized by a single family of restrictions. The first component
remembers the actual relabelled curve. -/
def bigJFixed_series_output : Prop :=
  let Z := complexDual K
  let y := fun i j => (z₀ i).left.vcomp ev(W i,m i,β i,f i,j)
  let T := fun s : I(Q,Y) => tg(Y,hQ,Z,s)
  let z := fun l => g.left.vcomp ev(Y,k,Δ,𝟙 Y.over,l)
  ∀ (A : D[Q.X]) (x : A ⟶ A)
    (w : ∀ i (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;z i,s) → (A ⟶ T s))
    (F : BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) A)
    (ew : _),
    bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ ω A x w ew →
    bigJFixed_based_model hQ A₀ φY P g ew ω F.t F.l F.ψ H F.p F.m →
  ∀ (t : Fin n → I(Q,Y)) (L : ∀ j, Cell(Q.X,schemeStack Y.scheme;y 0 (u j),t j))
    (R : ∀ j, Cell(Q.X,schemeStack Y.scheme;y j.succ (v j),t j)) (opZ : ∀ j, T (t j) ⟶ T (t j)),
    (∀ j, bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α (t j) (opZ j)) →
    ∃ (r : ∀ i, A ⟶ B i) (C : _),
      bigJFixed_series_origin hQ A₀ φY (f 0) (z₀ 0) (b 0) H C ∧
      bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack Q) B C Ar F sI Lc r ∧
      bigJFixed_equivariant_normalization B (fun j => T (t j)) x d opZ r
      (fun j => b 0 (u j) (t j) (L j)) (fun j => b j.succ (v j) (t j) (R j)) ∧
      ∀ l s (ε : Cell(Q.X,schemeStack Y.scheme;z l,s))
        (η : Cell(Q.X,schemeStack Y.scheme;y (c l) (a l),s)),
        w l s ε = r (c l) ≫ b (c l) (a l) s η

end HodgeAtoms.Stack
