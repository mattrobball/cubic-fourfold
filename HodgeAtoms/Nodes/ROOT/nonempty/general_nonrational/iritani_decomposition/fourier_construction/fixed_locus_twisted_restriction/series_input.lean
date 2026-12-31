module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loops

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
    {W₀ : StackInGroupoids.{0}} (pr₀ : St W₀ ⟶ St Q.X)
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St W₀ ⟶ St (schemeStack L₀.left))
    (w₀ : St Q.X ⟶ St W₀)
    {s₀ : St Q.X ⟶ St W₀} (us : s₀ ≫ pr₀ ≅ 𝟙 (St Q.X))
    {n : ℕ} (m : Fin (n+1) → ℕ) {W : Fin (n+1) → SmoothProjectiveComplexVariety}
    (f : ∀ i, (W i).over ⟶ Y.over) (β : ∀ i, H₂(W i)) (x : ∀ i, StackOver.Hom Q M(W i,m i,β i))
    (B : Fin (n+1) → D[Q.X]) (dB : ∀ i, B i ⟶ B i)
    (b : ∀ i j (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;(x i).left.vcomp ev(W i,m i,β i,f i,j),s) → (B i ⟶ tg(Y,hQ,complexDual K,s)))
    (E : ∀ i, Fin (m i) → StackFiniteLocallyFreeModule Q.X)
    (r : ∀ i, Fin (m i) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
    (O : RelativeDmCotangentPresentation Q.toBase)
    (Ar : ∀ j : Fin n, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack)
      (B j.succ))

/-- The central evaluations and the specified arm models over the reference
cotangent complex, with the same loops on curve sections and on domains. -/
def bigJFixed_series_input : Prop :=
  let Z := complexDual K
  (∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (z : V ⟶ (W 0).scheme),
    y.snd.down.as = z ≫ (f 0).left →
      (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as) ∧
  bigJFixed_centre_orbit hQ Z pt hW act α (f 0) (x 0) (B 0) (dB 0) (b 0) ∧
  (∃ L : Fin (m 0) → StackFiniteLocallyFreeModule M(W 0,m 0,β 0).X,
    (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule (W 0) (m 0) (β 0)
      (stableMapDMRealization_dm (W 0) (m 0) (β 0)).1
      (chosenStableMapMarkedCotangentPresentation (W 0) (m 0) (β 0)
        (stableMapDMRealization_dm (W 0) (m 0) (β 0)).1) j)) ∧
    (∀ j, E 0 j = stackFiniteLocallyFree_pullback (x 0).left (L j)) ∧
    (∀ j, r 0 j = fun _ _ => 1)) ∧
  ∀ j : Fin n, ∃ (δ : H₂(Y)) (x₂ : StackOver.Hom Q M(Y,m j.succ,δ))
    (b₂ : ∀ l (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;x₂.left.vcomp ev(Y,m j.succ,δ,𝟙 Y.over,l),s) →
      (B j.succ ⟶ tg(Y,hQ,Z,s))),
    HEq δ (β j.succ) ∧ HEq x₂ (x j.succ) ∧ HEq b₂ (b j.succ) ∧
    ∃ (P₂ : PrestableTheory Y (m j.succ) δ) (μ₂ : P₂.CurveModel)
      (V₂ : Cell(Q.X,P₂.B;x₂.left.vcomp P₂.p,x₂.left.vcomp P₂.p) → Prop)
      (ω₂ : Cell(Q.X,P₂.B;x₂.left.vcomp P₂.p,x₂.left.vcomp P₂.p)),
      bigJFixed_section_loops pr₀ w₀ us actY t₀ x₂ P₂ V₂ ∧ V₂ ω₂ ∧
      (∀ k, BigJFixedSurvivor (x₂.left.vcomp P₂.p) ω₂ μ₂.b k (E j.succ k) (r j.succ k)) ∧
      ∃ ew, bigJFixed_cartesian_orbit hQ Z pt hW act α x₂ P₂ μ₂ ω₂ (B j.succ) (dB j.succ) b₂ ew ∧
        bigJFixed_based_model hQ A₀ φY P₂ x₂ ew ω₂ (Ar j).t (Ar j).l (Ar j).ψ O (Ar j).p (Ar j).m

end HodgeAtoms.Stack
