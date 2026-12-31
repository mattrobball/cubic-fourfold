module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_sections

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
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {Q D : StackOver (Spec (.of ℂ))}
    {P₁ : PrestableTheory Y n₁ β₁} {P₂ : PrestableTheory Y n₂ β₂} {P : PrestableTheory Y k β}
    (μ : P.CurveModel) (μ₁ : P₁.CurveModel) (μ₂ : P₂.CurveModel)
    (a₁ : StackOver.Hom D P₁.base) (a₂ : StackOver.Hom D P₂.base)
    (x : StackOver.Hom Q M(Y,n₁,β₁)) (y : StackOver.Hom Q M(Y,n₂,β₂)) (g : StackOver.Hom Q M(Y,k,β))
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) (q : StackOver.Hom Q D) (γ : StackOver.Hom D P.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, P₁.B; x.left.vcomp P₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, P₂.B; y.left.vcomp P₂.p, q.left.vcomp a₂.left))
    (d : Cell(Q.X, P.B; g.left.vcomp P.p, q.left.vcomp γ.left)) (hcell : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ d)


include hcell in
seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- For a bundle complex a common loop realizes the restrictions on the
two components and all three actions on domains. -/
theorem bigJFixed_joint_bundle {W : StackInGroupoids.{0}} (l : St W ⟶ St Q.X)
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t : St W ⟶ St (schemeStack L.left))
    (cart : IsTwoCartesian a₁.left a₂.left P₁.base.toBase P₂.base.toBase)
    (w : St Q.X ⟶ St W)
    {s : St Q.X ⟶ St W} (us : s ≫ l ≅ 𝟙 (St Q.X))
    {R : (Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p)) → Prop}
    {R₁ : (Cell(Q.X,P₁.B;x.left.vcomp P₁.p,x.left.vcomp P₁.p)) → Prop}
    {R₂ : (Cell(Q.X,P₂.B;y.left.vcomp P₂.p,y.left.vcomp P₂.p)) → Prop}
    (h : bigJFixed_section_loops l w us aY t g P R)
    (h₁ : bigJFixed_section_loops l w us aY t x P₁ R₁)
    (h₂ : bigJFixed_section_loops l w us aY t y P₂ R₂)
    {v₁ : Cell(Q.X,P₁.B;x.left.vcomp P₁.p,x.left.vcomp P₁.p)}
    {v₂ : Cell(Q.X,P₂.B;y.left.vcomp P₂.p,y.left.vcomp P₂.p)}
    (hv₁ : R₁ v₁) (hv₂ : R₂ v₂)
    (N : OneNodeFamily (pulledCurves γ.left P.q) (pulledCurves a₁.left P₁.q) (pulledCurves a₂.left P₂.q))
    (hn : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    (hQ : IsSeparatedDMFiniteType Q)
    (Z : D[schemeStack Y.scheme]) (_hZ : IsBundleComplex Z) :
    ∃ (v : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p)) (η : Cell(Q.X,D.X;q.left,q.left)),
      R v ∧ d ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) η γ.left = v ≪≫ d ∧
      e₁ ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) η a₁.left = v₁ ≪≫ e₁ ∧
      e₂ ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) η a₂.left = v₂ ≪≫ e₂ ∧
  let T := fun t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme) =>
    (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z
  let z := fun l => g.left.vcomp ev(Y,k,β,𝟙 Y.over,l)
  let z₁ := fun l => x.left.vcomp ev(Y,n₁,β₁,𝟙 Y.over,l)
  let z₂ := fun l => y.left.vcomp ev(Y,n₂,β₂,𝟙 Y.over,l)
  ∀ (A B C : D[Q.X])
    (w : ∀ (l : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z l,t) → (A ⟶ T t))
    (b : ∀ (l : Fin n₁) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z₁ l,t) → (B ⟶ T t))
    (c : ∀ (l : Fin n₂) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z₂ l,t) → (C ⟶ T t)),
    let t := x.left.vcomp value(Y,n₁,β₁,i₁)
    ∀ (t₀ : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (L₀ : Cell(Q.X,schemeStack Y.scheme; z₁ i₁,t₀))
      (R₀ : Cell(Q.X,schemeStack Y.scheme; z₂ i₂,t₀))
      (_θ : Cell(Q.X,schemeStack Y.scheme; t,t₀))
      {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J),
    let X : StackOver base := ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩
    let W := (groupSchemeActionProduct J X).X
    let pr : StackInGroupoids.Hom W (schemeStack Y.scheme) := groupSchemeActionProjectionPseudofunctor J X
    let group := actFst (G := J) X.toBase
    let point := Q.toBase.vcomp (schemeStackMap pt.left)
    ∀ (hW : IsDeligneMumford W)
      (act : StackInGroupoids.Hom W (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
        (dmStackDerivedPullback pr (SDM Y.scheme) hW).obj Z)
      (a₀ : A ⟶ A) (a₁' : B ⟶ B) (a₂' : C ⟶ C) (u : T t₀ ⟶ T t₀),
    ∀ ew eb ec,
    bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ v A a₀ w ew →
    bigJFixed_cartesian_orbit hQ Z pt hW act α x P₁ μ₁ v₁ B a₁' b eb →
    bigJFixed_cartesian_orbit hQ Z pt hW act α y P₂ μ₂ v₂ C a₂' c ec →
    bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr act group point Z α t₀ u →
    ∃ (l : A ⟶ B) (r : A ⟶ C) (δ' : T t₀ ⟶ A⟦(1 : ℤ)⟧),
    bigJFixed_model_restriction hQ Z g x q γ a₁ d e₁ N.l N.overL ew eb l ∧
    bigJFixed_model_restriction hQ Z g y q γ a₂ d e₂ N.r N.overR ew ec r ∧
    bigJFixed_cut_squares l r (b i₁ t₀ L₀) (c i₂ t₀ R₀) δ' a₀ a₁' a₂' u ∧
    Triangle.mk (biprod.lift l r) ((biprod.fst : B ⊞ C ⟶ B) ≫ b i₁ t₀ L₀ - (biprod.snd : B ⊞ C ⟶ C) ≫ c i₂ t₀ R₀) δ' ∈ distTriang (D[Q.X]) ∧
    (∀ (j : {j // j ≠ i₁}) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inl j)),s))
      (η : Cell(Q.X,schemeStack Y.scheme; z₁ j.val,s)), w (e (.inl j)) s ε = l ≫ b j.val s η) ∧
    (∀ (j : {j // j ≠ i₂}) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inr j)),s))
      (η : Cell(Q.X,schemeStack Y.scheme; z₂ j.val,s)), w (e (.inr j)) s ε = r ≫ c j.val s η) := by

  obtain ⟨v,η,hv,hc,hc₁,hc₂⟩ :=
    bigJFixed_family_sections μ μ₁ μ₂ a₁ a₂ x y g G q γ H e₁ e₂ d hcell
      l t cart w us h h₁ h₂ hv₁ hv₂
  refine ⟨v,η,hv,hc,hc₁,hc₂,?_⟩
  intro T z z₁ z₂ A B C w' b c' t' t₀ L₀ R₀ θ J pt X W' pr group point hW act α a₀ a₁' a₂' u
    ew eb ec hw' hb' hc' hu
  obtain ⟨hw,sw⟩ := (bigJFixed_cartesian_orbit_iff ..).mp hw'
  obtain ⟨hb,sb⟩ := (bigJFixed_cartesian_orbit_iff ..).mp hb'
  obtain ⟨hc',sc⟩ := (bigJFixed_cartesian_orbit_iff ..).mp hc'
  exact bigJFixed_bundle_loop (γ := γ) (a₁ := a₁) (a₂ := a₂) (q := q) μ μ₁ μ₂ G H e₁ e₂ d hcell N hn
    hQ Z _hZ A B C w' b c' ew eb ec hw hb hc' t₀ L₀ R₀ θ pt η hW act α a₀ a₁' a₂' u
    (sw q.left γ.left d η hc) (sb q.left a₁.left e₁ η hc₁) (sc q.left a₂.left e₂ η hc₂) hu

end HodgeAtoms.Stack
