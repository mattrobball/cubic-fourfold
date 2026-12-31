module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_induction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_input.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.joint_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.joint_step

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

local notation "S" => Spec (CommRingCat.of ℂ)
open Stack AlgebraicTopology.Singular
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ j p


attribute [local irreducible] instCategoryDerivedCategory

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) {Y : SmoothProjectiveComplexVariety}
    (Ω : DifferentialStackModules (schemeStack Y.scheme))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y.scheme]) Ω)
    {W₀ : StackInGroupoids.{0}} (pr₀ : St W₀ ⟶ St Q.X)
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St W₀ ⟶ St (schemeStack L₀.left))
    (w₀ : St Q.X ⟶ St W₀)
    {s₀ : St Q.X ⟶ St W₀} (us : s₀ ≫ pr₀ ≅ 𝟙 (St Q.X))
    (Z : D[schemeStack Y.scheme]) {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z)
    (hz : Z = complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω))

include hΩ hz in
set_option cleanup.letToHave false in
/-- Simultaneous normalization and marked line comparison on any pulled
ordered gluing. The intermediate section models are required only on the
prefixes. The output uses the prescribed model of the whole stable map. -/
theorem bigJFixed_joint_recursion :
    ∀ (_hZ : IsBundleComplex Z),
    (∀ {k : ℕ} {δ₁ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ₁)),
      ∃ P : PrestableTheory Y k δ₁, ∀ μ : P.CurveModel,
      ∃ V, bigJFixed_section_loops pr₀ w₀ us actY t₀ g P V ∧
      ∀ ω, V ω →
      ∃ (A : D[Q.X]) (d : A ⟶ A)
        (w : ∀ (j : Fin k) (t : I(Q,Y)),
          Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,δ₁,𝟙 Y.over,j),t) →
            (A ⟶ tg(Y,hQ,Z,t))),
        bigJFixed_marked_orbit hQ Z pt hW act α g P μ ω A d w) →
    let law := fun (n k : ℕ) (m : Fin (n+1) → ℕ) {W : Fin (n+1) → SmoothProjectiveComplexVariety}
      {f : ∀ i, (W i).over ⟶ Y.over} (β : ∀ i, H₂(W i)) (u : Fin n ↪ Fin (m 0))
      (v : ∀ j : Fin n, Fin (m j.succ)) (c : Fin k → Fin (n+1)) (a : ∀ i, Fin (m (c i)))
      (x : ∀ i, StackOver.Hom Q M(W i,m i,β i)) {δ₀ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ₀)) =>
      let y := fun i j => (x i).left.vcomp ev(W i,m i,β i,f i,j)
      ∀ (B : Fin (n+1) → D[Q.X]) (dB : ∀ i, B i ⟶ B i)
        (b : ∀ i j (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;y i j,s) → (B i ⟶ tg(Y,hQ,Z,s)))
        (E : ∀ i, Fin (m i) → StackFiniteLocallyFreeModule Q.X)
        (r : ∀ i, Fin (m i) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
        (P : PrestableTheory Y k δ₀) (μ : P.CurveModel) {V₀},
        bigJFixed_section_loops pr₀ w₀ us actY t₀ g P V₀ →
        bigJFixed_orbit_input hQ Z pt hW act α pr₀ t₀ w₀ us (actY := actY) m f β x B dB b E r →
      ∃ ω, V₀ ω ∧ (∀ j, BigJFixedSurvivor (g.left.vcomp P.p) ω μ.b j (E (c j) (a j)) (r (c j) (a j))) ∧
        bigJFixed_orbit_output hQ Z pt hW act α m u v c a y B dB b g P μ ω
    ∀ {F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  [AlgebraicGeometry.IsClosedImmersion f.left] {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (_glued : bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift)
  (_eq : (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total)
  (ι : StackOver.Hom Q (OnBase X)),
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    (∀ i, i ∉ Set.range u → (marks i).card = 1) →
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      f (fun _ => 𝟙 Y.over)
    let N : Fin (n+1) → ℕ := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
    let Q := fun l => degreeStableMapProperty (W l) (N l) (δ l)
    let _hQQ : ∀ l, (Q l).IsClosedUnderMapObj := fun l =>
      degreeStableMapProperty_isClosed (W l) (N l) (δ l)
    let proj : ∀ l, X.val ⟶ (Q l).fullsubcategory :=
      Fin.cons (α := fun l => X.val ⟶ (Q l).fullsubcategory) p q
    let slots : Fin n ↪ Fin (N 0) := ⟨fun j => (u j).castSucc,
      fun _ _ h => u.injective (Fin.castSucc_injective _ h)⟩
    let tips : ∀ j : Fin n, Fin (N j.succ) := fun j => Fin.last (k j)
    let h := h₀+1
    ∃ (part : Fin h → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k j)), code ((marks (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    law n h N (W := W) (f := inc) δ slots tips part lab
      (fun i => atQ(ι,real(X,W i,N i,δ i,proj i))) atQ(ι,real(X,Y,h,total,α)) := by
  subst Z
  let Z := complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω)
  intro hZ mid law F f hf n m h₀ u σ d β total X p q a tag lift glued eq ι
  refine bigJFixed_cut_induction f u σ d β total X p q a tag lift glued eq ι law ?_ ?_
  · intro k m W i β u v c a x d g ρ hρ x₁ x₂ L R h
    dsimp only [law]
    intro B dB b E r P μ V₀ h₀ data
    obtain ⟨fix,cent,⟨L',hL,hE,hr⟩,_⟩ := (bigJFixed_orbit_input_iff ..).mp data
    exact bigJFixed_joint_seed hQ Z pt hW act α hZ pr₀ t₀ w₀ us (actY := actY)
      k m W i fix β u v c a x g ρ hρ h B dB b E r P μ h₀ cent L' hL hE hr
  · intro n k h m d d' g g' W i β u v c a x M U V C A l e hl hinl hinr G cells ih
    dsimp only [law] at ih ⊢
    intro B dB b E r P μ V₀ h₀ data
    obtain ⟨fix,cent,lines,arms⟩ := (bigJFixed_orbit_input_iff ..).mp data
    obtain ⟨P₁,hm⟩ := mid g'
    obtain ⟨μ₁⟩ := P₁.exists_curveModel
    obtain ⟨V₁,h₁,ho⟩ := hm μ₁
    obtain ⟨ω₁,hv₁,s₁,out⟩ := ih (fun j => B j.castSucc) (fun j => dB j.castSucc)
      (fun j => b j.castSucc) (fun j => E j.castSucc) (fun j => r j.castSucc) P₁ μ₁ h₁
      ((bigJFixed_orbit_input_iff ..).mpr ⟨fix,cent,lines,fun j => arms j.castSucc⟩)
    obtain ⟨δ,x₂,b₂,hδ,hx,hb,P₂,μ₂,V₂,ω₂,h₂,hv₂,s₂,arm⟩ := arms (Fin.last n)
    obtain rfl := eq_of_heq hδ
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hb
    exact bigJFixed_joint_step hQ Ω hΩ pr₀ t₀ w₀ us (actY := actY) pt hW act α f n k h m g g'
      β u v c a x C A l e hl hinl hinr G cells B dB b E r P P₁ P₂ μ μ₁ μ₂
      h₀ h₁ h₂ ω₁ ω₂ hv₁ hv₂ s₁ s₂ out (ho ω₁ hv₁) arm

end HodgeAtoms.Stack
