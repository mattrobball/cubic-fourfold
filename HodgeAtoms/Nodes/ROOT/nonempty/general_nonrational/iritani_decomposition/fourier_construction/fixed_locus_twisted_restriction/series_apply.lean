module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_reverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_cons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_unique
public import Mathlib.Data.Fin.Rev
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


open scoped MonoidalCategory ZeroObject
attribute [local irreducible] stackFiniteLocallyFree_toEtale

local notation "Tr" => (splitTorusOver base (ULift.{0} (Fin 1))).X
local notation "Wq(" Q ")" => StackOver.X (groupSchemeActionProduct Tr Q)

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y : SmoothProjectiveComplexVariety} {K : D[schemeStack Y.scheme]}
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St Wq(Q) ⟶ St (schemeStack L₀.left)) (w₀ : St Q.X ⟶ St Wq(Q))
    (hw : w₀.vcomp (actFst (G := Tr) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
    (hw' : w₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) =
      Pseudofunctor.StrongTrans.id (St Q.X))
    {s₀ : St Q.X ⟶ St Wq(Q)} (us : s₀ ≫ groupSchemeActionProjectionPseudofunctor Tr Q ≅ 𝟙 (St Q.X))
    (T₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (φY : K ≅ T₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hK : IsBundleComplex K) (O : RelativeDmCotangentPresentation Q.toBase)
    (z₀ : Over.mk (𝟙 base) ⟶ Tr)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J) (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj (complexDual K))
    {F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
    [AlgebraicGeometry.IsClosedImmersion f.left] {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
    (d : H₂(F)) (β : Fin n → H₂(Y)) (total : H₂(Y)) (X : FppfSliceStack S)
    (p : X.val ⟶ Degree(F, m+1, d))
    (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
    (gl : X.val ⟶ Degree(Y, h₀+1, total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (lift : ∀ (U : Over S) j,
      MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (glued : bigJFixed_isOrderedGluing f u σ d β total X p q gl tag lift)
    (degree : (show H₂(Y) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total)
    (ι : StackOver.Hom Q (OnBase X))
    (free : ∀ i, i ∉ Set.range u → (Finset.univ.filter fun a => σ a = i).card = 1)
    (fix : ∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (z : V ⟶ F.scheme),
      y.snd.down.as = z ≫ f.left →
        (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as)

include hw hw' hK hz glued degree free fix in
seal unboundedTotalDirectImage dmStackDerivedPullback in
set_option cleanup.letToHave false in
/-- The ordered comparison on any test stack over a gluing: the centre and the arms are given in
their original order, and every normalized loop of the glued curve at the chosen torus point
carries the marking survivors and the simultaneous normalization and absolute comparison. -/
theorem bigJFixed_series_apply :
    let Z := complexDual K
    ∀ (_ : ∀ {k : ℕ} {δ₁ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ₁)),
      ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory T₀ φY Θ) ∧
      ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops
        (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V ∧
      ∀ ω, V ω →
      ∃ d w, bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ ω _ d w (Iso.refl _)),
    let k := fun j => (Finset.univ.filter fun a => σ a = u j).card
    let xF : StackOver.Hom Q M(F,m+1,d) := atQ(ι,real(X,F,m+1,d,p))
    let xA : ∀ j, StackOver.Hom Q M(Y,k j+1,β j) := fun j => atQ(ι,real(X,Y,k j+1,β j,q j))
    let g : StackOver.Hom Q M(Y,h₀+1,total) := atQ(ι,real(X,Y,h₀+1,total,gl))
    ∀ (B₀ : D[Q.X]) (BA : Fin n → D[Q.X]) (d₀ : B₀ ⟶ B₀) (dA : ∀ j, BA j ⟶ BA j)
      (b₀ : ∀ l (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,f,l),s) →
        (B₀ ⟶ tg(Y,hQ,Z,s)))
      (bA : ∀ j l (s : I(Q,Y)),
        Cell(Q.X,schemeStack Y.scheme;(xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,l),s) →
        (BA j ⟶ tg(Y,hQ,Z,s)))
      (E₀ : Fin (m+1) → StackFiniteLocallyFreeModule Q.X)
      (EA : ∀ j, Fin (k j+1) → StackFiniteLocallyFreeModule Q.X)
      (rA : ∀ j, Fin (k j+1) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
      (Ar : ∀ j, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (BA j))
      (κ : Fin n → Fin 1 →₀ ℤ),
    bigJFixed_centre_orbit hQ Z pt hW act α f xF B₀ d₀ b₀ →
    (∃ L : Fin (m+1) → StackFiniteLocallyFreeModule M(F,m+1,d).X,
      (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule F (m+1) d
        (stableMapDMRealization_dm F (m+1) d).1
        (chosenStableMapMarkedCotangentPresentation F (m+1) d (stableMapDMRealization_dm F (m+1) d).1) j)) ∧
      (∀ j, E₀ j = stackFiniteLocallyFree_pullback xF.left (L j))) →
    (∀ j : Fin n, ∃ (P : PrestableTheory Y (k j+1) (β j)) (μ : P.CurveModel)
      (V : Cell(Q.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p) → Prop)
      (ω : Cell(Q.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p)),
      bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ (xA j) P V ∧ V ω ∧
      (∀ l, BigJFixedSurvivor ((xA j).left.vcomp P.p) ω μ.b l (EA j l) (rA j l)) ∧
      ∃ ew, bigJFixed_cartesian_orbit hQ Z pt hW act α (xA j) P μ ω (BA j) (dA j) (bA j) ew ∧
        bigJFixed_based_model hQ T₀ φY P (xA j) ew ω (Ar j).t (Ar j).l (Ar j).ψ O (Ar j).p (Ar j).m) →
    (∀ j, rA j (Fin.last (k j)) = fun R a =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap z₀.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj a).down.as.op) (splitTorusMonomial base (κ j))) →
    let ur := (Fin.revPerm (n := n)).toEmbedding.trans u
    let W : Fin (n+1) → SmoothProjectiveComplexVariety :=
      Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      f (fun _ => 𝟙 Y.over)
    let N : Fin (n+1) → ℕ := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k (Fin.revPerm j) + 1)
    let δ : ∀ l, H₂(W l) := Fin.cons (α := fun l => H₂(W l)) d (β ∘ Fin.revPerm)
    let Qp := fun l => degreeStableMapProperty (W l) (N l) (δ l)
    let _hQQ : ∀ l, (Qp l).IsClosedUnderMapObj := fun l =>
      degreeStableMapProperty_isClosed (W l) (N l) (δ l)
    let proj : ∀ l, X.val ⟶ (Qp l).fullsubcategory :=
      Fin.cons (α := fun l => X.val ⟶ (Qp l).fullsubcategory) p (fun j => q (Fin.revPerm j))
    let x : ∀ l, StackOver.Hom Q M(W l,N l,δ l) := fun l => atQ(ι,real(X,W l,N l,δ l,proj l))
    let slots : Fin n ↪ Fin (N 0) := ⟨fun j => (ur j).castSucc,
      fun _ _ h => ur.injective (Fin.castSucc_injective _ h)⟩
    let tips : ∀ j : Fin n, Fin (N j.succ) := fun j => Fin.last (k (Fin.revPerm j))
    let B := Fin.cons (α := fun _ : Fin (n+1) => D[Q.X]) B₀ (fun j => BA (Fin.revPerm j))
    let dB := Fin.cons (α := fun l => B l ⟶ B l) d₀ (fun j => dA (Fin.revPerm j))
    let b := Fin.cons (α := fun j => ∀ l (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;(x j).left.vcomp ev(W j,N j,δ j,inc j,l),s) → (B j ⟶ tg(Y,hQ,Z,s)))
      b₀ (fun j => bA (Fin.revPerm j))
    let E := Fin.cons (α := fun j => Fin (N j) → StackFiniteLocallyFreeModule Q.X) E₀
      (fun j => EA (Fin.revPerm j))
    let r := Fin.cons (α := fun j => Fin (N j) → ∀ R : CommRingCat.{0},
      (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)) (fun _ _ _ => 1) (fun j => rA (Fin.revPerm j))
    let V₀' := fun (M : StackFiniteLocallyFreeModule Q.X) =>
      (SheafOfModules.restrictScalars (structureSheafComparison Q.X).hom).obj
        (stackFiniteLocallyFree_toEtale M)
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) ι) X
    let Lc := fun (j : Fin n) (ι : Fin 1 →₀ ℤ) => ((DerivedCategory.singleFunctor _ 0).obj
      (if ι = κ (Fin.revPerm j) then V₀' (E₀ (ur j).castSucc) ⊗
        V₀' (EA (Fin.revPerm j) (Fin.last (k (Fin.revPerm j)))) else 0))⟦(1 : ℤ)⟧
    ∃ (part : Fin (h₀+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k (Fin.revPerm j))),
      code ((Finset.univ.filter fun a => σ a = ur j).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    ∀ (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel) {V₀},
      bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V₀ →
      ∀ v, V₀ v →
      (∀ j, BigJFixedSurvivor (g.left.vcomp P.p) v μ.b j (E (part j) (lab j)) (r (part j) (lab j))) ∧
      bigJFixed_series_output hQ T₀ φY pt hW act α N slots tips part lab inc δ x B dB b O
        (fun j => Ar (Fin.revPerm j)) sI Lc g P μ v := by
  intro Z test k xF xA g B₀ BA d₀ dA b₀ bA E₀ EA rA Ar κ cent lines arms hr ur W inc N δ Qp _hQQ proj x slots tips
    B dB b E r V₀' sI Lc
  have main := bigJFixed_series_reverse hQ K (groupSchemeActionProjectionPseudofunctor Tr Q)
    (actY := actY) t₀ w₀ us T₀ φY hK O z₀ hz pt hW act α test f u σ d β total X p q gl tag lift
    glued degree ι free
  obtain ⟨part,lab,h1,h2,h3,law⟩ := main
  refine ⟨part,lab,h1,h2,h3,?_⟩
  intro P μ V₀ hV v hv
  have input := bigJFixed_series_cons hQ T₀ φY pt hW act α
    (groupSchemeActionProjectionPseudofunctor Tr Q) (actY := actY) t₀ w₀ us f
    (fun j => k (Fin.revPerm j)) d (fun j => β (Fin.revPerm j)) O x B₀ (fun j => BA (Fin.revPerm j))
    d₀ (fun j => dA (Fin.revPerm j)) b₀ (fun j => bA (Fin.revPerm j)) E₀ (fun j => EA (Fin.revPerm j))
    (fun j => rA (Fin.revPerm j)) (fun j => Ar (Fin.revPerm j)) fix cent lines
    (fun j => arms (Fin.revPerm j))
  obtain ⟨ω,hω,surv,out⟩ := law B dB b E r (fun j => Ar (Fin.revPerm j)) (κ ∘ Fin.revPerm) P μ
    (fun j => hr (Fin.revPerm j)) hV input
  have eq : ω = v := bigJFixed_section_unique μ _ w₀ hw hw' us hV ω v hω hv
  subst eq
  exact ⟨surv,out⟩

end HodgeAtoms.Stack
