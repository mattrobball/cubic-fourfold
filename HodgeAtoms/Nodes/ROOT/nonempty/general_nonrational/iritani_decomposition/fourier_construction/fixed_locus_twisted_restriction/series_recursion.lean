module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_input.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_centre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_centre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_start
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_middle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_bundle_step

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

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) {Y : SmoothProjectiveComplexVariety}
    (K : D[schemeStack Y.scheme])
    {W₀ : StackInGroupoids.{0}} (pr₀ : St W₀ ⟶ St Q.X)
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St W₀ ⟶ St (schemeStack L₀.left))
    (w₀ : St Q.X ⟶ St W₀)
    {s₀ : St Q.X ⟶ St W₀} (us : s₀ ≫ pr₀ ≅ 𝟙 (St Q.X))

seal unboundedTotalDirectImage dmStackDerivedPullback in
set_option cleanup.letToHave false in
/-- Simultaneous normalization, absolute comparison over the chosen base and
surviving evaluations for an ordered gluing. -/
theorem bigJFixed_series_recursion :
    let Z := complexDual K
    ∀ (T₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
      (φY : K ≅ T₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
      (_hK : IsBundleComplex K) (O : RelativeDmCotangentPresentation Q.toBase)
      (z₀ : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
      (_hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial base v) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
      {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z),
    (∀ {k : ℕ} {δ₁ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ₁)),
      ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory T₀ φY Θ) ∧
      ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops pr₀ w₀ us actY t₀ g P V ∧
      ∀ ω, V ω →
      ∃ d w, bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ ω _ d w (Iso.refl _)) →
    let law := fun (n k : ℕ) (m : Fin (n+1) → ℕ) {W : Fin (n+1) → SmoothProjectiveComplexVariety}
      {f : ∀ i, (W i).over ⟶ Y.over} (β : ∀ i, H₂(W i)) (u : Fin n ↪ Fin (m 0))
      (v : ∀ j : Fin n, Fin (m j.succ)) (c : Fin k → Fin (n+1)) (a : ∀ i, Fin (m (c i)))
      (x : ∀ i, StackOver.Hom Q M(W i,m i,β i)) {δ₀ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ₀)) =>
      let y := fun i j => (x i).left.vcomp ev(W i,m i,β i,f i,j)
      ∀ (B : Fin (n+1) → D[Q.X]) (dB : ∀ i, B i ⟶ B i)
        (b : ∀ i j (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;y i j,s) → (B i ⟶ tg(Y,hQ,Z,s)))
        (E : ∀ i, Fin (m i) → StackFiniteLocallyFreeModule Q.X)
        (r : ∀ i, Fin (m i) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
        (Ar : ∀ j : Fin n, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack)
          (B j.succ))
        (κ : Fin n → Fin 1 →₀ ℤ)
        (P : PrestableTheory Y k δ₀) (μ : P.CurveModel) {V₀},
      let V₀' := fun (M : StackFiniteLocallyFreeModule Q.X) =>
        (SheafOfModules.restrictScalars (structureSheafComparison Q.X).hom).obj
          (stackFiniteLocallyFree_toEtale M)
      let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) ι) X
      let Lc := fun (j : Fin n) (ι : Fin 1 →₀ ℤ) => ((DerivedCategory.singleFunctor _ 0).obj
        (if ι = κ j then V₀' (E 0 (u j)) ⊗ V₀' (E j.succ (v j)) else 0))⟦(1 : ℤ)⟧
      (∀ j, r j.succ (v j) = (fun R a =>
          (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap z₀.left)).app
            ⟨op (Spec R)⟩).toFunctor.obj a).down.as.op) (splitTorusMonomial base (κ j)))) →
        bigJFixed_section_loops pr₀ w₀ us actY t₀ g P V₀ →
        bigJFixed_series_input hQ T₀ φY pt hW act α pr₀ t₀ w₀ us (actY := actY) m f β x B dB b E r O Ar →
      ∃ ω, V₀ ω ∧ (∀ j, BigJFixedSurvivor (g.left.vcomp P.p) ω μ.b j (E (c j) (a j)) (r (c j) (a j))) ∧
        bigJFixed_series_output hQ T₀ φY pt hW act α m u v c a f β x B dB b O Ar sI Lc g P μ ω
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
  intro Z T₀ φY hK O z₀ hz J pt hW act α mid law F f hf n m h₀ u σ d β total X p q a tag lift glued eq ι
  refine bigJFixed_cut_bijection f u σ d β total X p q a tag lift glued eq ι law ?_ ?_
  · intro k m W i β u v c a x d g ρ hρ x₁ x₂ L R h
    dsimp -zeta only [law]
    intro y B dB b E r Ar κ P μ V₀ V₀' sI Lc _ h₀ data
    obtain ⟨fix,cent,⟨L',hL,hE,hr⟩,_⟩ := (bigJFixed_series_input_iff ..).mp data
    have out := bigJFixed_series_start hQ T₀ φY pt hW act α m u v c a i β x B dB b O Ar sI Lc g P μ ρ hρ
      (complexDual_isBundleComplex hK) (fun _ {_ _} f => derivedUnitAction_naturality f) cent h
    obtain ⟨iso,hb,ht,hm⟩ := h
    have id := bigJFixed_section_centre pr₀ w₀ us actY t₀ g P V₀ μ h₀ (W 0).scheme (i 0).left
      (fun z => ⟨iso.hom.app z ≫ ((stableMapFamily (W 0) (m 0) (β 0)).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _, by rw [Category.assoc,Category.assoc]; exact ht z⟩) fix
    refine ⟨Iso.refl _,id,?_,out⟩
    intro j
    refine Eq.subst (motive := fun q : Σ i, Fin (m i) =>
      BigJFixedSurvivor (g.left.vcomp P.p) (Iso.refl _) μ.b j (E q.1 q.2) (r q.1 q.2))
      (hρ j).symm ?_
    dsimp only
    rw [hE,hr]
    exact bigJFixed_survivor_centre (F := W 0) (β := β 0) g (x 0) μ ρ iso hb hm j (L' (ρ j)) (hL (ρ j)).some
  · intro n k h m d d' g g' W i β u v c a x M U V C A l e hl hinl hinr G cells ih
    dsimp -zeta only [law] at ih ⊢
    intro y B dB b E r Ar κ P μ V₀ V₀' sI Lc hk h₀ data
    obtain ⟨fix,cent,lines,arms⟩ := (bigJFixed_series_input_iff ..).mp data
    obtain ⟨P₁,recov,hm⟩ := mid g'
    obtain ⟨μ₁⟩ := P₁.exists_curveModel
    obtain ⟨V₁,h₁,ho⟩ := hm μ₁
    obtain ⟨ω₁,hv₁,s₁,out⟩ := ih (fun j => B j.castSucc) (fun j => dB j.castSucc)
      (fun j => b j.castSucc) (fun j => E j.castSucc) (fun j => r j.castSucc)
      (fun j => Ar j.castSucc) (fun j => κ j.castSucc) P₁ μ₁ (fun j => hk j.castSucc) h₁
      ((bigJFixed_series_input_iff ..).mpr ⟨fix,cent,lines,fun j => arms j.castSucc⟩)
    obtain ⟨δ,x₂,b₂,hδ,hx,hb,P₂,μ₂,V₂,ω₂,h₂,hv₂,s₂,arm⟩ := arms (Fin.last n)
    obtain rfl := eq_of_heq hδ
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hb
    obtain ⟨_,_,_,hr⟩ := lines
    refine bigJFixed_series_bundle_step hQ K pr₀ t₀ w₀ us (actY := actY) T₀ φY hK O z₀ hz pt hW act α
      f n k h m g g' β u v c a x C A l e hl hinl hinr G cells B dB b E r P P₁ P₂ μ μ₁ μ₂ Ar κ
      (hr _) (hk (Fin.last n)) h₀ h₁ h₂ ω₁ ω₂ hv₁ hv₂ s₁ s₂ out ?_ arm
    obtain ⟨d₁,w',horb⟩ := ho ω₁ hv₁
    obtain ⟨G,D₀,t,l,ψ,p,m₁,hm₁⟩ := bigJFixed_based_middle hQ T₀ φY P₁ g' (Iso.refl _) ω₁ O hK recov
    exact ⟨_,d₁,w',⟨G,D₀,p,t,m₁,l,ψ⟩,Iso.refl _,horb,hm₁⟩

end HodgeAtoms.Stack
