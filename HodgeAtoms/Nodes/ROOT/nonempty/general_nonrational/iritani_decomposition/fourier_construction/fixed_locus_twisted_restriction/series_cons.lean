module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_input
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_input.api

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

    {F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {n m : ℕ} (k : Fin n → ℕ) (d : H₂(F)) (β : Fin n → H₂(Y))
    (O : RelativeDmCotangentPresentation Q.toBase)

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
set_option cleanup.letToHave false in
/-- A fixed central family and the marked arm models give the input
to ordered normalization on the same test stack. -/
theorem bigJFixed_series_cons :
    let W := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    let δ := Fin.cons (α := fun l => H₂(W l)) d β
    let Z := complexDual K
    ∀ (x : ∀ l, StackOver.Hom Q M(W l,N l,δ l))
      (B₀ : D[Q.X]) (BA : Fin n → D[Q.X])
      (d₀ : B₀ ⟶ B₀) (dA : ∀ j, BA j ⟶ BA j)
      (b₀ : ∀ l (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;(x 0).left.vcomp ev(F,m+1,d,i,l),s) →
        (B₀ ⟶ tg(Y,hQ,Z,s)))
      (bA : ∀ j l (s : I(Q,Y)),
        Cell(Q.X,schemeStack Y.scheme;(x j.succ).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,l),s) →
        (BA j ⟶ tg(Y,hQ,Z,s)))
      (E₀ : Fin (m+1) → StackFiniteLocallyFreeModule Q.X)
      (EA : ∀ j, Fin (k j+1) → StackFiniteLocallyFreeModule Q.X)
      (rA : ∀ j, Fin (k j+1) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
      (Ar : ∀ j, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (BA j)),
    (∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (z : V ⟶ F.scheme),
      y.snd.down.as = z ≫ i.left →
        (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as) →
    bigJFixed_centre_orbit hQ Z pt hW act α i (x 0) B₀ d₀ b₀ →
    (∃ L : Fin (m+1) → StackFiniteLocallyFreeModule M(F,m+1,d).X,
      (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule F (m+1) d
        (stableMapDMRealization_dm F (m+1) d).1
        (chosenStableMapMarkedCotangentPresentation F (m+1) d (stableMapDMRealization_dm F (m+1) d).1) j)) ∧
      (∀ j, E₀ j = stackFiniteLocallyFree_pullback (x 0).left (L j))) →
    (∀ j : Fin n, ∃ (P : PrestableTheory Y (k j+1) (β j)) (μ : P.CurveModel)
      (V : Cell(Q.X,P.B;(x j.succ).left.vcomp P.p,(x j.succ).left.vcomp P.p) → Prop)
      (ω : Cell(Q.X,P.B;(x j.succ).left.vcomp P.p,(x j.succ).left.vcomp P.p)),
      bigJFixed_section_loops pr₀ w₀ us actY t₀ (x j.succ) P V ∧ V ω ∧
      (∀ l, BigJFixedSurvivor ((x j.succ).left.vcomp P.p) ω μ.b l (EA j l) (rA j l)) ∧
      ∃ ew, bigJFixed_cartesian_orbit hQ Z pt hW act α (x j.succ) P μ ω (BA j) (dA j) (bA j) ew ∧
        bigJFixed_based_model hQ A₀ φY P (x j.succ) ew ω (Ar j).t (Ar j).l (Ar j).ψ O (Ar j).p (Ar j).m) →
    let B := Fin.cons (α := fun _ : Fin (n+1) => D[Q.X]) B₀ BA
    let dB := Fin.cons (α := fun l => B l ⟶ B l) d₀ dA
    let b := Fin.cons (α := fun j => ∀ l (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;(x j).left.vcomp ev(W j,N j,δ j,f j,l),s) → (B j ⟶ tg(Y,hQ,Z,s))) b₀ bA
    let E := Fin.cons (α := fun j => Fin (N j) → StackFiniteLocallyFreeModule Q.X) E₀ EA
    let r := Fin.cons (α := fun j => Fin (N j) → ∀ R : CommRingCat.{0},
      (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)) (fun _ _ _ => 1) rA
    bigJFixed_series_input hQ A₀ φY pt hW act α pr₀ t₀ w₀ us (actY := actY) N f δ x B dB b E r O Ar := by
  intro W f N δ Z x B₀ BA d₀ dA b₀ bA E₀ EA rA Ar fix cent lines arms B dB b E r
  obtain ⟨L,hL,hl⟩ := lines
  refine (bigJFixed_series_input_iff ..).mpr ⟨fix,cent,⟨L,hL,hl,fun _ => rfl⟩,?_⟩
  intro j
  exact ⟨β j,x j.succ,bA j,HEq.rfl,HEq.rfl,HEq.rfl,arms j⟩

end HodgeAtoms.Stack
