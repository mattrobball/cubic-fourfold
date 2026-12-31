module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_block
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sections_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_nontrivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_const
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_summand_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_side_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit.api
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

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
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "SDM" T:max =>
  schemeStack_isDeligneMumford T

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" => splitTorusOver base (ULift.{0} (Fin 1))
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

open scoped MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ

local notation "C₀(" P ")" => (⟨(P).B,(P).theory.b⟩ : StackOver base)

local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (curve : P.CurveModel)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (z₀ z₁ : Over.mk (𝟙 base) ⟶ (Tor).X) (cover : T₁ ⟶ T₁)
    (aY : DmStackGroupAction (G := (T₁).X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (hT : IsDeligneMumford (groupSchemeActionProduct (T₁).X YS(Y)).X)
    (act : St (groupSchemeActionProduct (T₁).X YS(Y)).X ⟶ St (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[(T₁).X,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    {F : FppfSliceStack base} (hF : IsSeparatedDMFiniteType (OnBase F))
    (i₀ : StackOver.Hom (OnBase F) M(Y,k,Δ))
    (weight : Fin k → (ULift.{0} (Fin 1) →₀ ℤ)) (line : Fin k → StackFiniteLocallyFreeModule (OnBase F).X)
    (g : StackOver.Hom (OnBase F) C₀(P))
    (R' : RelativePerfectObstructionTheory (X := (OnBase F).X) (Y := P.B) g.left hF.1 P.theory.hB)
    {F₁ : Over base}
    (AF : RelativeDmCotangentPresentation (schemeStackMap F₁.hom))
    (j₁ : StackInGroupoids.Hom (schemeStack F₁.left) (schemeStack Y.scheme))
    (r : (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K) ⟶
      complexDual (AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack))


open CategoryTheory.Pretriangulated in
seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- The fixed sections of a connected arm, their cotangent identity, and their marked
value after pullback through a product. On any test the same sections occur as the
spectral summand. The unipotent domain has a common rank on all tests. -/
theorem bigJFixed_class_arms [ConnectedSpace (StackPoints (OnBase F).X)]
    (hK : IsBundleComplex K)
    (block : BigJFixedArmBlock P curve A₀ φ₀ z₀ z₁ cover aY hT act α hF i₀ weight line g R' AF j₁ r)
    (m : Fin k) (endA : StackInGroupoids.Hom (OnBase F).X (schemeStack F₁.left))
    (hu : Cell((OnBase F).X,schemeStack base; endA.vcomp (schemeStackMap F₁.hom),(OnBase F).toBase))
    (ζ : Cell((OnBase F).X,schemeStack Y.scheme; i₀.left.vcomp ev(Y,k,Δ,𝟙 Y.over,m),endA.vcomp j₁)) :
    let T := complexDual (AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack)
    ∃ (X₁ N₁ : D[(OnBase F).X]) (kk : complexDual X₁ ⊞ N₁ ≅ DerivedCategory.Q.obj R'.resolution)
      (a : X₁ ⟶ (dmStackDerivedPullback endA (SDM F₁.left) hF.1).obj T) (rk₀ : ℤ),
    (∃ W : D[(OnBase F).X], Nonempty (Retract X₁ W) ∧
      ∃ E : (etaleLocallyPerfect (OnBase F).X.toSchPseudofunctor).FullSubcategory,
        Nonempty (W ≅ (etaleDerivedModuleEquivalence (OnBase F).X hF.1).functor.obj E.obj.obj)) ∧
    (∀ dt : Cell((OnBase F).X,schemeStack base; endA.vcomp (schemeStackMap F₁.hom),g.left.vcomp P.theory.b),
      pullbackToDual hF.1 (SDM F₁.left) endA (AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack) ≫
        complexDualMap a ≫ (Iso.refl (complexDual X₁)).inv ≫
        (biprod.inl : complexDual X₁ ⟶ complexDual X₁ ⊞ N₁) ≫ kk.hom ≫ R'.morphism =
      (RelativeDmCotangentDescent (SDM F₁.left) hF.1 (SDM base).isAlgebraicStack P.theory.hB
        (schemeStackMap F₁.hom) g.left endA P.theory.b dt AF R'.presentation).val) ∧
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (w : StackOver.Hom Q (OnBase F))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct (Tor).X Q).X),
    u₀.vcomp (actFst (G := (Tor).X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := (Tor).X)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct (Tor).X Q).X),
    sQ ≫ₛ actFst (G := (Tor).X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left →
    ∀ (hq : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor (Tor).X Q = Pseudofunctor.StrongTrans.id (St Q.X))
    (_hid : u₀.vcomp pr[(Tor).X,Q] = Pseudofunctor.StrongTrans.id (St Q.X))
    (x : StackOver.Hom Q M(Y,k,Δ)) (_c : Cell(Q.X,M(Y,k,Δ).X; w.left.vcomp i₀.left, x.left))
    (O : RelativeDmCotangentPresentation Q.toBase)
    {B C : StackInGroupoids.{0}} (j : StackInGroupoids.Hom Q.X B)
    (pK : StackInGroupoids.Hom B C) (projA : StackInGroupoids.Hom C (OnBase F).X)
    (_fac : Cell(Q.X,(OnBase F).X; w.left, (j.vcomp pK).vcomp projA))
    (κ : Fin k → Fin 1 →₀ ℤ) (_hκ : ∀ i, up[κ i] = weight i),
    let tgt := actFst (G := (Tor).X) Q.toBase ≫ₛ schemeStackMap (((Iso₀).hom.hom.hom).left ≫ cover.hom.hom.left)
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let pt := (z₀ ≫ (Iso₀).hom.hom.hom) ≫ cover.hom.hom
    let mono := fun (κ : Fin 1 →₀ ℤ) (R : CommRingCat.{0}) (y : (St Q.X).obj ⟨op (Spec R)⟩) =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap z₀.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj y).down.as.op) (splitTorusMonomial base κ)
    ∃ (BA : D[Q.X]) (dA : BA ⟶ BA)
      (bA : ∀ l (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(Y,k,Δ,𝟙 Y.over,l),s) →
        (BA ⟶ tg(Y,hQ,(complexDual K),s)))
      (Ar : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) BA)
      (y : Ar.P ⟶ Ar.P) (Ya Ca : D[Q.X]) (Ta : Retract Ya Ar.P) (ka : Ya ⊞ Ca ≅ Ar.P)
      (Fs : D[Q.X]) (Ps : Retract Fs BA),
    (∃ (P : PrestableTheory Y k Δ) (crv : P.CurveModel)
      (V₀ : Cell(Q.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p) → Prop)
      (ω : Cell(Q.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
      @bigJFixed_section_loops Y k Δ Q _ pr[(Tor).X,Q] u₀ sQ us (T₁).X inferInstance aY tgt x P V₀ ∧ V₀ ω ∧
      (∀ l, BigJFixedSurvivor (x.left.vcomp P.p) ω crv.b l (PB j (PB pK (PB projA (line l)))) (mono (κ l))) ∧
      ∃ ew, bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P crv ω BA dA bA ew ∧
        bigJFixed_based_model hQ A₀ φ₀ P x ew ω Ar.t Ar.l Ar.ψ O Ar.p Ar.m) ∧
    (Ar.t ≫ y = Ar.l ≫ Ar.t ∧ y ≫ Ar.m = Ar.m) ∧
    Triangle.mk Ar.p Ar.t Ar.m ∈ distTriang D[Q.X] ∧
    PerfectAmplitudeComplex Q.X hQ.1 Ar.P ∧
    bigJFixed_spectral_retract ((fun v : Ar.P ⟶ Ar.P => v ≫ v)^[2] (y - 𝟙 Ar.P)) Ta ∧
    biprod.inl ≫ ka.hom = Ta.i ∧
    Nonempty ((dmStackDerivedPullback w.left hF.1 hQ.1).obj N₁ ≅ Ca) ∧
    bigJFixed_based_domain (Q := Q) (B := C₀(P)) hQ.1 (SDM base).isAlgebraicStack O
      P.theory.hB (w.left ≫ g.left) Ar.m ∧
    (∀ z : GeometricPoint Q.X, bigJFixed_point_rank hQ.1 z Ya = rk₀) ∧
    bigJFixed_spectral_retract (dA - 𝟙 BA) Ps ∧
    (∀ (t' t : I(Q,Y)) (R : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp ev(Y,k,Δ,𝟙 Y.over,m),t'))
        (ι₁ : Cell(Q.X,schemeStack Y.scheme;t',t)),
      bA m t (R ≪≫ ι₁) = bA m t' R ≫ (dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ι₁).hom.app (complexDual K)) ∧
    ∀ {U C : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (hC : IsDeligneMumford C)
      (b : StackInGroupoids.Hom U (OnBase F).X) (h : StackInGroupoids.Hom Q.X U)
      (q : StackInGroupoids.Hom U (schemeStack F₁.left))
      (pr : StackInGroupoids.Hom C (schemeStack F₁.left)) (uB : StackInGroupoids.Hom Q.X C)
      (_c₁ : Cell(Q.X,(OnBase F).X; h.vcomp b,w.left))
      (ε : Cell(U,schemeStack F₁.left; b.vcomp endA,q))
      (η₁ : Cell(Q.X,schemeStack F₁.left; h.vcomp q,uB.vcomp pr))
      (ζ' : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp ev(Y,k,Δ,𝟙 Y.over,m),(uB.vcomp pr).vcomp j₁)),
    ∃ ρ : (dmStackDerivedPullback h hU hQ.1).obj ((dmStackDerivedPullback b hF.1 hU).obj X₁) ≅ Fs,
      (dmStackDerivedPullback h hU hQ.1).map
        ((dmStackDerivedPullback b hF.1 hU).map a ≫
          ((dmDerivedPullbackCompIso endA b (SDM F₁.left) hF.1 hU).symm ≪≫
            dmEtaleDerivedTwoMorphism (SDM F₁.left) hU ε).hom.app T) ≫
        (dmEtaleDerivedTriangleComparison q h (uB.vcomp pr) η₁ hU (SDM F₁.left) hQ.1).hom.app T ≫
        (dmDerivedPullbackCompIso pr uB (SDM F₁.left) hC hQ.1).hom.app T =
      ρ.hom ≫ Ps.i ≫
        (bA m ((uB.vcomp pr).vcomp j₁) ζ' ≫
          (dmDerivedPullbackCompIso j₁ (uB.vcomp pr) (SDM Y.scheme) (SDM F₁.left) hQ.1).hom.app (complexDual K) ≫
          (dmDerivedPullbackCompIso pr uB (SDM F₁.left) hC hQ.1).hom.app
            ((dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K))) ≫
        (dmStackDerivedPullback uB hC hQ.1).map ((dmStackDerivedPullback pr (SDM F₁.left) hC).map r) := by
  intro T
  obtain ⟨X₁,N₁,S,kk,v,hv,ha,J,N,L,r₀,a₀,tr,out,e₁,e₂,e₃,Θ,hN,tests⟩ := block.out
  let a := S.i ≫ v m (endA.vcomp j₁) ζ ≫
    (dmDerivedPullbackCompIso j₁ endA (SDM Y.scheme) (SDM F₁.left) hF.1).hom.app (complexDual K) ≫
    (dmStackDerivedPullback endA (SDM F₁.left) hF.1).map r

  let W₁ := mkSplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i₀.left P.theory.hM hF.1).obj N) e₁
  let W₂ := mkSplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i₀.left P.theory.hM hF.1).obj
    (DerivedCategory.Q.obj P.theory.pot.resolution)) e₂
  have h₁ := bigJFixed_pulled_summand_perfect P.theory.hM hF.1 i₀.left hN W₁ 1
  have h₂ := bigJFixed_pulled_summand_perfect P.theory.hM hF.1 i₀.left
    (bigJFixed_obstruction_perfect P.theory.pot) W₂ 1
  have rank : ∃ r : ℤ, ∀ z : GeometricPoint (OnBase F).X,
      bigJFixed_point_rank hF.1 z (W₂.summand 1) - bigJFixed_point_rank hF.1 z (W₁.summand 1) = r := by
    by_cases hz : Nonempty (GeometricPoint (OnBase F).X)
    · obtain ⟨z⟩ := hz
      exact ⟨_,fun z' => congrArg₂ (· - ·) (bigJFixed_point_rank_const hF.1 h₂ z' z)
        (bigJFixed_point_rank_const hF.1 h₁ z' z)⟩
    · exact ⟨0,fun z => (hz ⟨z⟩).elim⟩
  obtain ⟨rk₀,hrk⟩ := rank
  refine ⟨X₁,N₁,kk,a,rk₀,⟨_,⟨S⟩,bigJFixed_sections_perfect P hF.1 i₀.left hK⟩,?_,?_⟩
  · intro dt
    rw [Iso.refl_inv, Category.id_comp]
    exact ha m endA hu ζ dt
  intro Q hQ w u₀ hu₀ sQ hsQ hq hid x cl O B C j pK projA fac κ hκ tgt us pt mono
  obtain ⟨V₀,loops,ω,hω,-,test,surv⟩ := tests hQ w u₀ hu₀ sQ hsQ hq x cl
  obtain ⟨u,d,t,s,bA,Θx,D,y,c,i,φ,-,-,orb,mod,-,⟨-,hy,hm⟩,-,-,spl,w1,w2,w3,dom,sp,mov⟩ := (test O).out
  let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
  have one (A : D[Q.X]) : derivedUnitAction (Z := Q.X)
      (dmMonomialEndo g₁ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))) A = 𝟙 A :=
    bigJFixed_point_trivial g₁ A
  obtain ⟨X₄,P₄,hX⟩ := (bigJFixed_series_split_iff ..).mp spl _ _ _ _
    ((bigJFixed_series_torus_iff ..).mp w1 1 W₁)
    ((bigJFixed_series_torus_iff ..).mp w2 1 W₂)
    ((bigJFixed_series_torus_iff ..).mp w3 1 (mkSplitTorusWeightSummandsObjData 1 F hF.1 _ e₃))
  have h₄ := ((bigJFixed_series_summand_iff ..).mp hX).2.1
  have h₅ := (bigJFixed_spectral_retract_iff ..).mp h₄
  obtain ⟨C₄,k₄,h1,h2,-⟩ := bigJFixed_domain_complement P₄ _ h₅.1 h₅.2.1 h₅.2.2
  have iso := mov P₄ k₄ h₄ h2
  have conv₁ {A X : D[Q.X]} {s e : A ⟶ A} {T : Retract X A} (h : e = 𝟙 A)
      (H : bigJFixed_spectral_retract (s - e) T) : bigJFixed_spectral_retract (s - 𝟙 A) T := by
    subst h
    exact H
  have conv₄ {A X : D[Q.X]} {s e : A ⟶ A} {T : Retract X A} (h : e = 𝟙 A)
      (H : bigJFixed_spectral_retract (((s - e) ≫ (s - e)) ≫ (s - e) ≫ (s - e)) T) :
      bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[2] (s - 𝟙 A)) T := by
    subst h
    exact H
  have sp' := conv₁ (one _) sp
  have h₆ := conv₄ (one _) h₄

  have perf := bigJFixed_based_perfect (hm := mod) ..
  have marks := ((bigJFixed_cartesian_orbit_iff ..).mp orb).1
  refine ⟨_,s,bA,D,y,X₄,C₄,P₄,k₄,_,_,⟨P,curve,V₀,ω,loops,hω,
    fun l => surv hid j pK projA fac l (κ l) (hκ l),Iso.refl _,orb,mod⟩,
    ⟨hy,hm⟩,bigJFixed_based_triangle (hm := mod) ..,perf,h₆,h1,iso,dom,?_,sp',?_,?_⟩
  · intro z
    obtain ⟨δ,tri,-⟩ := ((bigJFixed_series_summand_iff ..).mp hX).2.2.2
    have ht := bigJFixed_point_rank_triangle hQ.1 z tri
      (perfectAmplitudeComplex_dmPullback w.left hF.1 hQ.1 h₁)
      (perfectAmplitudeComplex_dmPullback w.left hF.1 hQ.1 h₂)
      (perfectAmplitudeComplex_of_retract P₄ perf)
    have hsub := sub_eq_of_eq_add' ht
    exact hsub.symm.trans ((congrArg₂ (· - ·)
      (bigJFixed_point_rank_pullback hF.1 hQ.1 w.left z (W₂.summand 1))
      (bigJFixed_point_rank_pullback hF.1 hQ.1 w.left z (W₁.summand 1))).trans (hrk _))
  · intro t' t R ι₁
    obtain ⟨_,_,_,-,values⟩ := (bigJFixed_model_marks_iff ..).mp marks m
    rw [values t (R ≪≫ ι₁),values t' R]
    have assoc {A B C D E G : D[Q.X]} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
        {k : D ⟶ G} {l : D ⟶ E} {r : E ⟶ G} (hk : k = l ≫ r) :
        f ≫ g ≫ h ≫ k = (f ≫ g ≫ h ≫ l) ≫ r := by
      rw [hk,Category.assoc,Category.assoc,Category.assoc]
    exact assoc _ _ _ (dmEtaleDerivedTwoMorphism_trans_app (SDM Y.scheme) hQ.1 R ι₁ (complexDual K))
  intro U C' hU hC b h q pr uB c₁ ε η₁ ζ'
  have δ : Cell(Q.X,schemeStack F₁.left; w.left.vcomp endA,uB.vcomp pr) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₁.symm endA ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) h b endA ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) h ε ≪≫ η₁
  have ηY : Cell(Q.X,schemeStack Y.scheme; w.left.vcomp (endA.vcomp j₁),(uB.vcomp pr).vcomp j₁) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) w.left endA j₁).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) δ j₁
  have sq := bigJFixed_marked_side_value hF hQ (complexDual K) (𝟙 Y.over) i₀ x w.left cl
    P curve P.theory.F (Iso.refl _) (Iso.refl _) v bA hv marks hU hC j₁ endA b h q pr uB
    c₁ ε η₁ δ m ζ ζ' ηY r S (Iso.refl ((dmStackDerivedPullback b hF.1 hU).obj X₁))
  extract_lets e a' at sq
  have clean {A : D[(OnBase F).X]} {B : D[Q.X]}
      (l : (dmStackDerivedPullback w.left hF.1 hQ.1).obj A ≅ B) :
      (dmStackDerivedPullback w.left hF.1 hQ.1).mapIso (Iso.refl A) ≪≫ l ≪≫ (Iso.refl B).symm = l := by
    exact (congrArg (fun i => i ≪≫ l ≪≫ (Iso.refl B).symm)
      (Functor.mapIso_refl (dmStackDerivedPullback w.left hF.1 hQ.1) A)).trans
        ((Iso.refl_trans _).trans (Iso.trans_refl l))
  have he : e = (dmEtaleDerivedTriangleComparison i₀.left w.left x.left cl hF.1 P.theory.hM hQ.1).app
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism
        (TauCeti.Stack.twoFiberProduct.fst.{1,0} P.p P.q) P.theory.hM P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))) :=
    clean _
  rw [he] at sq
  simp only [Iso.refl_hom, Category.id_comp, Functor.mapIso_refl, Iso.refl_trans, Iso.app_hom] at sq
  refine ⟨(dmEtaleDerivedTriangleComparison b h w.left c₁ hU hF.1 hQ.1).app X₁,?_⟩
  exact sq

end HodgeAtoms.Stack
