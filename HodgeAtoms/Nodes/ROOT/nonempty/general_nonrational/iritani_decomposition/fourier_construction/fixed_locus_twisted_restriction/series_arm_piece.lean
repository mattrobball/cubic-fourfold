module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_arm_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_summand_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_connected
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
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
  schemeStack_isDeligneMumford T

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local instance_reducible] schemeStack
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" => splitTorusOver base (ULift.{0} (Fin 1))
attribute [local instance] degreeStableMapProperty_isClosed
local notation "MX(" Y "," k "," degA ")" =>
    (
      ⟨(degreeStableMapProperty Y k degA).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k degA,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k degA⟩ : FppfSliceStack base)


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

local notation "aM(" X "," s ")" => sliceExtensionDmStackGroupAction (X).property.1 (X).property.2 s
local notation "ic(" T "," F "," X "," A "," inc ")" =>
  coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) (F).val) X A inc


open scoped MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "h₀" => (schemeStack_isDeligneMumford base).isAlgebraicStack
local notation "dmM(" Y "," k "," degA ")" => (stableMapDMRealization_properties.{0} Y k degA).2.2.2.1
local notation "dmG(" Y "," k "," degA ")" =>
  groupSchemeActionProduct_isDeligneMumford T₁ M(Y,k,degA) dmM(Y,k,degA)
local notation "algV" => (groupSchemeActionProduct_isDeligneMumford T₁ Base(base) (schemeStack_isDeligneMumford base)).isAlgebraicStack
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "pt₀" => Base(base)
local notation "out(" F ")" => (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) :
  StackOver.Hom (OnBase F) pt₀)
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

local notation "Idx" => (Fin 1 →₀ ℤ)
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
open scoped ZeroObject
open CategoryTheory.Pretriangulated DerivedCategory
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M
local notation "dn[" b "]" => Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) b
local notation "mon(" Q "," z "," κ ")" => fun R u =>
    (Scheme.Γ.map ((((Q).toBase.vcomp (schemeStackMap (Over.Hom.left z))).app
      ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial base κ)

/-- Isomorphic maps give isomorphic derived pullbacks. -/
theorem bigJFixed_series_pull_cell {A X : StackInGroupoids.{0}} (hA : IsDeligneMumford A)
    (hX : IsDeligneMumford X) (w w' : StackInGroupoids.Hom A X) (c : Cell(A,X;w,w')) (M : D[X]) :
    Nonempty ((dmStackDerivedPullback w hX hA).obj M ≅ (dmStackDerivedPullback w' hX hA).obj M) :=
  let r := Bicategory.rightUnitor (B := SchPseudofunctor.{0}) w
  ⟨((dmEtaleDerivedTriangleComparison (Pseudofunctor.StrongTrans.id (St X)) w w r hX hX hA).app M).symm ≪≫
    (dmEtaleDerivedTriangleComparison (Pseudofunctor.StrongTrans.id (St X)) w w' (r ≪≫ c) hX hX hA).app M⟩

/-- **One arm of an ordered gluing at every test stack.** The data of an arm give one integer for
every character such that at every test stack with a map to the fixed stack of the arm there are a
marked curve family with a section loop, the survivors of the lines of the arm, one based piece
with its section and domain actions, and at every character its section and domain weights. The dual
section weight and the domain weight fit in a triangle with the moving summand of the arm at that
character, and the rank of the domain weight is the given integer. -/
theorem bigJFixed_series_arm_piece (Y : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y.over]
    (hTor : IsSplitTorusOver T₁) (m : ℕ) (degA : H₂(Y))
    (z₀ : Over.mk (𝟙 base) ⟶ (Tor).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (cover τ δ : T₁ ⟶ T₁)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hT : IsDeligneMumford (groupSchemeActionProduct (T₁).X YS(Y)).X)
    (act : St (groupSchemeActionProduct (T₁).X YS(Y)).X ⟶ St (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[(T₁).X,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    [restricted : ModObj (T₁).X Y.over]
    {D : StackOver base}
    (ev : StackOver.Hom D (stableMapEquivariantChowStack Y T₁ hTor (m+1) degA (𝟙 T₁)).toStackOver)
    {c : ConnectedComponents (StackPoints D.X)}
    (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T₁ hTor (m+1) degA (𝟙 T₁)) ev c)
    (parts : BigJAssembly.Arm I.stack I.isDM m)
    (moving : Idx → D[(OnBase I.stack).X])
    (data : BigJFixedSeriesArmData Y hTor m degA z₀ cover τ δ A₀ φ₀ hT act α ev I parts moving) :
    let J := (T₁).X
    let ρ := (Iso₀).hom.hom.hom
    let pt := (z₀ ≫ ρ) ≫ cover.hom.hom
    let aY := (letI : ModObj (T₁).X Y.over := liftedTorusModObj Y.over; (schemeTargetAction T₁ Y.over).choose)
    let k := m+1
    let U := stableMapEquivariantChowStack Y T₁ hTor k degA (𝟙 T₁)
    let F := I.stack
    let G := Tor
    let i₀ := ic(T₁,F,MX(Y,k,degA),U.action,I.equivariant).left
    ∃ rk : (Fin 1 →₀ ℤ) → ℤ, ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (_ : GeometricPoint Q.X) (O : RelativeDmCotangentPresentation Q.toBase)
    (w : StackOver.Hom Q (OnBase F))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
    u₀.vcomp (actFst (G := G.X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G.X)).left) →
    u₀.vcomp pr[G.X,Q] = Pseudofunctor.StrongTrans.id (St Q.X) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
    sQ ≫ₛ actFst (G := G.X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left →
    ∀ (hq : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G.X Q = Pseudofunctor.StrongTrans.id (St Q.X))
    (x : StackOver.Hom Q M(Y,k,degA)) (_ : Cell(Q.X,M(Y,k,degA).X; w.left.vcomp i₀, x.left))
    {B₁ C₁ : StackInGroupoids.{0}} (j : StackInGroupoids.Hom Q.X B₁)
    (pK : StackInGroupoids.Hom B₁ C₁) (projA : StackInGroupoids.Hom C₁ (OnBase F).X)
    (_ : Cell(Q.X,(OnBase F).X; w.left, (j.vcomp pK).vcomp projA)),
    let tgt := actFst (G := G.X) Q.toBase ≫ₛ schemeStackMap (ρ.left ≫ cover.hom.hom.left)
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let sI := fun (i : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) X
    ∃ (B : D[Q.X]) (s : B ⟶ B)
      (b : ∀ (l : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,degA,l).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (B ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)))
      (Ar : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)
      (y : Ar.P ⟶ Ar.P),
    (∃ (P : PrestableTheory Y k degA) (curve : P.CurveModel)
      (V : Cell(Q.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p) → Prop)
      (ω : Cell(Q.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
      @bigJFixed_section_loops Y k degA Q _ pr[G.X,Q] u₀ sQ us J inferInstance aY tgt x P V ∧ V ω ∧
      (∀ l, BigJFixedSurvivor (x.left.vcomp P.p) ω curve.b l (PB j (PB pK (PB projA (parts.line l))))
        (mon(Q,z₀,dn[parts.weight l]))) ∧
      ∃ ew, bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P curve ω B s b ew ∧
        bigJFixed_based_model hQ A₀ φ₀ P x ew ω Ar.t Ar.l Ar.ψ O Ar.p Ar.m) ∧
    Triangle.mk Ar.p Ar.t Ar.m ∈ distTriang D[Q.X] ∧
    (Ar.t ≫ y = Ar.l ≫ Ar.t ∧ y ≫ Ar.m = Ar.m) ∧
    PerfectAmplitudeComplex Q.X hQ.1 Ar.P ∧
    ∀ i : Fin 1 →₀ ℤ, ∃ (E Ya Fi : D[Q.X]) (Rb : Retract Fi B) (Ta : Retract Ya Ar.P),
      bigJFixed_spectral_retract (s - sI i B) Rb ∧
      bigJFixed_spectral_retract ((fun v : Ar.P ⟶ Ar.P => v ≫ v)^[2] (y - sI i Ar.P)) Ta ∧
      (∃ (a : E ⟶ complexDual Fi) (δ : Ya ⟶ E⟦(1 : ℤ)⟧),
        Triangle.mk a (complexDualMap Rb.r ≫ (Ar.ψ ≫ Ar.t) ≫ Ta.r) δ ∈ distTriang D[Q.X]) ∧
      Nonempty (E ≅ (dmStackDerivedPullback (j.vcomp (pK.vcomp projA)) I.isDM.1 hQ.1).obj
        (Function.extend parts.s moving (fun _ => 0) i)) ∧
      ∀ q : GeometricPoint Q.X, Rk(hQ.1,q,Ya) = rk i := by
  intro J ρ pt aY k U F G i₀
  obtain ⟨actS,hs,mu,E,e₁,hmov,P,curve,hf,UU,A,ha,e₀,hr,e₂,e₃,Θ,h0,hwt,-,-,fam⟩ := data.out
  have : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected I.isComponent
  obtain ⟨rk,piece⟩ := bigJFixed_series_piece P curve A₀ φ₀ pt hT act α E.underlying.presentation
    E.underlying.morphism (e₀.hom ≫ A.homotopyFiber.inclusion) UU.transitivity
    (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') F I.isDM.1 i₀ e₁ e₂ e₃ Θ hK z₀ hz τ parts.s hwt
    (mkSplitTorusWeightSummandsObjData 1 F I.isDM.1 _ e₁)
    (fun l => bigJFixed_pulled_summand_perfect P.theory.hM I.isDM.1 i₀ (bigJFixed_obstruction_perfect E.underlying) _ _)
    (fun l => bigJFixed_pulled_summand_perfect P.theory.hM I.isDM.1 i₀
      (bigJFixed_obstruction_perfect P.theory.pot) _ _)
  refine ⟨rk,fun {Q} hQ gp O w u₀ hu hu' sQ hs hq x cx {B₁ C₁} j pK projA cw => ?_⟩
  obtain ⟨V₀,hV,v,hv,actv,surv⟩ := fam hQ w u₀ hu sQ hs hq x cx
  obtain ⟨B,s,b,Ar,y,Vx,d,Θx,⟨ew,orb,mod⟩,-,tri,hy,hP,-,wt⟩ := piece hQ gp x O w cx v actv
  refine ⟨B,s,b,Ar,y,⟨P,curve,V₀,v,hV,hv,fun l => ?_,ew,orb,mod⟩,tri,hy,hP,fun i => ?_⟩
  · refine surv hu' j pK projA cw l _ ?_
    ext a
    exact (Finsupp.embDomain_apply_self Equiv.ulift.symm.toEmbedding _ (Equiv.ulift a)).trans
      (Finsupp.embDomain_apply_self Equiv.ulift.toEmbedding (parts.weight l) a)
  obtain ⟨A₁,R₀,X,U₁,Pr,Pt,M,-,p₂,p₃,-,-,t₂,hit,miss,hrk⟩ := wt i
  refine ⟨A₁,X,U₁,M,Pt,p₂,p₃,t₂,?_,hrk⟩
  by_cases hi : i ∈ Set.range parts.s
  · obtain ⟨l,rfl⟩ := hi
    obtain ⟨e⟩ := hit l rfl
    obtain ⟨e'⟩ := bigJFixed_series_pull_cell hQ.1 I.isDM.1 w.left (j.vcomp (pK.vcomp projA))
      (cw ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) j pK projA) (moving l)
    rw [parts.s.injective.extend_apply]
    subst hmov
    exact ⟨e.symm ≪≫ e'⟩
  · rw [Function.extend_apply' _ _ _ hi]
    have := dmStackDerivedPullback_additive (j.vcomp (pK.vcomp projA)) I.isDM.1 hQ.1
    exact ⟨(miss hi).iso ((dmStackDerivedPullback (j.vcomp (pK.vcomp projA)) I.isDM.1 hQ.1).map_isZero (isZero_zero _))⟩

end HodgeAtoms.Stack
