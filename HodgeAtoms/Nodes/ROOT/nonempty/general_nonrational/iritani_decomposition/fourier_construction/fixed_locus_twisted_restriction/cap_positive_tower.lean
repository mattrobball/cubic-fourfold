module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_finish

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)

open CategoryTheory.Pretriangulated

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "real" => complexAlgebraicSpaceRealization
local notation "Laur" => LaurentPolynomial ℂ

local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "wt" => fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
  (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)



/-- On a tower with prescribed centre cotangents, the stages and the
marked-line comparison may be constructed independently on each cover. -/
theorem capPositiveTower {r : Request} (Q₀ : FppfSliceStack SpecC)
    (hQ : IsSeparatedDMFiniteType (OnBase Q₀)) (kQ : ℤ)
    (value : rationalChowGroup (OnBase Q₀).X kQ)
    (B₀ : StackOver SpecC) (hB : IsSeparatedDMFiniteType B₀)
    (incB : StackOver.Hom B₀ (OnBase Q₀))
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)] (qF : StackOver.Hom B₀ (OnBase F))
    {B : Over (AlgSpace.ofScheme.obj SpecC)}
    (πF : StackOver.Hom ((OnBase F)) (StackOver.ofAlgSpace B))
    (hcF : coarseModuliSpaceDMStack ((OnBase F)) hF.1 hF.2.1 hF.2.2 B.left πF.left)
    (coeff : Lloc →+* Laur)
    (poly : Polynomial (OrdinaryCohomologyRing ((real).obj B) ℂ))
    (cap : EndCap[trivialEquivariantDMStack F hF 1])
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) Q₀ Q₀
      (trivialCoherentAction (yonedaGrp.obj Tgrp) Q₀.val) (𝟙 _) dQ) :
    let m := r.s
    let free := r.free
    let k₀ := r.k₀
    let j := r.j
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let Z := trivialEquivariantDMStack F hF 1
    let proj := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    ∀ (central : Fin (m+1) → StackFiniteLocallyFreeModule (OnBase Q₀).X)
      (_ : ∀ i x t, ((central i).pullback x).rank t = 1),
    let VQ := fun i => stackFiniteLocallyFree_pullback proj (central i)
    let φ := fun i => localizedEquivariantChernCap Q (VQ i) 1
    ∀ (node : Fin m → EndCap[Q]) (units : Fin m → (EndCap[Q])ˣ)
      (nil : ∀ i ∉ free, IsNilpotent (φ i.castSucc))
      (zQ : rationalChowGroup (OnBase Q₀).X kQ →+ LocalizedEquivariantChow Q)
      (testQ : LocalizedEquivariantChow Q →+ Laur)
      (b : ℕ) (σ : Fin b → Fin m)
      (_uniq : ∀ i ∈ free, ∃! a, σ a = i)
      (k : Fin b → ℕ) (_hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a)
    (A₀ : Fin b → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (_ha : ∀ i x, ∀ t : x.base, ((A₀ i).pullback x).rank t = 1)
    (newC : Lloc →+* Laur) (τ : Tgrp ⟶ Tgrp) (_ : TauCeti.GroupScheme.IsIsogeny τ)
    (α α' : ULift.{0} (Fin 1) →₀ ℤ)
    (_ : τ ≫ chr α = chr α')
    (_ : coeff (algebraMap _ Lloc (equivariantChowCharacterGenerator (r := 1) α)) = LaurentPolynomial.T 1)
    (_ : newC (algebraMap _ Lloc (equivariantChowCharacterGenerator (r := 1) α')) = LaurentPolynomial.T 1)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (_ : emb 0 = 0)
    (_ : ∀ i, τ ≫ chr (wt i) = chr (wt (emb i)))
    (Lold : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X),
    let old := (List.ofFn fun a => localizedEquivariantChernCap Z (Lold a) 1 ^
      Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    cap = old →
    ∀ (pQ : dmFiniteTypeProperStacks.IsProperStack (OnBase Q₀))
    (C : Over (AlgSpace.ofScheme.obj SpecC))
    (πC : StackOver.Hom ((OnBase Q₀)) (StackOver.ofAlgSpace C))
    (hcQ : coarseModuliSpaceDMStack ((OnBase Q₀)) hQ.1 hQ.2.1 hQ.2.2 C.left πC.left)
    (Y : Over SpecC) [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)],
    ∀ (pY : Fin (b+1) → StackOver.Hom (OnBase F) Rep(Y))
      (qY : Fin (b+1) → StackOver.Hom (OnBase Q₀) Rep(Y)),
    let V := (real).obj B
    let W := (real).obj C
    letI : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
    letI : ContinuousSMul ℂˣ V := trivialTorusAction_continuousSMul V
    letI : MulAction ℂˣ W := Action.instMulAction (Action.trivial (V := Type) ℂˣ W)
    letI : ContinuousSMul ℂˣ W := trivialTorusAction_continuousSMul W
    let j := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)).symm.toContinuousMap
    let evF := fun l => j.comp ((real).map (coarseModuliFactorOver hF πF hcF (pY l)).val).hom
    let evQ := fun l => j.comp ((real).map (coarseModuliFactorOver hQ πC hcQ (qY l)).val).hom
    ∀ (hp : ∀ l (t : ℂˣ) (x : V), evF l (t • x) = t • evF l x)
      (hq' : ∀ l (t : ℂˣ) (x : W), evQ l (t • x) = t • evQ l x)
      (β : Fin b → BorelCohomologyRing (ComplexPoint Y) ℂ) (z : BorelCohomologyRing (ComplexPoint Y) ℂ),
    let polF := fun l y => (borelTrivialActionPolynomialEquiv V (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evF l) (hp l) y)
    let s := fun l y => (borelTrivialActionPolynomialEquiv W (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evQ l) (hq' l) y)
    let pFword := (List.ofFn fun l => polF l.castSucc (β l)).prod * polF (Fin.last b) z
    let pQw := (List.ofFn fun l => s l.castSucc (β l)).prod * s (Fin.last b) z
    poly = pFword →
    let other := (List.ofFn fun a => if σ a ∈ free then 1 else
      localizedEquivariantChernCap Q (A₀ a) 1 ^ k a).prod
    (∀ x, testQ x = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj C)
      (localizedTrivialActionBettiCycleClass 1 Q₀ hQ pQ πC hcQ newC (other x)) pQw) →
    (∀ (dπ : _) (hdπ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) dπ)
    (corr : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1) →
      LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1))
    (_hm : ∀ x, RestrictedMovingEulerCorrection 1 F hF E desc (trivialEquivariantDMStack F hF 1)
      (trivialActionQuotientProjection Tgrp F dπ hdπ).left x (corr x))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    (cov : StackOver.Hom (OnBase G) B₀) (_ : cov.left.IsFiberwiseEquiv)
    (_ : IsProperMorphismDMStacks hg hB cov)
    (desc' : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase F))
    (inc : StackOver.Hom (OnBase G) (OnBase Q₀)) (_properInc : IsProperMorphismDMStacks hg hQ inc)

    (_ : IsProperMorphismDMStacks hg hF g)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp incB.left) inc.left)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp qF.left) g.left),
    let X := trivialEquivariantDMStack G hg 1
    let _Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    ∀ (inc₀ : X.action.action ⟶ Q.action.action)
      (_hi : IsProperMorphismDMStacks X.isDM Q.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action Q.stack Q.action inc₀)),
    ∀ (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc.left)
      ((equivariantQuotientMap X Q inc₀).vcomp πQ)),
    let Z := trivialEquivariantDMStack F hF 1
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    let π := (trivialActionQuotientProjection Tgrp F dπ hdπ).left
    ∀ (f : X.action.action ⟶ Z.action.action)
      (_hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f)),
    ∀ (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π)),
    let p := equivariantQuotientMap X Q inc₀
    let V₀ := fun i => stackFiniteLocallyFree_pullback p (VQ i)
    (∃ (UQ RQ : Fin m → StackFiniteLocallyFreeModule (Quo[Q]).X) (e : Fin m → ℕ),
    (∀ i ∉ free, node i = localizedEquivariantChernCap Q (RQ i) (e i)) ∧
    (∀ i ∉ free, (units i : EndCap[Q]) = localizedEquivariantChernCap Q (UQ i) 1) ∧
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((UQ i).pullback x).rank t = 1) ∧
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((RQ i).pullback x).rank t = e i) ∧
    let U := fun i => stackFiniteLocallyFree_pullback p (UQ i)
    let R := fun i => stackFiniteLocallyFree_pullback p (RQ i)
    ∃ u' : Fin m → (EndCap[X])ˣ,
    (∀ i ∉ free, IsNilpotent (localizedEquivariantChernCap X (V₀ i.castSucc) 1)) ∧
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) ∧
    Stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ V₀ U R) ∧
    (∃ L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X,
    (∀ i x, ∀ t : x.base, ((L₀ i).pullback x).rank t = 1) ∧
    let pb := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Z f) (L₀ i)
    let br := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q inc₀) (A₀ i)
    (∀ i : Fin b, σ i ∈ free → Nonempty (((pb i.castSucc).carrier ≅ (V₀ (σ i).castSucc).carrier))) ∧
    Nonempty (((pb (Fin.last b)).carrier ≅ (V₀ (Fin.last m)).carrier)) ∧
    (∀ i : Fin b, σ i ∉ free → Nonempty (((pb i.castSucc).carrier ≅ (br i).carrier))) ∧
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z
      (stackFiniteLocallyFree_pullback π E) 1 a)
    (∀ i, ∃ B a a', τ ≫ chr a = chr a' ∧ localizedEquivariantChernCap Z (Lold i) 1 = eu B a ∧
      localizedEquivariantChernCap Z (L₀ i) 1 = eu B a') ∧
      (∀ l V x, (pt(pY l,V).obj (pt(g,V).obj x)).down.as =
        (pt(qY l,V).obj (pt(inc,V).obj x)).down.as))) →
    CapGeometry (r := r) ⟨Q₀,hQ,kQ,value,φ,node,units,nil,zQ,testQ⟩ B₀ hB incB F hF qF πF hcF coeff poly cap E desc hdQ := by
  intro m free k₀ j Q Z proj central hr VQ φ node units nil zQ testQ b σ uniq k hk A₀ ha₀
    newC τ hτ α α' ha hcoe hnew emb hem hwt Lold old hcap pQ C πC hcQ Y act cont pY qY
    V W cmp evF evQ hp hq β z pullF pullQ pFword pQw hpoly other htest joint
  let a : Tower r := ⟨Q₀,hQ,kQ,value,φ,node,units,nil,zQ,testQ⟩
  refine capPositiveFinish a B₀ hB incB F hF qF πF hcF coeff poly cap E desc hdQ VQ (fun _ => rfl)
    (fun i => stackFiniteLocallyFree_pullback_rank proj _ _ (hr i)) b σ uniq k hk A₀ ha₀ newC
    τ hτ α α' ha hcoe hnew emb hem hwt Lold hcap pQ C πC hcQ Y pY qY hp hq β z hpoly htest ?_
  refine fun dπ hdπ corr hm G hg cov ce cp desc' hd g inc pi pg si sg inc₀ hi sq f hf sf => ?_
  have ans := joint dπ hdπ corr hm G hg cov ce cp desc' hd g inc pi pg si sg inc₀ hi sq f hf sf
  obtain ⟨UQ,RQ,e,hD,hu,ru,rr,unit,hn,he,st⟩ := ans.1
  obtain ⟨L₀,rl,ls,ll,lb,tw,eq⟩ := ans.2
  exact ⟨UQ,RQ,e,hD,hu,ru,rr,unit,hn,he,L₀,rl,ls,ll,lb,tw,eq,st⟩

end HodgeAtoms.BigJAssembly
