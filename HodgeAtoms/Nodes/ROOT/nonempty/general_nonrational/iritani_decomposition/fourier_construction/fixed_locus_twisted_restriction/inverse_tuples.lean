module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.disjoint_moment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coord_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.independent
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_endpoint.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.occupied_leg
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_branches
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_evaluations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_contraction
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory
namespace HodgeAtoms
open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open scoped TensorProduct

open AlgebraicTopology.Singular


open Stack TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Pseudofunctor.StrongTrans
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)



open scoped Classical


attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false
open scoped Bicategory
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _


set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- Expand the ordered contraction over represented central classes and
actual inverse components. Each component has its own torus cover, a
single formula for all powers, and an endpoint map on all test schemes. -/
theorem bigJFixed_inverse_tuples :
    ∀ (Y : SmoothProjectiveComplexVariety) [_actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q),
        let B := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        let res := fun x : B => (borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
          (fun _ _ => rfl)).symm (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq x)
    ∀ {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
      {N : ℕ},
    letI : Module Λ B := Module.compHom B
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (bd : Fin N → B)
      (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
        (if i = j then 1 else 0))
      (δ : Fin N → ℕ) (_hb : ∀ j k, k ≠ δ j → (b j) k = 0)
      (deg : I → ℕ) (_hφ : ∀ r, φ r ∈ DirectSum.summand ℂ (cohomologyPart F) (deg r)),
    let coord := fun x r => TensorProduct.rid ℂ Laur
      ((φ.coord r).lTensor Laur (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))


    ∀ (D : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom →
        (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)

      (_ : IsBigJFixedInverse Y b D)

      (emb : ↥(effectiveNumericalCurveClasses F.over.hom) →+ ↥(effectiveNumericalCurveClasses Y.over.hom))
      (m : ℕ) (d₀ : effectiveNumericalCurveClasses Y.over.hom) (j₀ : ℕ)
      (w : Fin m → Fin N) (k : Fin m → ℕ) (s : ℕ) (e₀ : effectiveNumericalCurveClasses F.over.hom)
      (σ : Fin m → Fin s) (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
      (_ : (e₀ ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e₀ + ∑ i, d i = d₀)
      {q : ℕ} (u : Fin q ↪ Fin s) (last : I → Laur),
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    ∀ stable : ∀ l, d (u l) ≠ 0 ∨ 3 ≤ (slots (u l)).card + 1,
    let Param := {p : ℕ × ↥(effectiveNumericalCurveClasses Y.over.hom) // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let pack := fun l => (⟨((slots (u l)).card,d (u l)),stable l⟩ : Param)
    let m₁ := fun l : Param => l.val.1
    let J := fun l : Param => ↥(representedStableMapNumericalFiber Y l.val.2)
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∃ ρ : ∀ l, J l → {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun l (j : J l) =>
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T hT (m₁ l+1) j.val.2 (𝟙 T)
    ∃ R : ∀ l j, ReparametrizedHomotopyFixedData (Z l j).stack (Z l j).action,
    let K := fun l j => ConnectedComponents (StackPoints (R l j).stackOver.X)
    let good := fun (l : Param) =>
      let m₀ := m₁ l
      let n := m₀ + 1
      let Z := Z l
      let ρ := ρ l
      let R := R l
      let K := K l
      let J := J l
      fun (j : J) (inc : ∀ c, FixedComponentLocalizationInclusion (Z j) (R j).toOriginalOver c)
          (nil : K j → Prop) (summand : K j → (Fin n → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur) =>
      let β := j.val.2
      let basis := fun l => b l
      let b := ρ j
      let R := R j
      let I := inc
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
      let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
      let M := X.toStackOver
      let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
      let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
      let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
      let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
      (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
      ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
        (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
        (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
        (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
          (inferInstance : Flat (T).X.hom))
        (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
        E.underlying.HasRanks r₁ r₀ ∧
        let v := (r₀ : ℤ) - r₁
        v = gwVirtualDimension Y n β ∧
        let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
        ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
          (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
          (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
          (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
            X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
            E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
          (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) ∧
          (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
            (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
            TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
          coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
            (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
          let cap := fun c i => localizedEquivariantChernCap (F c)
            (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack X.stack
              (F c).action X.action (I c).equivariant).left (L i)) 1
          (∀ c, nil c ↔ IsNilpotent (cap c (Fin.last m₀))) ∧
          ∀ c : K j, ¬ nil c →
          ∃ ψ : (Module.End (Localization (equivariantChowDenominators.{0} 1))
            (LocalizedEquivariantChow (F c)))ˣ,
          ↑ψ = cap c (Fin.last m₀) ∧
          let G := (F c).toStackOver
          ∃ (proper : dmFiniteTypeProperStacks.IsProperStack G)
            (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
            (hc : coarseModuliSpaceDMStack G (I c).isDM.1 (I c).isDM.2.1 (I c).isDM.2.2 U.left π.left),
          let A := complexAlgebraicSpaceRealization.obj U
          letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
          letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
          let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
          let homeo := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
          let ev := fun i : Fin n =>
            let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
              R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
            let f := (coarseModuliFactorOver (I c).isDM π hc
              (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
            homeo.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
          ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
          ∀ idx k l, summand c idx k l =
            bigJFixed_componentScalar A
              (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
                ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
                  (LocalizedEquivariantChow (F c)))
                  (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))))
              ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod)
    ∃ (_ : ∀ l j, Fintype (K l j))
      (inc : ∀ l j c, FixedComponentLocalizationInclusion (Z l j) (R l j).toOriginalOver c)
      (nil : ∀ l j, K l j → Prop)
      (H : ∀ l j, K l j → (Fin (m₁ l+1) → Fin N) → (Fin (m₁ l) → ℕ) → ℤ → Laur),
    (∀ l j, good l j (inc l j) (nil l j) (H l j)) ∧
    let X := fun l j c => StackOver.ofSlice (inc l j c).stack.val
      (inc l j c).stack.property.1 (inc l j c).stack.property.2
    let f := fun l (j : J l) (c : K l j) (a : Fin (m₁ l+1)) =>
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      cmp (inc l j c).component (cmp (R l j).toOriginalOver
        (stableMapMarkedEvaluationOver Y T hT (m₁ l+1) j.val.2 (𝟙 T) a))
    let hit := fun l j c => ∃ (x : (X l j c).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F.scheme),
      p ≫ i.left = (((f l j c (Fin.last (m₁ l))).left.app ⟨op S⟩).toFunctor.obj x).down.as
    let e := fun l j => (Fintype.equivFin (K l j)).symm
    let U := fun l => Σ j, {a : Fin (Fintype.card (K l j)) //
      ¬ nil l j (e l j a) ∧ hit l j (e l j a)}
    let idx := fun l (x : U l) => e l x.1 x.2.val
    let Y₁ := fun l (x : U l) => X l x.1 (idx l x)
    let map := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
    ∃ endpt : ∀ l j c, hit l j c → StackOver.Hom (X l j c) Rep(F.over),
    (∀ l x, dmFiniteTypeProperStacks.IsProperStack (Y₁ l x)) ∧
    (∀ l j c hh V z, pt(map,V).obj (pt(endpt l j c hh,V).obj z) =
      pt(f l j c (Fin.last (m₁ l)),V).obj z) ∧
    let src := fun j => coord (b j)
    let dual := fun j => coord (bd j)
    let leg := fun i t r => bigJFixed_leg δ src dual D (slots i).card
      (d i) (fun a => k (ord i a)) t (fun a => w (ord i a)) r
    let P := fun l (x : U (pack l)) (t : ℕ) r => (-1 : Laur)^(t+1) * ∑ j, (-1 : Laur)^δ j *
      H (pack l) x.1 (idx (pack l) x) (Fin.snoc (α := fun _ => Fin N) (fun a => w (ord (u l) a)) j)
        (fun a => k (ord (u l) a)) t * dual j r
    let inv := ∑ a : Fin m, ∑ b : Fin m,
      if a < b ∧ σ b < σ a then δ (w a) * δ (w b) else 0
    let Tuple := ↥(representedStableMapNumericalFiber F e₀) × (∀ l, U (pack l))
    let ev := fun (x : Tuple) (t : Fin s → ℕ) => ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → I,
      (∏ l, P l (x.2 l) (t (u l)) (v (u l).castSucc)) *
      (∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc)) *
      last (v (Fin.last s)) * eulerTwistedCorrelatorFixedClass F hw V (s+1)
        x.1.val.2 (fun i => φ (v i)) (Fin.snoc (α := fun _ => ℕ) t j₀)
    (∀ l t r, leg (u l) t r = ∑ x, P l x t r) ∧
    (∑ x, ∑ᶠ t, ev x t) = ∑ᶠ t, bigJFixed_rawContraction emb δ src dual last D
      (fun m e v => eulerNormalizationTwistedCorrelator F hw V m e (fun i => φ (v i)))
      m d₀ j₀ w k s e₀ t σ d := by
  classical
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let act : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res I _ _ φ N
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd δ hb deg hφ coord D hD emb m d₀ j₀ w k s e₀ σ d hd q u last slots ord stable Param pack m₁ J hT
  let := (torusReparametrizations_isFiltered hT).1
  obtain ⟨ρ,hρ⟩ := Classical.axiomOfChoice fun l : Param => bigJFixed_inverse_branches Y F i hf hw V hV heq φ
    b bd hbd δ hb deg hφ D hD (m₁ l) l.val.2 l.property
  obtain ⟨R,hR⟩ := Classical.axiomOfChoice hρ
  obtain ⟨ft,hft⟩ := Classical.axiomOfChoice hR
  obtain ⟨inc,hinc⟩ := Classical.axiomOfChoice hft
  obtain ⟨nil,hnil⟩ := Classical.axiomOfChoice hinc
  obtain ⟨H,h⟩ := Classical.axiomOfChoice hnil
  refine ⟨ρ,R,ft,inc,nil,H,fun l => (h l).1,?_⟩
  intro X f hit e U idx Y₁ map
  have factor (l : Param) (j : J l) (c : ConnectedComponents (StackPoints (R l j).stackOver.X))
      (hh : hit l j c) : ∃ g : StackOver.Hom (X l j c) Rep(F.over),
      ∀ V z, pt(map,V).obj (pt(g,V).obj z) = pt(f l j c (Fin.last (m₁ l)),V).obj z := by
    obtain ⟨z,hz⟩ := hh
    let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
    have motion := bigJFixed_branch_motion Y F i hw V hV (ρ l j)
    obtain ⟨g,hg⟩ := bigJFixed_branch_evaluation Y hT (m₁ l+1) j.val.2 (Fin.last (m₁ l))
        (L := (R l j).stackOver) (R l j).toOriginalOver (c := c) (inc l j c) F i motion z hz
    refine ⟨g,fun W y => ?_⟩
    exact hg W y
  refine ⟨fun l j c hh => (factor l j c hh).choose,?_,
    fun l j c hh => (factor l j c hh).choose_spec,?_⟩
  · with_reducible exact fun l => (h l).2.1
  intro src dual leg P inv Tuple ev
  have legs : ∀ l t r, leg (u l) t r = ∑ x, P l x t r := by
    with_reducible exact fun l => (h (pack l)).2.2 (fun a => k (ord (u l) a)) (fun a => w (ord (u l) a))
  with_reducible_and_instances
    exact ⟨legs,bigJFixed_tuple_contraction F hw V emb δ (fun r => φ r) src dual last D
      m d₀ j₀ w k s e₀ σ d hd u (A := fun l => U (pack l)) P ev legs (fun _ _ => rfl)⟩

end HodgeAtoms
