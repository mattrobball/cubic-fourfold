module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_arms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.enriched_power_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tuple
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_from_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.common_isogeny

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
open HodgeAtoms.BigJAssembly
/-- On a nonempty family of selected inverse branches, construct the actual
tower over the ordered matching on a cover refining every ambient isogeny. Its nonzero cycle forces the prescribed
glued degree, and the arm comparisons use the same tower and map. -/
theorem BigJAssembly.selectedCommon :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let _H := CohomologyRing F
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          {N : ℕ},
        let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
        ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ) (bd : Fin N → M),
        (∀ i k, k ≠ δ i → (b i) k = 0) →
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ), IsBigJFixedInverse Y b D →
        let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
        ∀ j : ℕ,
        let res := fun x : M => E.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap i) heq x)
        ∀ (p : ℕ), p < 2 → ∀ c : Fin N → Polynomial ℂ,
          (∀ l, δ l % 2 ≠ p → c l = 0) →
        ∀ (m₀ : ℕ) (d₀ : Γ), (d₀ ≠ 0 ∨ 3 ≤ m₀+1) →
        let Centre := effectiveNumericalCurveClasses F.over.hom
        let coord := fun (x : M) (r : ν) => TensorProduct.rid ℂ (LaurentPolynomial ℂ)
          ((φ.coord r).lTensor (LaurentPolynomial ℂ)
            (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))
          ∀ (s : ℕ) (e : Centre) (σ : Fin m₀ → Fin s) (d : Fin s → Γ)
            (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ),
          let I := ↥(representedStableMapNumericalFiber Y d₀)
          ∀ (C : I → Type) [∀ a, Fintype (C a)] (selected : ∀ a, C a → Prop)
            (fixed : ∀ a, C a → Laur),
          (∀ a, bigJFixed_shapeComponents Y F i b (∑ l, c l • b l) m₀ a.val.2 e σ d w
            (Fin.snoc (α := fun _ => ℕ) k j) (C a) (selected a) (fixed a)) →
          let good := (e ≠ 0 ∨ 3 ≤ s + 1) ∧ (show Γ from emb e) + ∑ i, d i = d₀

          good → ∀ {q : ℕ} (u : Fin (q+1) ↪ Fin s),
          (∀ i, i ∉ Set.range u ↔ (univ.filter fun a => σ a = i).card = 1 ∧ d i = 0) →
          ∀ last : ν → Laur, last = coord (∑ l, c l • b l) →
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    ∀ stable : ∀ l, d (u l) ≠ 0 ∨ 3 ≤ (slots (u l)).card + 1,
    let Param := {p : ℕ × ↥(effectiveNumericalCurveClasses Y.over.hom) // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let pack := fun l => (⟨((slots (u l)).card,d (u l)),stable l⟩ : Param)
    let m₁ := fun l : Param => l.val.1
    let J := fun l : Param => ↥(representedStableMapNumericalFiber Y l.val.2)
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ ρ : ∀ l, J l → {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun l (j : J l) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T' hT (m₁ l+1) j.val.2 (𝟙 T')
    ∀ R : ∀ l j, ReparametrizedHomotopyFixedData (Z l j).stack (Z l j).action,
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
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
      let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
      let M := X.toStackOver
      let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
      let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
      let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
      let s := TorusReparametrizations.ofIsogeny (𝟙 T') hT (TauCeti.GroupScheme.isIsogeny_id T')
      (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
      ∃ (actS : DmStackGroupAction (G := (T').X) base.X base.toBase)
        (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T').X base)
        (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
        (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
          (inferInstance : Flat (T').X.hom))
        (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T' hT (𝟙 T') n β E ∧
        E.underlying.HasRanks r₁ r₀ ∧
        let v := (r₀ : ℤ) - r₁
        v = gwVirtualDimension Y n β ∧
        let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
        ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
          (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
          (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
          (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
            X.action (degreeStableMapStrictSliceAction Y T' hT n β) act hGX (I c).equivariant
            E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
          (∀ i, IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') i (L i)) ∧
          (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
            (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
            TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
          coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
            (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
          let cap := fun c i => localizedEquivariantChernCap (F c)
            (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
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
              R.toOriginalOver (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') i)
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
    ∀ (_fK : ∀ l j, Fintype (K l j))
      (inc : ∀ l j c, FixedComponentLocalizationInclusion (Z l j) (R l j).toOriginalOver c)
      (nil : ∀ l j, K l j → Prop)
      (H : ∀ l j, K l j → (Fin (m₁ l+1) → Fin N) → (Fin (m₁ l) → ℕ) → ℤ → Laur),
    (∀ l j, good l j (inc l j) (nil l j) (H l j)) →
    let X := fun l j c => StackOver.ofSlice (inc l j c).stack.val
      (inc l j c).stack.property.1 (inc l j c).stack.property.2
    let f := fun l (j : J l) (c : K l j) (a : Fin (m₁ l+1)) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      cmp (inc l j c).component (cmp (R l j).toOriginalOver
        (stableMapMarkedEvaluationOver Y T' hT (m₁ l+1) j.val.2 (𝟙 T') a))
    let hit := fun l j c => ∃ (x : (X l j c).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F.scheme),
      p ≫ i.left = (((f l j c (Fin.last (m₁ l))).left.app ⟨op S⟩).toFunctor.obj x).down.as
    let num := fun l j => (Fintype.equivFin (K l j)).symm
    let U := fun l => Σ j, {a : Fin (Fintype.card (K l j)) //
      ¬ nil l j (num l j a) ∧ hit l j (num l j a)}
    let idx := fun l (x : U l) => num l x.1 x.2.val
    let Y₁ := fun l (x : U l) => X l x.1 (idx l x)
    let map := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
    ∀ endpt : ∀ l j c, hit l j c → StackOver.Hom (X l j c) Rep(F.over),
    (∀ l x, dmFiniteTypeProperStacks.IsProperStack (Y₁ l x)) →
    (∀ l j c hh V z, pt(map,V).obj (pt(endpt l j c hh,V).obj z) =
      pt(f l j c (Fin.last (m₁ l)),V).obj z) →
    let src := fun j => coord (b j)
    let dual := fun j => coord (bd j)
    let leg := fun i t r => bigJFixed_leg δ src dual D (slots i).card
      (d i) (fun a => k (ord i a)) t (fun a => w (ord i a)) r
    let P := fun l (x : U (pack l)) (t : ℕ) r => (-1 : Laur)^(t+1) * ∑ j, (-1 : Laur)^δ j *
      H (pack l) x.1 (idx (pack l) x) (Fin.snoc (α := fun _ => Fin N) (fun a => w (ord (u l) a)) j)
        (fun a => k (ord (u l) a)) t * dual j r
    let inv := ∑ a : Fin m₀, ∑ b : Fin m₀,
      if a < b ∧ σ b < σ a then δ (w a) * δ (w b) else 0
    let Tuple := ↥(representedStableMapNumericalFiber F e) × (∀ l, U (pack l))
    let ev := fun (x : Tuple) (t : Fin s → ℕ) => ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → ν,
      (∏ l, P l (x.2 l) (t (u l)) (v (u l).castSucc)) *
      (∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc)) *
      last (v (Fin.last s)) * eulerTwistedCorrelatorFixedClass F hw V (s+1)
        x.1.val.2 (fun i => φ (v i)) (Fin.snoc (α := fun _ => ℕ) t j)

    let g₀ := fun z : ↥(representedStableMapNumericalFiber F e) =>
      show IntegralSingularHomology 2 (ComplexPoint Y.over) from IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) z.val.2
    let glue := fun t : Tuple => g₀ t.1 + ∑ l, (t.2 l).1.val.2
    let ok := fun (z t : Tuple) (π : Equiv.Perm (Fin (q+1))) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    let I₁ := fun l (x : U l) => inc l x.1 (idx l x)
    let C₀ : Tuple → FppfSliceStack S := fun t =>
      letI := degreeStableMapProperty_isClosed F (s+1) t.1.val.2
      ⟨(degreeStableMapProperty F (s+1) t.1.val.2).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (s+1) t.1.val.2,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} F (s+1) t.1.val.2⟩
    let centre := fun t j => (sliceStackMapToScheme (X := C₀ t) (V := F.over)
      (stableMapSliceMarkedEvaluation F (s+1) t.1.val.2 (u j).castSucc)).val
    let arm := fun (t : Tuple) j => I₁ (pack j) (t.2 j)
    let endpoint := fun (t : Tuple) j => endpt (pack j) (t.2 j).1 (idx (pack j) (t.2 j)) (t.2 j).2.2.2
    let D₀ := fun t => bigJFixedOrderedMatching (C := OnBase (C₀ t)) (F := Rep(F.over))
      (fun j => OnBase (arm t j).stack) (centre t) (endpoint t)
    let r : Request := ⟨Y,d₀,C,selected,fixed,q+1,s,(Finset.univ.map u)ᶜ,
      (fun i => ∑ a ∈ slots i, k a),j,Tuple,ev,glue,ok⟩
    ∀ (ambient : I → {δ : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny δ}),
    ∀ t : Tuple, ∃ (a : Tower r) (e : StackOver.Hom (OnBase a.X) (D₀ t).1),
      e.left.IsFiberwiseEquiv ∧
      (a.V ≠ 0 → r.glue t ∈ representedStableMapHomologyClasses r.Y.over r.d) ∧
      TupleData t a ∧
      let rr := fun l => (ρ (pack l) (t.2 l).1).val
      let count := fun l => m₁ (pack l)
      let B := fun l => (arm t l).stack
      let hB := fun l => (arm t l).isDM
      let src₀ := Fin.snoc (α := fun _ => Polynomial (CohomologyRing F))
        (fun i => ∑ j ∈ slots i, res (b (w j))) (res (∑ l, c l • b l))
      ∃ (cover : T' ⟶ T') (changeT : Fin (q+1) → (T' ⟶ T'))
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (ζ : ULift.{0} (Fin 1) →₀ ℤ),
      TauCeti.GroupScheme.IsIsogeny cover ∧ (∀ l, TauCeti.GroupScheme.IsIsogeny (changeT l)) ∧
      (∀ l, changeT l ≫ rr l = cover) ∧
      (∀ z, ∃ τ : T' ⟶ T', TauCeti.GroupScheme.IsIsogeny τ ∧ τ ≫ (ambient z).val = cover) ∧
      cover ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) =
        TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) ζ ∧
      ζ ≠ 0 ∧ coeff (algebraMap _ _ (equivariantChowCharacterGenerator (r := 1) ζ)) = LaurentPolynomial.T 1 ∧
      ∃ (parts : ∀ l, Arm (B l) (hB l) (count l))
        (L : Fin (q+1) → SmoothProjectiveComplexVariety)
        (g : ∀ l, StackOver.Hom (OnBase (B l)) (schemeOverStack (L l).over))
        (ar : ∀ l, (L l).over ⟶ F.over)
        (A : ∀ l, Polynomial (OrdinaryCohomologyRing (ComplexPoint (L l).over) ℂ)),
      PositiveGeometry r u σ k F V t.1.val.2 ζ B hB coeff parts L g ar A (endpoint t) src₀ inv a e ∧
      ∀ l,
      let m := count l
      let n := m+1
      let β := (t.2 l).1.val.2
      let f := f (pack l) (t.2 l).1 (idx (pack l) (t.2 l))
      let inc := arm t l
      let X := OnBase (B l)
      let hX := hB l
      let B₁ := B l
      let h := g l
      let g := endpoint t l
      let L := L l
      let a := ar l
      let P := A l
      let w := fun j => w (ord (u l) j)
      let p₀ := parts l
      dmFiniteTypeProperStacks.IsProperStack X ∧
      ∃ (p : Fin m → (L.over ⟶ Y.over)) (D : ℕ),
      Flat a.left ∧ (∃ l, SmoothOfRelativeDimension l a.left) ∧ IsProper a.left ∧ SmoothOfRelativeDimension D L.over.hom ∧
      (∀ V z, (pt(h,V).obj z).down.as ≫ a.left = (pt(g,V).obj z).down.as ∧
        ∀ i, (pt(h,V).obj z).down.as ≫ (p i).left = (pt(f i.castSucc,V).obj z).down.as) ∧
      P.map (ordinaryCohomologyParity (ComplexPoint L.over)).toRingEquiv.toRingHom =
        (-1 : ℂ)^(∑ i, δ (w i)) • P ∧
      (∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
        {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
        (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
        (r : StackOver.Hom B Rep(L.over)) (e : Fin m → StackOver.Hom B Rep(Y.over)),
      let A := complexAlgebraicSpaceRealization.obj M
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let ev := fun (Z : Over S) (u : StackOver.Hom B Rep(Z)) =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hB π hc u).val).hom
      (∀ i z, (pt(r,⟨op S⟩).obj z).down.as ≫ (p i).left = (pt(e i,⟨op S⟩).obj z).down.as) →
      ∀ (he : ∀ i (t : ℂˣ) (x : A), ev Y.over (e i) (t • x) = t • ev Y.over (e i) x),
        P.map (ordinaryCohomologyPullback ℂ (ev L.over r)).toRingHom =
          (List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev Y.over (e i)) (he i) (b (w i)))).prod) ∧
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (rr l).hom.hom Y.over
      let Q := trivialEquivariantDMStack B₁ hX 1
      let ambient := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
      let M := ambient.toStackOver
      let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
      let hGX := groupSchemeActionProduct_isDeligneMumford T' M ambient.isDM.1
      let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI _conn : ConnectedSpace (StackPoints X.X) := bigJFixed_cap_connected inc.isComponent
    ∃ (actS : DmStackGroupAction (G := (T').X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T').X base)
      (mu : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) mu ambient.isDM.1 hS hGX hGS
        (inferInstance : Flat (T').X.hom))
      (r₁ r₀ : ℕ) (x : LocalizedEquivariantChow Q)
      (lines : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T' ambient.stack ambient.action).X)
      (coh : CoherentFixedComponentContribution 1 B₁ hX ambient.stack rfl ambient.isDM.1 hS
        ambient.action (degreeStableMapStrictSliceAction Y T' hT n β) act hGX inc.equivariant
        E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Q x),
      IsMarkedNaturalStableMapObstructionTheory Y T' hT (𝟙 T') n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
      (∀ i, IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') i (lines i)) ∧
      let pull := (stackActionQuotientMap T' B₁ ambient.stack Q.action ambient.action inc.equivariant).left
      BigJAssembly.ArmComparison E.sourceDescent coh (changeT l)
        (fun i => stackFiniteLocallyFree_pullback pull (lines i)) p₀ := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun F i _ hfix {Wt} hw V hv {ν} _ _ φ deg hdeg => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro H heq N M
  let : Module (Polynomial ℂ) M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom

  intro b δ bd hb hbd Γ D hinv E emb j res p hp c hcp m₀ d₀ hstable Centre coord
    s e σ d w k I C fin selected fixed hC good hd n u free last hl slots ord stable
    Param pack m₁ J hT
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K good ft inc nil H' goodInv X f hit num U idx Y₁ map endpt proper fac src dual leg P
  subst last
  intro inv Tuple ev g₀ glue ok I₁ C₀ centre arm₀ endpt₀ D₀ r ambient t
  let tup := t.2
  let β := fun l => (tup l).1
  let ix := fun l => idx (pack l) (tup l)
  let arm := fun l => inc (pack l) (β l) (ix l)
  let endpoint := fun l => endpt (pack l) (β l) (ix l) (tup l).2.2.2
  let pow := fun l a => k (ord (u l) a)
  let inp := fun l a => w (ord (u l) a)
  let rr := fun l => (ρ (pack l) (β l)).val
  -- Normalize the arm coefficients only after including every ambient isogeny.
  let family : Fin (n+1) ⊕ I → (T' ⟶ T') := Sum.elim rr (fun z => (ambient z).val)
  have hf : ∀ a, TauCeti.GroupScheme.IsIsogeny (family a) := by
    rintro (l|z)
    · exact (ρ (pack l) (β l)).property
    · exact (ambient z).property
  obtain ⟨cover,hcover,refineBy⟩ := hT.exists_common_isogeny
    (U := fun _ : Fin (n+1) ⊕ I => T') (fun _ => hT) family hf
  obtain ⟨coeff,ζ,hζ,hcoeff⟩ := bigJFixed_laurent_coeff cover hcover
  choose changeT hchange hraw using fun l => refineBy (Sum.inl l)
  have hcomp (l) : changeT l ≫ rr l = cover := hraw l
  have norm (l) : (changeT l ≫ rr l) ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) ζ := by rw [hcomp,hζ]
  have branch := fun l => bigJFixed_actual_arms Y F i hfix hw V hv heq φ b bd hbd δ hb deg hdeg
    hT (ρ (pack l) (β l)) (m₁ (pack l)) (β l).val.2 (R (pack l) (β l)) (inc (pack l) (β l))
    (nil (pack l) (β l)) (H' (pack l) (β l)) (goodInv (pack l) (β l)) (ix l) (tup l).2.2.1
    (endpoint l) (fac _ _ _ _) (pow l) (inp l) (changeT l) (hchange l) coeff ζ (norm l) hcoeff
  choose parts pr M₁ π hc L dim a p₀ g A table flat sm prA smL hg par evals hocc hsigned compat using branch
  let B := fun l => (arm l).stack
  let hB := fun l => (arm l).isDM
  let count := fun l => m₁ (pack l)
  let dd := fun l => ∑ j, δ (inp l j)
  have hne : Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hnζ := bigJFixed_isogeny_nonzero cover hcover hne hζ
  have data := actualTupleGeometry r t (m := n) rfl u σ k F hw V φ deg hdeg δ
    (fun j => res (b j)) dual D w d t.1.val.2 (res (∑ l, c l • b l)) ζ hnζ B hB pr
    coeff hcoeff free rfl rfl parts M₁ π hc L dim smL g a sm A dd par table endpoint
    (fun i V z => (hg i V z).1) hsigned inv (fun l => P l (tup l)) hocc (fun _ => rfl)
  refine data.elim fun tower spec => ?_
  refine spec.elim fun map₀ ans => ?_
  refine ⟨tower,map₀,ans.1,?_,(tupleData_iff t tower).mpr ?_,?_⟩
  · intro nonzero
    have fixed₀ : i ∈ (fixedPointFunctor (T').X Y.over).obj (op F.over) := by
      have equiv := ((isTorusFixedComponent_iff Y F i).mp hfix).2.1
      have hi₀ : i ∈ (fixedPointFunctor (T).X Y.over).obj (op F.over) := equiv.smul_hom.symm
      change i ∈ (@fixedPointFunctor _ (T').X _ Y.over (liftedTorusModObj Y.over)).obj _
      rw [liftedTorusModObj_def]
      exact bigJFixed_fixed_restrict _ i hi₀
    exact bigJFixed_matching_degree F Y hT i fixed₀ u σ e d d₀
      (fun i hi => ((free i).mp hi).2) hd.2 t.1 β rr (fun l => (ρ (pack l) (β l)).property)
      (fun i hi => ((free i).mp hi).1)
      (L := fun l => (R (pack l) (β l)).stackOver)
      (r := fun l => (R (pack l) (β l)).toOriginalOver) (c := ix) arm endpoint
      (fun l => fac _ _ _ _) tower.X map₀ ans.1 tower.hX tower.k tower.V nonzero
  · rw [ite_eq_right (show r.n ≠ 0 from Nat.succ_ne_zero n)]
    exact ans.2.1
  · refine ⟨cover,changeT,coeff,ζ,hcover,hchange,hcomp,(fun z => refineBy (Sum.inr z)),hζ,hnζ,hcoeff,parts,L,g,a,A,ans.2.2,?_⟩
    intro l
    refine ⟨pr l,p₀ l,dim l,flat l,sm l,prA l,smL l,hg l,par l,evals l,compat l⟩

end HodgeAtoms
