module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.raise_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_detect
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- Test a cleared pushforward identity against one ordered word of marked
lines and Borel insertions, at one represented class. -/
theorem bigJFixed_word_evaluation (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    orig = liftedTorusModObj Y.over →
    ∀ (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : Fin n → ℕ),
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    let compare := fun u : Laur =>
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        ∃ q : Polynomial ℂ, Polynomial.toLaurent q = LaurentPolynomial.T r * u ∧
        ∀ (j : ℕ), ∃ N, ∀ s : ℕ, N ≤ s →
        ∀ A : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
        good s A →
        (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q)) j =
          (borelStageRestriction PUnit.{1} s
            (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ r)) *
            cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
            (fun _ => d) (fun _ => True) (by intro u; simp) (A.reindex Subtype.val)
            (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) k)) j
    ∀ (v₀ : ℤ) (w₀ : EquivariantChowGroup X₀ v₀), v₀ = gwVirtualDimension Y n β →
    (∀ (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      IsGeometricStableMapBorelStage Y n β s stage →
      ∀ hc : X₀.toStackOver.chowDimension - v₀ < (↑(s+1) : ℤ),
        HEq ((Equiv.ofBijective _ (stage.homotopy PUnit.unit)).symm (stage.cone PUnit.unit))
          (w₀.val (mkStandardStablePair (k := ℂ) (r := 1) v₀ X₀.toStackOver.chowDimension (s+1) hc))) →
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    ∀ v : ℤ,
      ∀ (w : EquivariantChowGroup X v), v = v₀ →
        HEq (equivariantChowHomologicalRestriction b.val X₀ v₀ w₀) w →
        ∀ (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
          (coeff : Localization (equivariantChowDenominators.{0} 1) →+* LaurentPolynomial ℂ)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) →
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
        let C := ConnectedComponents (StackPoints R.stackOver.X)
        ∀ (fin : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
          let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
          let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
          ∀ (x : ∀ c, LocalizedEquivariantChow (F c)) (e : ℕ) (y : ∀ c, equivariantChowTotalModule (F c)),
            (∀ c, algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ e) • x c =
              LocalizedEquivariantChow.tmul (F c) 1 (y c)) →
            (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ e)
                (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v w) =
              ∑ c, equivariantChowTotalMap (F c) X id
                (equivariantChowPushforward (F c) X (I c).equivariant (I c).proper) (y c) →
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        ∀ term : C → Laur,
        (∀ c : C,
        let G := (F c).toStackOver
        ∃ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G (I c).isDM.1 (I c).isDM.2.1 (I c).isDM.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver (I c).isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        term c =
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
              (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
            ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod)) →
        compare (∑ c, term c) := by
  classical
  intro ho ins k β hT X₀ good compare v₀ w₀ hv₀ hstage b X R v w hv heq L coeff χ hl hb hc
    C fin I F g x e y hy h cap term ht
  let : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let vX := DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) v w
  let f := fun c => (I c).equivariant
  let hf := fun c => (I c).proper
  let proper := fun c => (ht c).choose
  obtain ⟨m,s₀,a,hs,hp⟩ := bigJFixed_capped_lifts C X (fun c => (I c).stack)
    (fun c => (I c).isDM) f hf vX L k proper x e y hy h
  let u : Laur := coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ m))
  let staged := fun s (A : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s)) =>
            cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
            (fun _ => d) (fun _ => True) (by intro u; simp) (A.reindex Subtype.val)
            (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) k)
  refine bigJFixed_raise_shift _ good staged _ m ?_
  intro r hr q hq
  have hq' : u * q.toLaurent = LaurentPolynomial.T r * ∑ c, u * term c := by
    rw [hq, ← Finset.mul_sum, mul_left_comm]
  have stageTest := bigJFixed_ordinary_top Y n d hd j (orig := orig) ho ins k v₀ w₀ hv₀ hstage
  have fixedTest := stageTest b R v w hv heq L coeff χ hl hb hc fin I m s₀ a
  have tested := fixedTest hp (fun c => u * term c)
  suffices bound : ∃ N, ∀ s : ℕ, N ≤ s → ∀ A, good s A →
      borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q) =
        borelStageRestriction PUnit.{1} s
          (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ r)) * staged s A by
    obtain ⟨N,hN⟩ := bound
    refine ⟨0, fun j => ⟨N, fun s hs A hA => ?_⟩⟩
    rw [pow_zero, one_mul, zero_add, hN s hs A hA]
  have top := fun hterm => tested hterm r hr q hq'
  obtain ⟨N,hN⟩ := top (by
    intro c
    obtain ⟨pr,U,π,hU,he,hterm⟩ := ht c
    refine ⟨pr,U,π,hU,he,?_⟩
    refine (congrArg (fun t => u * t) hterm).trans ?_
    have pair := bigJFixed_lift_pairing (I c).stack (I c).isDM pr π hU coeff
      (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c))
      (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ m)) (s₀ c) (a c) (hs c)
    exact pair _)
  exact ⟨N, fun s hN' A hA => bigJFixed_point_detect s _ _ (hN s hN' A hA)⟩

end HodgeAtoms
