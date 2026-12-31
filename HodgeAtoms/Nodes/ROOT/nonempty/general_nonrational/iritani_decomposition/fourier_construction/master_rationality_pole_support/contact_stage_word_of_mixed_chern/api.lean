module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_operators_of_lines
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_singleton.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.unique
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_lambda_chow_bridge
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Compatibility of a target quotient line with a Borel class, tested on the
associated schemes of the standard pairs independently of stable maps. -/
abbrev ContactMixedChern (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over]
    [MulAction ℂˣ (ComplexPoint X.over)] [ContinuousSMul ℂˣ (ComplexPoint X.over)]
    (E : BorelCohomologyRing (ComplexPoint X.over) ℂ) :=
  let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
  let z := stackActionQuotientForget T Z.stack Z.action
  fun (L : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X) =>
    ∀ (s : ℕ), 2 ≤ s → ∀ (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)),
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let B := a.pair.quotient
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    a.pair.dimension = s+1 →
    ∀ (Y : Over B.left)
      (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X.over) s)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y)
      (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
      (yr : StackOver.Hom (a.mixed z) (schemeOverStack ((Over.map B.hom).obj Y))),
      (∀ u : ComplexPoint U, ∀ j : Fin (s + 1),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s U X.over B Y a.pair.torsorObject.π cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := U))
        (((show T ⟶ T from 𝟙 T).hom.hom ▷ X.over) ≫ ModObj.smul (M := (T).X) (X := X.over))
        a.pair.torsorObject.π Y cover →
      MixedAssociatedBundleQuotientChart a Z.stack Z.action X.over
        ((Over.map B.hom).obj Y) rep cover yr →
      (∀ V, (yr.left.app V).toFunctor.IsEquivalence) →
      let W := (Over.map B.hom).obj Y
      ∃ (m : ℕ) (sm : SmoothOfRelativeDimension m W.hom)
        (sep : T2Space (ComplexPoint W)) (sc : SecondCountableTopology (ComplexPoint W))
        (D : StackFiniteLocallyFreeModule (schemeStack W.left)) (A : InvertibleSheaf W.left)
        (c : Hβ(borelApproximation (ComplexPoint X.over) s) 2),
        letI := sm
        letI := sep
        letI := sc
        (∀ x t, (D.pullback x).rank t = 1) ∧
        Nonempty ((D.pullback ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩).obj ≅ A.obj) ∧
        Nonempty ((stackFiniteLocallyFree_pullback (a.toQuotient z).left L).carrier ≅
          (stackFiniteLocallyFree_pullback yr.left D).carrier) ∧
        DirectSum.of (Hβ(borelApproximation (ComplexPoint X.over) s)) 2 c =
          borelStageRestriction (ComplexPoint X.over) s E ∧
        complexIntegralClass (TopCat.of (ComplexPoint W)) 2
            (algebraicLineBundleFirstChernClass W m A) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom eY.toContinuousMap) 2).hom c

/-- Specialize a quotient Chow word to the actual geometric stage, using only the
mixed-target first Chern comparison and the marked-line property. -/
theorem contact_stage_word_of_mixed_chern
    (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over]
    [MulAction ℂˣ (ComplexPoint X.over)] [ContinuousSMul ℂˣ (ComplexPoint X.over)]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (E : BorelCohomologyRing (ComplexPoint X.over) ℂ)
    (K : Finset ℕ) (l e : ℕ) (A : ℕ → ℕ) :
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let q := stackActionQuotientForget T X₀.stack X₀.action
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let evQ := stackActionQuotientMap T X₀.stack Z.stack X₀.action Z.action
      (stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n))
    let split := (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
    let χ := stackFiniteLocallyFree_pullback q.left (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
    ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X)
      (P : StackFiniteLocallyFreeModule Q),
      ContactMixedChern X E L →
      IsStableMapQuotientMarkedLine X T hT (n+1) β (𝟙 T) (Fin.last n) P →
      let N := stackFiniteLocallyFree_pullback evQ.left L
      ∀ (hN : ∀ x t, (N.pullback x).rank t = 1)
        (hP : ∀ x t, (P.pullback x).rank t = 1) (hχ : ∀ x t, (χ.pullback x).rank t = 1),
      (∀ (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
        (g : StackInGroupoids.Hom M.X Q)
        (eta ψ lam : Module.End ℚ (DirectSum ℤ (rationalChowGroup M.X))),
        letI := etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hM.1 (stackFiniteLocallyFree_pullback g N) 1
            (stackFiniteLocallyFree_pullback_rank g N 1 hN))
        letI := etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hM.1 (stackFiniteLocallyFree_pullback g P) 1
            (stackFiniteLocallyFree_pullback_rank g P 1 hP))
        letI := etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hM.1 (stackFiniteLocallyFree_pullback g χ) 1
            (stackFiniteLocallyFree_pullback_rank g χ 1 hχ))
        (∀ j x, eta (DirectSum.lof ℚ ℤ (rationalChowGroup M.X) j x) =
          DirectSum.lof ℚ ℤ (rationalChowGroup M.X) (j-1)
            (firstChernChowOperation M hM
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g N)) j x)) →
        (∀ j x, ψ (DirectSum.lof ℚ ℤ (rationalChowGroup M.X) j x) =
          DirectSum.lof ℚ ℤ (rationalChowGroup M.X) (j-1)
            (firstChernChowOperation M hM
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P)) j x)) →
        (∀ j x, lam (DirectSum.lof ℚ ℤ (rationalChowGroup M.X) j x) =
          DirectSum.lof ℚ ℤ (rationalChowGroup M.X) (j-1)
            (firstChernChowOperation M hM
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g χ)) j x)) →
        eta * lam ^ l * ψ ^ e *
          ((K.sort (· ≤ ·)).map fun r : ℕ => (eta + (r : ℚ) • ψ) ^ A r).prod = 0) →
      ∀ s : ℕ, 2 ≤ s →
      ∀ F : FiniteBorelDescendantStage PUnit.{1} (n+1) s (2*s)
        (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit.{1} s),
      IsGeometricStableMapBorelStage X (n+1) β s F →
      ∃ O : ContactStageOperators F (borelStageRestriction (ComplexPoint X.over) s E)
          (borelStageRestriction (ComplexPoint X.over) s (borelLambda (ComplexPoint X.over) ℂ)),
        O.divisor.op * O.weight.op ^ l * O.psi ^ e *
          ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ A r).prod = 0 := by
  intro hT X₀ q Q Z evQ split χ L P hmix hmark N hN hP hχ word s hs F hF
  let M₀ := X₀.toStackOver
  let j := M₀.chowDimension + 1
  have hj : M₀.chowDimension - j < ((s+1 : ℕ) : ℤ) := by dsimp [j]; omega
  let a := mkStandardStablePair (k := ℂ) (r := 1) j M₀.chowDimension (s+1) hj
  obtain ⟨-, _, _, _, r₁, r₀, R, _, _, _, _, _, hdim, hB, H, _, ha⟩ :=
    IsGeometricStableMapBorelStage.unfold X _ β s F hF
  obtain ⟨-, Y, eB, eY, coord, labels, cover, rep, yr, hc, hchart, halg, hz,
    hi, hn, hp, hf, hprod, br, ev, marks, lines, inv, heq⟩ :=
    IsStableMapAssociatedBorelStage.unfold X T hT (𝟙 T) (n+1) β a s F
      _ _ hB (R.diagram.stage a) (R.stage a) r₁ r₀ H ha
  let B := a.pair.quotient
  let M := a.mixed q
  let hM : IsSeparatedDMFiniteType M := (X₀.comparisons j).mixedDM a
  let g : StackInGroupoids.Hom M.X Q := (a.toQuotient q).left
  let i := Fin.last n
  let d := (n+1) * TopologicalSpace.dim X.over.left + s
  obtain ⟨sm, sep, sc, _⟩ :=
    @IsGeometricStableMapBorelStage.stage_base_chern_eq X _ _ _ (n+1) s j M₀.chowDimension hj
      Y eB eY coord labels cover hdim hc hchart _ halg hi hn hp
  have sb : SmoothOfRelativeDimension s B.hom := by
    have hb := pair_quotient_smoothOfRelativeDimension 1 a
    rw [hdim, Nat.add_sub_cancel] at hb
    exact hb
  have pb : IsProjective B.hom :=
    mkStandardStablePair_quotient_isProjective 1 j M₀.chowDimension (s + 1) hj
  have tb : T2Space (ComplexPoint B) := inferInstance
  have cb : SecondCountableTopology (ComplexPoint B) :=
    generalAnalyticLineBundle_finite_type_second_countable B
  obtain ⟨m, sy, ty, cy, D, U, c, hd, ⟨eu⟩, ey, ec, hcY⟩ :=
    hmix s hs j M₀.chowDimension hj hdim Y eB eY coord labels cover rep yr hc hchart halg hz marks.2.1
  obtain ⟨rE, pullE, chE⟩ := stage_evaluation_line_pullback_compat X T hT (𝟙 T)
    (n+1) β a s B Y eB eY hM hprod br yr ev marks i L D hd U eu ey d m c hcY
  obtain ⟨V, rC, pullC, chC⟩ := stage_character_line_pullback_compat X T hT (𝟙 T)
    (n+1) β s j M₀.chowDimension hj Y eB eY coord labels cover rep hc hchart halg hM
    hprod br yr hz ev marks d
  erw [← geometricBorelEvaluationProjections_comp_proj hchart i,
    TopCat.singularCohomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at chC
  let b := fun A : StackFiniteLocallyFreeModule Q =>
    stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g A)
  have ib (A : StackFiniteLocallyFreeModule Q) (hr : ∀ x t, (A.pullback x).rank t = 1) :
      TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) (b A) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hM.1 _ 1 (stackFiniteLocallyFree_pullback_rank g A 1 hr))
  have in' := ib N hN
  have ip := ib P hP
  have ic := ib χ hχ
  have il := inv i
  have mark := funext (@isStableMapQuotientMarkedLine_firstChernChowOperation_eq
    X T hT _ (n+1) β 1 (𝟙 T) i M hM g _ P (lines i).2 hmark il ip)
  let _ := F.hausdorff
  let _ := F.compact
  let _ := F.charts
  let G := stableMapFiniteBorelStage (C := PUnit.{1}) X T hT (𝟙 T) (n+1) β a s F.orientation
    B Y eB eY hprod hM (a.mixed (absoluteEdidinGrahamMixedSpaces q).baseAction) hB
    (R.diagram.stage a) (R.stage a) r₁ r₀ H br yr ev marks lines inv
  let πi := (Over.map B.hom).map (Pi.π (fun _ : Fin (n+1) => Y) i)
  let DE := stackFiniteLocallyFree_pullback (schemeStackMap πi.left) D
  let UE := (InvertibleSheaf.pullback πi.left).obj U
  let DB := stackFiniteLocallyFree_pullback a.classifying.left
    (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
  let W := (Over.map B.hom).obj (∏ᶜ (fun _ : Fin (n+1) => Y))
  let pB : W ⟶ B := Over.homMk (∏ᶜ (fun _ : Fin (n+1) => Y)).hom rfl
  let DC := stackFiniteLocallyFree_pullback (schemeStackMap pB.left) DB
  rw [heq]
  refine @contact_stage_operators_of_lines n s (2*s) _ _ G
    (borelStageRestriction (ComplexPoint X.over) s E)
    (borelStageRestriction (ComplexPoint X.over) s (borelLambda (ComplexPoint X.over) ℂ))
    d sm sep sc (b N) (b P) (b χ)
    in' ip ic K l e A ?_ ?_ mark (word M hM g)
  · exact ⟨c, DE, UE, ec, rE, pullE, chE⟩
  · refine ⟨_, DC, V, (borelStageRestriction_borelLambda (ComplexPoint X.over) s).symm,
      rC, pullC, chC⟩

end HodgeAtoms
