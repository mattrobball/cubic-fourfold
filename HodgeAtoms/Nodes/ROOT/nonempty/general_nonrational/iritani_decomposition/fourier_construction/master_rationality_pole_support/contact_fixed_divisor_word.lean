module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_word_of_mixed_chern.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_simple_word
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The three contact-stratum cap criteria give a single set of distinct admissible
orders and exponents that work at every geometric stage of the given component. -/
theorem contact_fixed_divisor_word
    (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over]
    [MulAction ℂˣ (ComplexPoint X.over)] [ContinuousSMul ℂˣ (ComplexPoint X.over)]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (E : BorelCohomologyRing (ComplexPoint X.over) ℂ)
    (P : ℕ → Prop) :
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
    ∀ (D : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X),
      ContactMixedChern X E D →
      (∀ x t, (D.pullback x).rank t = 1) →
      let N := stackFiniteLocallyFree_pullback evQ.left D
      ∀ (F : ℕ → Set (dmFiniteTypeProperStacks.points Q)),
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
      dmFiniteTypeProperStacks.pointsTopology Q
    (∀ k, IsClosed (F k)) → Antitone F →
    NoetherianSpace (dmFiniteTypeProperStacks.points Q) →
    (∀ (L : StackFiniteLocallyFreeModule Q),
      IsStableMapQuotientMarkedLine X T hT (n+1) β (𝟙 T) (Fin.last n) L →
      ∀ (hN : ∀ x t, (N.pullback x).rank t = 1)
        (hL : ∀ x t, (L.pullback x).rank t = 1)
        (hχ : ∀ x t, (χ.pullback x).rank t = 1),
    (∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
      (g : StackInGroupoids.Hom X.X Q),
      Set.range (stackPointsMap g) ⊆ (F 1)ᶜ →
      letI := etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g N) 1
          (stackFiniteLocallyFree_pullback_rank g N 1 hN))
      ∀ (m : ℤ) (x : rationalChowGroup X.X m),
        firstChernChowOperation X hX
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g N)) m x = 0) ∧
    (∀ k : ℕ, 0 < k → (F k \ F (k + 1)).Nonempty → P k ∧
          ∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
            (g : StackInGroupoids.Hom X.X Q),
            Set.range (stackPointsMap g) ⊆ F k \ F (k + 1) →
            letI := etaleModuleHasRank_one_isInvertible _
              (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g N) 1
                (stackFiniteLocallyFree_pullback_rank g N 1 hN))
            letI := etaleModuleHasRank_one_isInvertible _
              (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
                (stackFiniteLocallyFree_pullback_rank g L 1 hL))
            ∀ (m : ℤ) (x : rationalChowGroup X.X m),
              firstChernChowOperation X hX
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g N)) m x +
              (k : ℚ) • firstChernChowOperation X hX
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0) ∧
    (∀ C : Set (dmFiniteTypeProperStacks.points Q), IsClosed C → IsIrreducible C → (∀ k, 0 < k → C ⊆ F k) →
      ∃ Z : Set (dmFiniteTypeProperStacks.points Q), IsClosed Z ∧ Z ⊂ C ∧
        ((∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g χ) 1
              (stackFiniteLocallyFree_pullback_rank g χ 1 hχ))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g χ)) m x = 0) ∨
         (∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
              (stackFiniteLocallyFree_pullback_rank g L 1 hL))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0)))) →
    ∃ (K : Finset ℕ) (_ : 0 ∉ K) (_ : ∀ k ∈ K, P k) (l e : ℕ),
      ∀ s : ℕ, 2 ≤ s →
      ∀ F : FiniteBorelDescendantStage PUnit.{1} (n+1) s (2*s)
        (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit.{1} s),
      IsGeometricStableMapBorelStage X (n+1) β s F →
      ∃ O : ContactStageOperators F (borelStageRestriction (ComplexPoint X.over) s E)
          (borelStageRestriction (ComplexPoint X.over) s (borelLambda (ComplexPoint X.over) ℂ)),
        O.divisor.op * O.weight.op ^ l * O.psi ^ e *
          ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ (1 : ℕ)).prod = 0 := by
  intro hT X₀ q Q Z evQ split χ D hmix hD N F hc ha hn tests
  obtain ⟨L, hL⟩ := stableMapQuotientMarkedLinesExist X T hT (n+1) β (𝟙 T)
  let i := Fin.last n
  have hN := stackFiniteLocallyFree_pullback_rank evQ.left D 1 hD
  have hp := isStableMapQuotientMarkedLine_rank_one X T hT (n+1) β (𝟙 T) i (L i) (hL i)
  have ht := stackFiniteLocallyFree_pullback_rank q.left _ 1
    (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ 1))
  obtain ⟨hoff, hex, hinf⟩ := tests (L i) (hL i) hN hp ht
  obtain ⟨K, h0, hadm, l, e, hw⟩ :=
    contact_simple_word ℂ Q N (L i) χ hN hp ht F P hc ha hn hoff hex hinf
  refine ⟨K, h0, hadm, l, e, contact_stage_word_of_mixed_chern X n β E K l e (fun _ => 1)
    D (L i) hmix (hL i) hN hp ht ?_⟩
  intro M hM g eta psi lam he hy hl
  simpa only [pow_one] using hw M hM g eta psi lam he hy hl

end HodgeAtoms
