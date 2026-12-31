module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat.api
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.uniqueness.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient T (W).stack (W).action
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

variable (ρ : T ⟶ T) (X : AffineEquivariantDMStack ℂ 1) (j : ℤ)
    (a : EdidinGrahamStablePair (K := ℂ) 1 j (X.restrictGroup ρ).toStackOver.chowDimension)
    (hZ : Nonempty (GeometricPoint (X.restrictGroup ρ).toStackOver.X))
    (w : EquivariantChowTest X) (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
    (e : StackOver.Hom (Q w.source) (a.mixed (qMap (X.restrictGroup ρ))))
    (he : ∀ U : Scheme.{0}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)

include hZ hW he

/-- A single induced test detects the graph of homological restriction. -/
theorem bigJFixed_induced_eq
    (hi : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) a w e) :
    let f := (coherentActionUnderlyingMap T w.source.stack w.source.action X.stack X.action w.hom).left
    ∃ (hf : IsFlatMorphismDMStacks f) (hd : IsPureRelativeDimensionDMStacks f a.pair.dimension),
      ∀ (x : EquivariantChowGroup X j) (z : EquivariantChowGroup (X.restrictGroup ρ) j),
        equivariantChowHomologicalRestriction ρ X j x = z ↔
          HEq (equivariantChowInducedTestComparison (X.restrictGroup ρ) w.source j a hZ hW e he z)
            (equivariantChowFlatPullback w.source X w.hom hf a.pair.dimension hd j x) := by
  obtain ⟨d, hf, hd, h, spec⟩ :=
    (equivariantChowHomologicalRestriction_exists ρ X).exists.choose_spec j hZ a w hW e he hi
  have hd' : d = a.pair.dimension := by omega
  subst d
  refine ⟨hf, hd, ?_⟩
  intro x z
  constructor
  · rintro rfl
    exact spec x
  · intro hz
    apply (equivariantChowInducedTestComparison (X.restrictGroup ρ) w.source j a hZ hW e he).injective
    exact eq_of_heq ((spec x).trans hz.symm)

/-- Compute the induced comparison at an auxiliary pair by pulling back
along the projection to the original mixed space of the restricted action. -/
theorem bigJFixed_induced_eval
    (b : EdidinGrahamStablePair (K := ℂ) 1 (j + a.pair.dimension - 1 + 1)
      w.source.toStackOver.chowDimension)
    (hb : (a.mixed (qMap (X.restrictGroup ρ))).chowDimension -
      (j + a.pair.dimension - 1) < b.codim) :
    let M := a.mixed (qMap (X.restrictGroup ρ))
    let n := j + a.pair.dimension - 1
    let p : StackOver.Hom (b.mixed (qMap w.source)) M :=
      @CategoryStruct.comp (Over (schemeStack S)) _ (b.mixed (qMap w.source)).toOver
        (Q w.source).toOver M.toOver (b.toQuotient (qMap w.source)) e
    ∃ (hf : IsFlatMorphismDMStacks p.left)
      (hd : IsPureRelativeDimensionDMStacks p.left b.pair.dimension),
      ∀ z : EquivariantChowGroup (X.restrictGroup ρ) j,
        equivariantChowEval w.source (n + 1) hW b
            (equivariantChowInducedTestComparison (X.restrictGroup ρ) w.source j a hZ hW e he z) =
          rationalChowReindex (by omega : n + (b.pair.dimension : ℤ) = n + 1 + b.pair.dimension - 1)
            (rationalChowFlatPullback ((w.source.comparisons (n + 1)).mixedDM b)
              (((X.restrictGroup ρ).comparisons j).mixedDM a) p hf b.pair.dimension hd n
              (equivariantChowEval (X.restrictGroup ρ) j hZ a z)) := by
  intro M n p
  obtain ⟨hf, hd, H⟩ := torsorComp_eval w.source M
    (((X.restrictGroup ρ).comparisons j).mixedDM a) hW e he n b hb
  refine ⟨hf, hd, ?_⟩
  intro z
  rw [equivariantChowInducedTestComparison_eq_trans]
  exact H _

/-- The restriction equation is equivalent to equality of the ordinary
flat pullbacks of the two cycles on a common mixed space. -/
theorem bigJFixed_common_pullback
    (hi : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) a w e)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (b : EdidinGrahamStablePair (K := ℂ) 1 j X.toStackOver.chowDimension)
    (hb : (a.mixed (qMap (X.restrictGroup ρ))).chowDimension -
      (j + a.pair.dimension - 1) < b.codim)
    (hs : w.source.toStackOver.chowDimension - (j + a.pair.dimension) < b.codim) :
    let M := a.mixed (qMap (X.restrictGroup ρ))
    let n := j + a.pair.dimension - 1
    let c : EdidinGrahamStablePair (K := ℂ) 1 (j + a.pair.dimension)
        w.source.toStackOver.chowDimension := ⟨b.codim, hs, b.pair, b.classifying, b.classifies⟩
    let V := c.mixed (qMap w.source)
    let p : StackOver.Hom V M := @CategoryStruct.comp (Over (schemeStack S)) _ V.toOver
      (Q w.source).toOver M.toOver (c.toQuotient (qMap w.source)) e
    let q := stackActionMixedQuotientMapAlong T w.source.stack w.source.action b.classifying
      X.stack X.action w.hom
    let hV := (w.source.comparisons (j + a.pair.dimension)).mixedDM c
    ∃ (hp : IsFlatMorphismDMStacks p.left)
      (dp : IsPureRelativeDimensionDMStacks p.left b.pair.dimension)
      (hq : IsFlatMorphismDMStacks q.left)
      (dq : IsPureRelativeDimensionDMStacks q.left a.pair.dimension),
      ∀ (x : EquivariantChowGroup X j) (z : EquivariantChowGroup (X.restrictGroup ρ) j),
        equivariantChowHomologicalRestriction ρ X j x = z ↔
          HEq (rationalChowFlatPullback hV (((X.restrictGroup ρ).comparisons j).mixedDM a)
            p hp b.pair.dimension dp n (equivariantChowEval (X.restrictGroup ρ) j hZ a z))
            (rationalChowFlatPullback hV ((X.comparisons j).mixedDM b)
              q hq a.pair.dimension dq (j + b.pair.dimension - 1) (equivariantChowEval X j hX b x)) := by
  intro M n c V p q hV
  have deg : n + 1 = j + a.pair.dimension := by unfold n; omega
  let c' : EdidinGrahamStablePair (K := ℂ) 1 (n + 1) w.source.toStackOver.chowDimension :=
    ⟨b.codim, by omega, b.pair, b.classifying, b.classifies⟩
  obtain ⟨hf, df, spec⟩ := bigJFixed_induced_eq ρ X j a hZ w hW e he hi
  obtain ⟨hp, dp, ev⟩ := bigJFixed_induced_eval ρ X j a hZ w hW e he c' hb
  obtain ⟨_, _, _, _, flat, _⟩ := equivariantChow_mixedFunctoriality b.pair b.classifying
    b.classifies w.source.stack X.stack w.source.action X.action w.source.isDM X.isDM w.hom
  obtain ⟨hq, dq⟩ := flat a.pair.dimension hf df
  refine ⟨hp, dp, hq, dq, ?_⟩
  have detect (i : ℤ) (h : i = j + a.pair.dimension)
      (u : EquivariantChowGroup w.source i) (v : EquivariantChowGroup w.source (j + a.pair.dimension)) :
      HEq u v ↔ HEq (equivariantChowEval w.source i hW
        ⟨b.codim, by omega, b.pair, b.classifying, b.classifies⟩ u)
        (equivariantChowEval w.source (j + a.pair.dimension) hW c v) := by
    subst i
    exact ⟨fun h => heq_of_eq (congrArg _ (eq_of_heq h)),
      fun h => heq_of_eq ((equivariantChowEval w.source _ hW c).injective (eq_of_heq h))⟩
  have shift {i l : ℤ} (h : i = l) (y : rationalChowGroup V.X i) :
      HEq (rationalChowReindex h y) y := by
    subst l
    exact heq_of_eq (rationalChowReindex_self _ _)
  intro x z
  rw [spec, detect _ deg]
  have left := (heq_of_eq (ev z)).trans (shift _ _)
  have right := (heq_of_eq (equivariantChowFlatPullbackAtStablePair_eval w.source X w.hom
    hf a.pair.dimension df j hX hW b hs hV ((X.comparisons j).mixedDM b) hq dq x)).trans (shift _ _)
  rw [equivariantChowFlatPullback_atAnyStablePair w.source X w.hom hf a.pair.dimension df j hX hW b hs]
  exact ⟨fun h => left.symm.trans (h.trans right), fun h => left.trans (h.trans right.symm)⟩

omit hZ hW he in
/-- Choose standard pairs of positive codimension simultaneously for both
actions, allowing independent presentations of the restricted stack and degree. -/
theorem bigJFixed_test_pairs (Z : AffineEquivariantDMStack ℂ 1) (l : ℤ)
    (h : X.restrictGroup ρ = Z) (hl : j = l)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hZ' : Nonempty (GeometricPoint Z.toStackOver.X)) :
    ∃ (u : ℕ) (hu : Z.toStackOver.chowDimension - l < ((u + 1 : ℕ) : ℤ)),
    let a := mkStandardStablePair (k := ℂ) (r := 1) l _ (u + 1) hu
    ∃ (w : EquivariantChowTest X) (_ : Nonempty (GeometricPoint w.source.toStackOver.X))
      (e : StackOver.Hom (Q w.source) (a.mixed (qMap Z)))
      (_ : ∀ U : Scheme.{0}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence),
    (∃ (a₀ : EdidinGrahamStablePair (K := ℂ) 1 j (X.restrictGroup ρ).toStackOver.chowDimension)
       (e₀ : StackOver.Hom (Q w.source) (a₀.mixed (qMap (X.restrictGroup ρ)))),
       HEq a₀ a ∧ HEq e₀ e ∧ IsEquivariantChowInducedTest ρ
         (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) a₀ w e₀) ∧
    ∃ (t : ℕ) (ht : X.toStackOver.chowDimension - j < ((t + 1 : ℕ) : ℤ)),
    let b := mkStandardStablePair (k := ℂ) (r := 1) j _ (t + 1) ht
    ∃ hs : w.source.toStackOver.chowDimension - (j + a.pair.dimension) < b.codim,
    let M := a.mixed (qMap Z)
    let n := l + a.pair.dimension - 1
    let c : EdidinGrahamStablePair (K := ℂ) 1 (j + a.pair.dimension)
        w.source.toStackOver.chowDimension := ⟨b.codim, hs, b.pair, b.classifying, b.classifies⟩
    let V := c.mixed (qMap w.source)
    let p : StackOver.Hom V M := @CategoryStruct.comp (Over (schemeStack S)) _ V.toOver
      (Q w.source).toOver M.toOver (c.toQuotient (qMap w.source)) e
    let q := stackActionMixedQuotientMapAlong T w.source.stack w.source.action b.classifying
      X.stack X.action w.hom
    let hV := (w.source.comparisons (j + a.pair.dimension)).mixedDM c
    ∃ (hp : IsFlatMorphismDMStacks p.left)
      (dp : IsPureRelativeDimensionDMStacks p.left b.pair.dimension)
      (hq : IsFlatMorphismDMStacks q.left)
      (dq : IsPureRelativeDimensionDMStacks q.left a.pair.dimension),
      ∀ (x : EquivariantChowGroup X j) (z : EquivariantChowGroup Z l),
        HEq (equivariantChowHomologicalRestriction ρ X j x) z ↔
          HEq (rationalChowFlatPullback hV ((Z.comparisons l).mixedDM a)
            p hp b.pair.dimension dp n (equivariantChowEval Z l hZ' a z))
            (rationalChowFlatPullback hV ((X.comparisons j).mixedDM b)
              q hq a.pair.dimension dq (j + b.pair.dimension - 1) (equivariantChowEval X j hX b x)) := by
  subst Z l
  let u := ((X.restrictGroup ρ).toStackOver.chowDimension - j).toNat
  have hu : (X.restrictGroup ρ).toStackOver.chowDimension - j < ((u + 1 : ℕ) : ℤ) := by
    unfold u; omega
  let a := mkStandardStablePair (k := ℂ) (r := 1) j _ (u + 1) hu
  obtain ⟨w, hW, e, he, hi⟩ := exists_inducedTest_of_pos_codim ρ X
    (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action))
      j a hZ' (Nat.succ_pos u)
  let t := (max (X.toStackOver.chowDimension - j)
    (max (w.source.toStackOver.chowDimension - (j + a.pair.dimension))
      ((a.mixed (qMap (X.restrictGroup ρ))).chowDimension - (j + a.pair.dimension - 1)))).toNat
  have ht : X.toStackOver.chowDimension - j < ((t + 1 : ℕ) : ℤ) := by unfold t; omega
  let b := mkStandardStablePair (k := ℂ) (r := 1) j _ (t + 1) ht
  have hs : w.source.toStackOver.chowDimension - (j + a.pair.dimension) < b.codim := by
    change _ < ((t + 1 : ℕ) : ℤ); unfold t; omega
  obtain ⟨hp, dp, hq, dq, H⟩ := bigJFixed_common_pullback ρ X j a hZ' w hW e he hi hX b
    (by change _ < ((t + 1 : ℕ) : ℤ); unfold t; omega) hs
  refine ⟨u, hu, w, hW, e, he, ⟨a, e, HEq.rfl, HEq.rfl, hi⟩, t, ht, hs, hp, dp, hq, dq, ?_⟩
  intro x z
  exact heq_iff_eq.trans (H x z)

end HodgeAtoms
