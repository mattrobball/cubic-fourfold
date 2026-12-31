module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction

public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.isogeny_leg
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.uniqueness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_induced.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A map onto the rational Chow group in one degree reaches every class of an equal degree. -/
theorem exists_heq_of_surjective {Y : StackInGroupoids.{0}} {A : Type*} {m n : ℤ}
    (f : A → rationalChowGroup Y n) (hf : Function.Surjective f) (h : m = n)
    (z : rationalChowGroup Y m) : ∃ y, HEq z (f y) := by
  subst h
  obtain ⟨y, hy⟩ := hf z
  exact ⟨y, heq_of_eq hy.symm⟩

/-- Homological restriction along an isogeny of complex one-dimensional tori
is bijective in each degree. -/
theorem bigJFixed_homological_bijective (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (X : AffineEquivariantDMStack ℂ 1) (j : ℤ) :
    Function.Bijective (equivariantChowHomologicalRestriction b X j) := by
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  swap
  · have h₁ := equivariantChowGroup_subsingleton X j hX
    have h₂ := equivariantChowGroup_subsingleton (X.restrictGroup b) j hX
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  have hZ : Nonempty (GeometricPoint (X.restrictGroup b).toStackOver.X) := hX
  let u := (max ((X.restrictGroup b).toStackOver.chowDimension - j)
    (X.toStackOver.chowDimension - j)).toNat
  have hu : (X.restrictGroup b).toStackOver.chowDimension - j < ((u + 1 : ℕ) : ℤ) := by
    unfold u; omega
  have hu' : X.toStackOver.chowDimension - j < ((u + 1 : ℕ) : ℤ) := by unfold u; omega
  let a := mkStandardStablePair (k := ℂ) (r := 1) j _ (u + 1) hu
  obtain ⟨w, hW, e, he, hi⟩ := exists_inducedTest_of_pos_codim b X
    (EquivariantChowTest.mk (X.restrictGroup b) (𝟙 (X.restrictGroup b).action.action))
      j a hZ (Nat.succ_pos u)
  let M := a.mixed (stackActionQuotientForget T (X.restrictGroup b).stack (X.restrictGroup b).action)
  let t := (max (X.toStackOver.chowDimension - j)
    (max (w.source.toStackOver.chowDimension - (j + a.pair.dimension))
      (M.chowDimension - (j + a.pair.dimension - 1)))).toNat
  have ht : X.toStackOver.chowDimension - j < ((t + 1 : ℕ) : ℤ) := by unfold t; omega
  let c := mkStandardStablePair (k := ℂ) (r := 1) j _ (t + 1) ht
  have hs : w.source.toStackOver.chowDimension - (j + a.pair.dimension) < c.codim := by
    change _ < ((t + 1 : ℕ) : ℤ); unfold t; omega
  have hd : M.chowDimension - (j + a.pair.dimension - 1) < c.codim := by
    change _ < ((t + 1 : ℕ) : ℤ); unfold t; omega
  obtain ⟨hp, dp, hq, dq, H⟩ := bigJFixed_common_pullback b X j a hZ w hW e he hi hX c hd hs
  have hV := (w.source.comparisons (j + a.pair.dimension)).mixedDM
    ⟨c.codim, hs, c.pair, c.classifying, c.classifies⟩
  have hM := ((X.restrictGroup b).comparisons j).mixedDM a
  have bp := mixed_torsor_flatPullback_bijective w.source M hM hW e he (j + a.pair.dimension - 1)
    ⟨c.codim, by omega, c.pair, c.classifying, c.classifies⟩ hd hV hp dp
  have bq : Function.Bijective (rationalChowFlatPullback hV ((X.comparisons j).mixedDM c) _ hq
      a.pair.dimension dq (j + c.pair.dimension - ((1 : ℕ) : ℤ))) :=
    isogeny_induced_test_flatPullback_bijective b hb X j hX u hu hu' w e he hi c hV hq dq
  have hdeg : j + (a.pair.dimension : ℤ) - ((1 : ℕ) : ℤ) + (c.pair.dimension : ℤ) =
      j + (c.pair.dimension : ℤ) - ((1 : ℕ) : ℤ) + (a.pair.dimension : ℤ) := by omega
  constructor
  · intro x y hxy
    have h := ((H x _).mp hxy).symm.trans ((H y _).mp rfl)
    exact (equivariantChowEval X j hX c).injective (bq.1 (eq_of_heq h))
  · intro z
    obtain ⟨y, hy⟩ := exists_heq_of_surjective _ bq.2 hdeg
      (rationalChowFlatPullback hV hM _ hp c.pair.dimension dp _
        (equivariantChowEval (X.restrictGroup b) j hZ a z))
    obtain ⟨x, rfl⟩ := (equivariantChowEval X j hX c).surjective y
    exact ⟨x, (H x z).mpr hy⟩

end HodgeAtoms
