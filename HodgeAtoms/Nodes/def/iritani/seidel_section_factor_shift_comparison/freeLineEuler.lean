module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_free_line
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.bicharacter_euler
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.eulerFactorComparison
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The degree-zero Chern class term of the singular Chern character of any constant-rank
finite locally free sheaf is one. -/
theorem algebraicBundleSingularChernCharacter_zero_term_eq_one
    (Y : Over S) (r : ℕ) (E : FiniteLocallyFreeSheaf.FixedRank Y.left r) :
    DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 0
        ((algebraicBundleSingularChernCharacter Y r E ℂ).1 0) = 1 := by
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Y r E
  let V := topologicalVectorBundleOnPoints Y r E a
  have heq := algebraicBundleSingularChernCharacter_eq Y r E a ℂ
  have hfst : (algebraicBundleSingularChernCharacter Y r E ℂ).1 0 =
      (singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) V.Fiber ℂ).1 0 :=
    congrFun (congrArg Prod.fst heq) 0
  rw [hfst]
  have hf := singularChernCharacter_fst_of_le (ComplexPoint Y) (Fin r → ℂ)
    V.Fiber ℂ (0 : Fin (Module.finrank ℂ (Fin r → ℂ) + 1))
  have hs : masterNormalChernClass (ComplexPoint Y) (Fin r → ℂ) V.Fiber ℂ
      (0 : Fin (Module.finrank ℂ (Fin r → ℂ) + 1)) = 1 :=
    (masterNormalChernClass_spec (ComplexPoint Y) (Fin r → ℂ) V.Fiber ℂ).1
  simp only [Fin.val_zero, Nat.mul_zero] at hf
  exact hf.trans hs

/-- For a finite locally free sheaf on a nonempty scheme which is isomorphic to the free sheaf
on `PUnit`, the first Chern class term of the singular Chern character vanishes. -/
theorem algebraicBundleSingularChernCharacter_free_punit_c1_zero
    (Y : Over S) [Nonempty Y.left] (r : ℕ) (E : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (e : E.obj.obj ≅ SheafOfModules.free (R := Y.left.ringCatSheaf) PUnit) :
    DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * 1)
        ((algebraicBundleSingularChernCharacter Y r E ℂ).1 1) = 0 := by
  classical
  have hrank : r = 1 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty Y.left)
    have hri := congrArg (fun lc : LocallyConstant Y.left ℕ => lc x)
      (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := E.obj)
        (F := FiniteLocallyFreeSheaf.free Y.left PUnit) e)
    rw [E.rank_apply x, FiniteLocallyFreeSheaf.rank_free_apply PUnit x] at hri
    simpa using hri
  subst r
  have hzero := algebraicBundleSingularChernCharacter_free_punit_zero Y 1 E e 1 one_ne_zero
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Y 1 E
  rw [algebraicBundleSingularChernCharacter_eq Y 1 E a ℂ] at hzero ⊢
  let V := topologicalVectorBundleOnPoints Y 1 E a
  obtain ⟨φ, hx, hch⟩ := singularChernCharacter_snd (ComplexPoint Y) (Fin 1 → ℂ) V.Fiber ℂ
  have h := hch 1
  rw [hzero, map_zero] at h
  have hpoly : ∀ (n : ℕ) (hn : n = 1),
      TauCeti.chernCharacterPolynomial n 1 = MvPolynomial.X (⟨0, by omega⟩ : Fin n) := by
    intro n hn
    subst n
    exact TauCeti.chernCharacterPolynomial_one_right 0
  rw [hpoly _ (Module.finrank_fin_fun ℂ), MvPolynomial.map_X, hx] at h
  exact h.symm

/-- The weight `-1` Euler unit of a line bundle isomorphic to the free line bundle on a smooth
projective complex variety is `-λ + b z`. -/
theorem seidelBundleEulerUnit_of_iso_free_punit
    (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (e : V.obj ≅ SheafOfModules.free (R := F.scheme.ringCatSheaf) PUnit)
    (b : ℤ) (hχ : (-1 : ℤ) ≠ 0 ∨ b ≠ 0) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    (seidelBundleEulerUnit F V (-1) b hχ).val.val =
      -(localizedLambda (ComplexPoint F.over)) +
        (b : ℂ) • localizedZ (ComplexPoint F.over) := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  classical
  let H : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let r : ℕ := V.rank (genericPoint F.scheme)
  have hr : r = 1 := by
    have hlc := FiniteLocallyFreeSheaf.rank_eq_of_iso (E := V)
      (F := FiniteLocallyFreeSheaf.free F.scheme PUnit) e
    have hpt := congrArg (fun lc : LocallyConstant F.scheme ℕ => lc (genericPoint F.scheme)) hlc
    rw [FiniteLocallyFreeSheaf.rank_free_apply PUnit] at hpt
    simpa [r] using hpt
  let E : FiniteLocallyFreeSheaf.FixedRank F.scheme r :=
    ⟨V, isConstantRank_rank_genericPoint V⟩
  let c : ℕ → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ := fun i =>
    DirectSum.of H (2 * i) ((algebraicBundleSingularChernCharacter F.over r E ℂ).1 i)
  have hc0 : c 0 = 1 :=
    algebraicBundleSingularChernCharacter_zero_term_eq_one F.over r E
  have hc1 : c 1 = 0 := by
    exact algebraicBundleSingularChernCharacter_free_punit_c1_zero F.over r E e
  rw [seidelBundleEulerUnit_neg_one_eq_masterNormalFactorZNeg F V b hχ,
    (embedOrdinaryToLocalized_spec).2.1]
  let P := -localizedLambda (ComplexPoint F.over) + (b : ℂ) • localizedZ (ComplexPoint F.over)
  change (∑ i : Fin (r + 1), embedOrdinaryToLocalized (ComplexPoint F.over) (c i.val) *
    P ^ (r - i.val)) = P
  rw [hr, Fin.sum_univ_two]
  change embedOrdinaryToLocalized (ComplexPoint F.over) (c 0) * P ^ 1 +
    embedOrdinaryToLocalized (ComplexPoint F.over) (c 1) * P ^ 0 = P
  rw [hc0, hc1, map_zero, map_one, pow_one, one_mul, zero_mul, add_zero]

end HodgeAtoms

end
