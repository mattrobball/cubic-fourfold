module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_moment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
public import Mathlib.Order.Filter.Finite
public section
open Filter AlgebraicTopology.Singular
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj
namespace HodgeAtoms
set_option cleanup.letToHave false
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- At fixed degree and arity one exponent kills the nilpotent output
for every basis assignment and every word of input descendants. -/
theorem bigJFixed_scalar_tail
    (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {N : ℕ} (b : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (C : Bool → ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin m → Fin N) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (hc : IsBigJFixedPartition Y b C) (m : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom)
    (hs : d ≠ 0 ∨ 3 ≤ m+1) :
    ∀ᶠ j : ℕ in atTop, ∀ (i : Fin (m+1) → Fin N) (k : Fin m → ℕ),
      C true (m+1) d i (Fin.snoc (α := fun _ => ℕ) k j) = 0 := by
  classical
  obtain ⟨g,hg,ht⟩ := (IsBigJFixedPartition_iff Y b C).mp hc m d hs
  suffices H : ∀ᶠ j : ℕ in atTop, ∀ r i (k : Fin m → ℕ),
      g r true i (Fin.snoc (α := fun _ => ℕ) k j) = 0 by
    exact H.mono fun j hj i k => (hg ..).trans (Finset.sum_eq_zero fun r _ => hj r i k)
  apply eventually_all.mpr
  intro r
  obtain ⟨u,R,hR,actS,ha,o,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hb,hχ,summand,hsu,htc⟩ := ht r
  let T₀ := (T')
  let hT : IsSplitTorusOver T₀ := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction u.val.hom.hom Y.over
  let X := stableMapEquivariantChowStack Y T₀ hT (m+1) r.val.2 (𝟙 T₀)
  let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
  let q := fun c => stackActionQuotientMap T₀ (F c).stack X.stack
    (F c).action X.action (I c).equivariant
  let M := fun c l => stackFiniteLocallyFree_pullback (q c).left (L l)
  let cap := fun c l => localizedEquivariantChernCap (F c) (M c l) 1
  suffices H : ∀ᶠ j : ℕ in atTop, ∀ c, IsNilpotent (cap c (Fin.last m)) →
      ∀ i (k : Fin m → ℕ), summand c i (Fin.snoc (α := fun _ => ℕ) k j) = 0 by
    refine H.mono fun j hj i k => (hsu ..).trans (Finset.sum_eq_zero fun c _ => ?_)
    split
    · rename_i h
      exact hj c (of_decide_eq_true h) i k
    · rfl
  apply eventually_all.mpr
  intro c
  by_cases hn : IsNilpotent (cap c (Fin.last m))
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨proper,U,π,hπ,he,hh⟩ := htc c
    refine (eventually_ge_atTop a).mono fun j hj _ i k => ?_
    have hz : cap c (Fin.last m) ^ j = 0 := pow_eq_zero_of_le hj ha
    have zero (A : TopCat.{0}) (p : Polynomial (OrdinaryCohomologyRing A ℂ)) :
        bigJFixed_componentScalar A 0 p = 0 := by
      obtain ⟨P,hP⟩ := bigJFixed_component_linear A p
      rw [← hP, map_zero]
    rw [hh]
    simp only [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.prod_cons, Fin.snoc_castSucc, Fin.snoc_last]
    erw [hz, zero_mul, LinearMap.zero_apply, map_zero, zero]
  · exact Eventually.of_forall fun _ h => (hn h).elim

end HodgeAtoms
