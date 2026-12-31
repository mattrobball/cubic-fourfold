module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_moment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj
namespace HodgeAtoms
set_option cleanup.letToHave false
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The two finite sums run respectively over numerical fibres and over
components of a stack, which may lie in different universes. -/
theorem bigJFixed_moment_sum {α : Type*} [Fintype α] (f : α → ℕ → LaurentPolynomial ℂ)
    (h : ∀ a, (fun j : ℕ => f a j * LaurentPolynomial.T (-(j : ℤ)-1)) ∈
      bigJFixed_moment_span (LaurentPolynomial ℂ)) :
    (fun j : ℕ => (∑ a, f a j) * LaurentPolynomial.T (-(j : ℤ)-1)) ∈
      bigJFixed_moment_span (LaurentPolynomial ℂ) := by
  have hu := (bigJFixed_moment_span (LaurentPolynomial ℂ)).sum_mem
    (t := Finset.univ) (fun a _ => h a)
  convert hu using 1
  funext j
  rw [Finset.sum_mul, Finset.sum_apply]

/-- The nonnilpotent fixed terms for a single ordered basis insertion
are normalized moments before any Novikov parameters are substituted. -/
theorem bigJFixed_scalar_moments
    (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {N : ℕ} (b : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (C : Bool → ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin m → Fin N) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (hc : IsBigJFixedPartition Y b C) (m : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom)
    (hs : d ≠ 0 ∨ 3 ≤ m+1) (i : Fin (m+1) → Fin N) (k : Fin m → ℕ) :
    (fun j : ℕ => C false (m+1) d i (Fin.snoc (α := fun _ => ℕ) k j) *
      LaurentPolynomial.T (-(j : ℤ)-1)) ∈ bigJFixed_moment_span (LaurentPolynomial ℂ) := by
  classical
  obtain ⟨g,hg,ht⟩ := (IsBigJFixedPartition_iff Y b C).mp hc m d hs
  simp only [hg]
  refine bigJFixed_moment_sum (fun r j => g r false i (Fin.snoc (α := fun _ => ℕ) k j)) ?_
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
  simp only [hsu]
  refine bigJFixed_moment_sum (fun c j => if decide (IsNilpotent (cap c (Fin.last m))) = false then
    summand c i (Fin.snoc (α := fun _ => ℕ) k j) else 0) ?_
  intro c
  by_cases hn : IsNilpotent (cap c (Fin.last m))
  · simp only [hn, decide_true, Bool.true_eq_false, ite_false, zero_mul]
    exact (zero_mem (bigJFixed_moment_span (LaurentPolynomial ℂ)) :
      (0 : ℕ → LaurentPolynomial ℂ) ∈ _)
  simp only [hn, decide_false, ite_true]
  obtain ⟨proper,U,π,hπ,he,hh⟩ := htc c
  have hM := stackFiniteLocallyFree_pullback_rank (q c).left (L (Fin.last m)) 1
    (isStableMapQuotientMarkedLine_rank_one Y T₀ hT (m+1) r.val.2 (𝟙 T₀) _ _ (hL (Fin.last m)))
  let z := (List.ofFn fun j : Fin m => cap c j.castSucc ^ k j).reverse.prod (x c)
  simp only [hh, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.prod_cons, Fin.snoc_castSucc, Fin.snoc_last]
  exact bigJFixed_component_moment X _ c (I c) (M c (Fin.last m))
    hM hn proper π hπ coeff χ hχ z _

end HodgeAtoms
