module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
public import Mathlib.Algebra.DirectSum.Module
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.closed_multiple
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `φ : A ⟶ B` be a map of rank-one modules on `P`, vanishing only inside a closed substack
`T` that is the image of a proper `ι : P' ⟶ P`. If the preimage under `ι` of the integral `Z`
lies in an integral `Z'` of one dimension less, then `c₁(B)` and `c₁(A)` differ on `[Z]` by a
multiple of the pushforward of `[Z']`. -/
theorem firstChernChowOperation_sub_eq_smul_pushforward {K : Type u} [Field K]
    {P' P : StackOver (Spec (CommRingCat.of K))}
    (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (ι : StackOver.Hom P' P) (hι : IsProperMorphismDMStacks hP' hP ι)
    {A B : StackFiniteLocallyFreeModule P.X}
    (hA : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = 1)
    (hB : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    [iA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale A)]
    [iB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (φ : A.carrier ⟶ B.carrier) (T : ClosedSubstack P.X)
    (hT : ∀ (F : Type u) [Field F]
      (x : P.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
      stackFiniteLocallyFree_pullbackHom φ ⟨Spec (CommRingCat.of F), x⟩ = 0 →
        T.objects.prop ⟨op (Spec (CommRingCat.of F))⟩ x)
    (e : StackOver.Hom P' (T.toStackOver P)) (he : e.left.IsFiberwiseEquiv)
    (heι : e.left ≫ (T.inclusionOver P).left = ι.left)
    (m : ℤ) (Z : {W : IntegralClosedSubstack P //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
    (Z' : {W : IntegralClosedSubstack P' //
      W.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1})
    (hZ : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P'.X.toSchPseudofunctor.obj S),
      Z.1.W.objects.prop S ((ι.left.app S).toFunctor.obj x) → Z'.1.W.objects.prop S x) :
    ∃ c : ℚ,
      firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale B) m
          ((rationalChowQuotientComparison P hP m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single Z 1))) -
        firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) m
          ((rationalChowQuotientComparison P hP m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single Z 1))) =
        c • chowProperPushforward K (m - 1) hP' hP ι hι
          ((rationalChowQuotientComparison P' hP' (m - 1)).exists.choose
            (Submodule.Quotient.mk (Finsupp.single Z' 1))) := by
  obtain ⟨z, hz, hdiff⟩ := firstChernChowOperation_sub_on_integral P hP hA hB φ T hT m Z
  have hmul : ∃ c : ℚ, z = cyclePushforward hP' hP ι hι (m - 1) (Finsupp.single Z' c) := by
    clear hdiff
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨V, hV, rfl⟩ := hx
      have hVT := hV T (Set.mem_insert _ _)
      have hVZ := hV Z.1.W (Set.mem_insert_of_mem _ rfl)
      exact single_eq_cyclePushforward_of_le hP' hP ι hι T e he heι (m - 1) V hVT Z'
        fun S x hx => hZ S x (hVZ S _ hx)
    | zero => exact ⟨0, by rw [Finsupp.single_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [Finsupp.single_add, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨r * a, by rw [← smul_eq_mul, ← Finsupp.smul_single, map_smul]⟩
  obtain ⟨c, rfl⟩ := hmul
  refine ⟨c, hdiff.trans ?_⟩
  rw [chowProperPushforward_cycleClass, ← Finsupp.smul_single_one Z' c, map_smul,
    Submodule.Quotient.mk_smul, map_smul]

/-- The same difference formula in the total Chow group, where the dimension of `Z'` is any
integer equal to one less than the dimension of `Z`. -/
theorem firstChernChowOperation_sub_lof {K : Type u} [Field K]
    {P' P : StackOver (Spec (CommRingCat.of K))}
    (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (ι : StackOver.Hom P' P) (hι : IsProperMorphismDMStacks hP' hP ι)
    {A B : StackFiniteLocallyFreeModule P.X}
    (hA : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = 1)
    (hB : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    [iA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale A)]
    [iB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (φ : A.carrier ⟶ B.carrier) (T : ClosedSubstack P.X)
    (hT : ∀ (F : Type u) [Field F]
      (x : P.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
      stackFiniteLocallyFree_pullbackHom φ ⟨Spec (CommRingCat.of F), x⟩ = 0 →
        T.objects.prop ⟨op (Spec (CommRingCat.of F))⟩ x)
    (e : StackOver.Hom P' (T.toStackOver P)) (he : e.left.IsFiberwiseEquiv)
    (heι : e.left ≫ (T.inclusionOver P).left = ι.left)
    (m k : ℤ) (hk : k = m - 1) (Z : {W : IntegralClosedSubstack P //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
    (Z' : {W : IntegralClosedSubstack P' //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hZ : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P'.X.toSchPseudofunctor.obj S),
      Z.1.W.objects.prop S ((ι.left.app S).toFunctor.obj x) → Z'.1.W.objects.prop S x) :
    ∃ c : ℚ,
      DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (m - 1)
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale B) m
            ((rationalChowQuotientComparison P hP m).exists.choose
              (Submodule.Quotient.mk (Finsupp.single Z 1)))) -
        DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (m - 1)
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) m
            ((rationalChowQuotientComparison P hP m).exists.choose
              (Submodule.Quotient.mk (Finsupp.single Z 1)))) =
        c • DirectSum.lof ℚ ℤ (rationalChowGroup P.X) k (chowProperPushforward K k hP' hP ι hι
          ((rationalChowQuotientComparison P' hP' k).exists.choose
            (Submodule.Quotient.mk (Finsupp.single Z' 1)))) := by
  subst hk
  obtain ⟨c, hc⟩ := firstChernChowOperation_sub_eq_smul_pushforward hP' hP ι hι hA hB φ T hT e he
    heι m Z Z' hZ
  exact ⟨c, by rw [← map_sub, hc, map_smul]⟩

end HodgeAtoms.Stack
