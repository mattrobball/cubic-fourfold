module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_test
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_cap_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import Mathlib.Algebra.Algebra.Prod
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

set_option backward.isDefEq.respectTransparency false

/-- An arm may use its own isogeny. Ordinary Chern caps act diagonally,
and scalar pairs are allowed whenever their two character substitutions agree. -/
theorem bigJFixed_match_relabel (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (c e : Λ →+* Laur)
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) desc) :
    let X := trivialEquivariantDMStack G hG 1
    let lift := fun n (x : rationalChowGroup (Base(G)).X n) =>
      localizedHomogeneousChowClass X n (trivialEquivariantChowLift 1 G hG hd n x)
    let z := localizedTrivialActionBettiCycleClass 1 G hG hproper π hc
    ∃ U : Subring (Cap(X) × Cap(X)),
      (∀ a b, c a = e b → (algebraMap Λ (Cap(X)) a, algebraMap Λ (Cap(X)) b) ∈ U) ∧
      (∀ (E : StackFiniteLocallyFreeModule (Base(G)).X) (k : ℕ),
        let t := localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback
          (trivialActionQuotientProjection T' G desc hd).left E) k
        (t, t) ∈ U) ∧
      ∀ a ∈ U, ∀ n x, z c (a.1 (lift n x)) = z e (a.2 (lift n x)) := by
  intro X lift z
  let agrees := fun (t u : Cap(X)) => ∀ n x, z c (t (lift n x)) = z e (u (lift n x))
  let U : Subring (Cap(X) × Cap(X)) :=
    { carrier := {a | ∀ t u, agrees t u → agrees (t * a.1) (u * a.2)}
      one_mem' := fun t u h => by simpa using h
      zero_mem' := by
        intro t u _ n x
        simp
      neg_mem' := by
        intro a ha t u h n x
        change z c (t (-(a.1 (lift n x)))) = z e (u (-(a.2 (lift n x))))
        rw [map_neg, map_neg, map_neg, map_neg]
        exact congrArg Neg.neg (ha t u h n x)
      add_mem' := by
        intro a b ha hb t u h n x
        change z c (t (a.1 (lift n x) + b.1 (lift n x))) =
          z e (u (a.2 (lift n x) + b.2 (lift n x)))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) (ha t u h n x) (hb t u h n x)
      mul_mem' := by
        intro a b ha hb t u h
        exact hb _ _ (ha t u h) }
  refine ⟨U, ?_, ?_, ?_⟩
  · intro a b eq t u h n x
    change z c (t (a • lift n x)) = z e (u (b • lift n x))
    rw [map_smul t, map_smul u]
    exact (localizedTrivialActionBettiCycleClass_smul 1 G hG hproper π hc c a _).trans
      ((congrArg₂ (· • ·) eq (h n x)).trans
        (localizedTrivialActionBettiCycleClass_smul 1 G hG hproper π hc e b _).symm)
  · intro E k op t u h n x
    let F : SmoothProjectiveComplexVariety :=
      { scheme := S, structureMap := 𝟙 S, projective := complexSpecIdentity_isProjective }
    have H := bigJFixed_euler_cap_lift F (Wt := {0})
      (fun _ => FiniteLocallyFreeSheaf.free F.scheme Unit) G hG desc hd
      (fun _ => E) ⟨0, by simp⟩ k desc hd n x
    change z c (t (op (lift n x))) = z e (u (op (lift n x)))
    have hcap : ∃ y : rationalChowGroup (Base(G)).X (n-k), op (lift n x) = lift _ y := by
      refine ⟨(Classical.choose (equivariantChernOperations_compatible (K := ℂ))) _ hG E k n x, ?_⟩
      dsimp only [op]
      rw [localizedEquivariantChernCap_eq]
      refine Eq.trans ?_ H
      refine congrArg (fun w => localizedEquivariantChowCap X w (lift n x)) ?_
      apply Subtype.ext
      exact (equivariantChowHomogeneousOperation_coe _ _ _).symm
    obtain ⟨y, hy⟩ := hcap
    rw [hy, h]
  · intro a ha n x
    have hh : agrees 1 1 := by
      intro i y
      by_cases hi : i < 0
      · let _ := rationalChowGroup_subsingleton_of_neg (Base(G)).X i hi
        rw [Subsingleton.elim y 0]
        have hz : lift i 0 = 0 := by
          unfold lift
          rw [localizedHomogeneousChowClass_eq, map_zero (trivialEquivariantChowLift 1 G hG hd i),
            map_zero, LocalizedEquivariantChow.tmul_zero]
        simp only [hz, map_zero]
      · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
        exact (localizedTrivialActionBettiCycleClass_lift 1 G hG hproper π hc c hd m y).trans
          (localizedTrivialActionBettiCycleClass_lift 1 G hG hproper π hc e hd m y).symm
    exact ha 1 1 hh n x

end HodgeAtoms
