module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_formula
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_twisting
import all HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u
variable {K : Type u} [Field K] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme K (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Evaluate an ordered word of cotangent caps on a homogeneous equivariant cycle
at one approximation stable through the final dimension. -/
theorem bigJFixed_descendant_word {Idx : Type*}
    (X : AffineEquivariantDMStack K r)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (L : Idx → StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (hL : ∀ i x, ∀ t : x.base, ((L i).pullback x).rank t = 1)
    {v : ℤ} (a : EdidinGrahamStablePair (K := K) r v X.toStackOver.chowDimension) :
    let q := stackActionQuotientForget Tgrp X.stack X.action
    let M := a.mixed q
    let N := fun i => stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback (a.toQuotient q).left (L i))
    ∀ [_inv : ∀ i, TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf M.X.toSchPseudofunctor) (N i)],
    let c := fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
      equivariantOperationalChowClass_mem_ring X (1 : ℤ)
        (equivariantChowChernClass X (L i) 1)⟩ : equivariantOperationalChowRing X)
    let step := fun (z : Σ l : ℤ, rationalChowGroup M.X l) i =>
      (⟨z.1 - 1, firstChernChowOperation M ((X.comparisons v).mixedDM a) (N i) z.1 z.2⟩ :
        Σ l : ℤ, rationalChowGroup M.X l)
    let E := fun (j : ℤ) (hj : X.toStackOver.chowDimension - j < (a.codim : ℤ)) =>
      equivariantChowEval X j hX ⟨a.codim, hj, a.pair, a.classifying, a.classifies⟩
    ∀ (p : List Idx) (j t : ℤ) (hj : X.toStackOver.chowDimension - j < (a.codim : ℤ))
      (ht : X.toStackOver.chowDimension - t < (a.codim : ℤ)), j - p.length = t →
      ∀ y : EquivariantChowGroup X j, ∃ z : EquivariantChowGroup X t,
        equivariantOpCap X (p.reverse.map c).prod (inc[X, j] y) = inc[X, t] z ∧
        p.foldl step ⟨j + a.pair.dimension - r, E j hj y⟩ =
          ⟨t + a.pair.dimension - r, E t ht z⟩ := by
  intro q M N inv c step E p
  induction p with
  | nil =>
    intro j t hj ht e y
    simp only [List.length_nil, Nat.cast_zero, sub_zero] at e
    subst t
    refine ⟨y, ?_, rfl⟩
    rw [List.reverse_nil, List.map_nil, List.prod_nil, map_one]
    rfl
  | cons i p ih =>
    intro j t hj ht e y
    rw [List.length_cons, Nat.cast_succ] at e
    have hs : X.toStackOver.chowDimension - (j - 1) < (a.codim : ℤ) := by omega
    let b : EdidinGrahamStablePair (K := K) r j X.toStackOver.chowDimension :=
      ⟨a.codim, hj, a.pair, a.classifying, a.classifies⟩
    let w := firstChernChowOperation M ((X.comparisons v).mixedDM a) (N i)
      (j + a.pair.dimension - r) (E j hj y)
    have he : j + a.pair.dimension - r - 1 = j - 1 + a.pair.dimension - r := by omega
    let y' := (E (j - 1) hs).symm (rationalChowReindex (X := M.X) he w)
    have hi : equivariantOpCap X (c i) (inc[X, j] y) = inc[X, j - 1] y' := by
      have h := equivariantOpCap_chernClass_iterate X (L i) (hL i) j hX b (inst := inv i) 1 hs y
      rw [pow_one] at h
      let lift := fun u => inc[X, j - 1]
        ((E (j - 1) hs).symm (rationalChowReindex (X := M.X) he u))
      exact h.trans (congrArg lift (firstChernChowOperationIter_one_lof M
        ((X.comparisons v).mixedDM a) (N i) (j + a.pair.dimension - r) (E j hj y)))
    obtain ⟨z, hz, hfold⟩ := ih (j - 1) t hs ht (by omega) y'
    refine ⟨z, ?_, ?_⟩
    · rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, map_mul]
      change equivariantOpCap X (p.reverse.map c).prod
        (equivariantOpCap X (c i) (inc[X, j] y)) = _
      rw [hi]
      exact hz
    · rw [List.foldl_cons, ← hfold]
      apply congrArg (p.foldl step)
      apply Sigma.ext he
      change HEq w (E (j - 1) hs y')
      exact (rationalChowReindex_heq he w).symm.trans
        ((E (j - 1) hs).apply_symm_apply (rationalChowReindex he w)).symm.heq

end HodgeAtoms
