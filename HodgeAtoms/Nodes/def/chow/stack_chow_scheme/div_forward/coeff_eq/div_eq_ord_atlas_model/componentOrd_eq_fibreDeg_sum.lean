module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.finsum_eq_fibreDeg_sum
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum_branch_eq_nfc_finsum_normalization_fibre

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

set_option linter.style.haveILetI false in
/-- Assembly of the normalization computation: given integral schemes `T` over
the components through `z` with an attachment of their points over `z` to
divisors of the normalization source, the per-component order formula and the
fibre-degree identity, the sum over the components of the scheme orders is the
sum over the support of the principal divisor of the finite point fibre degrees
times the divisorial orders. This is the reindexing of the double sum by the
fibres of the attachment map. -/
theorem componentOrd_eq_sum_fibreDeg_divisorialOrder {K F : Type u} [Field K] [Field F]
    (Y : StackOver (Spec (CommRingCat.of K))) (k : ℤ) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) (f' : (substackFunctionField Y W)ˣ)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.X)
    {ζ : StackPoints Y.X} {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) Y.X)
    [IsLocallyNoetherian (reducedClosedSubscheme (ordAtlasSupport ζ p))]
    (z : reducedClosedSubscheme (ordAtlasSupport ζ p)) :
    let V := reducedClosedSubscheme (ordAtlasSupport ζ p)
    ∀ (v : ∀ i : {q : Σ y : V, cycleComponent V y //
        closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
        (cycleComponent V i.val.1).functionField)
      (T : ∀ i : {q : Σ y : V, cycleComponent V y //
          closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
        Scheme.{u})
      (g : ∀ i : {q : Σ y : V, cycleComponent V y //
          closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
        T i ⟶ cycleComponent V i.val.1)
      (attach : ∀ i : {q : Σ y : V, cycleComponent V y //
          closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
        {t : T i // g i t = i.val.2} →
        {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (_hfinI : Finite {q : Σ y : V, cycleComponent V y //
          closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z})
      (_hfinT : ∀ i, Finite {t : T i // g i t = i.val.2})
      (hform : ∀ i : {q : Σ y : V, cycleComponent V y //
          closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
        @Scheme.ord (cycleComponent V i.val.1) _ _ (v i) i.val.2 =
        ∑ᶠ t : {t : T i // g i t = i.val.2}, ((g i).residueDegree t.val : ℤ) *
          divisorialOrder K Y W k hW ν (attach i t).1
            (by rw [if_pos (attach i t).2.2]; exact (attach i t).2.1) (Additive.ofMul f'))
      (hfibre : ∀ D : {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        (finitePointFiberDegree
          ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp
            ((ν.nu ≫ ClosedSubstack.inclusionOver Y W.W :
              ν.source.toOver ⟶ Y.toOver).left)) r : ℤ) =
        ∑ᶠ q : {q : Σ i : {q : Σ y : V, cycleComponent V y //
            closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
          {t : T i // g i t = i.val.2} // attach q.1 q.2 = D},
          ((g q.val.1).residueDegree q.val.2.val : ℤ))
      (hord0 : ∀ D : {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        D ∉ (principalDivisor K Y k W hW ν f').support →
        divisorialOrder K Y W k hW ν D.1 (by rw [if_pos D.2.2]; exact D.2.1) (Additive.ofMul f') = 0),
    (∑ᶠ i : {q : Σ y : V, cycleComponent V y //
        closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
      @Scheme.ord (cycleComponent V i.val.1) _ _ (v i) i.val.2) =
    ∑ D ∈ (principalDivisor K Y k W hW ν f').support,
      (finitePointFiberDegree
        ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp
          ((ν.nu ≫ ClosedSubstack.inclusionOver Y W.W :
            ν.source.toOver ⟶ Y.toOver).left)) r : ℤ) *
      divisorialOrder K Y W k hW ν D.1 (by rw [if_pos D.2.2]; exact D.2.1) (Additive.ofMul f') := by
  intro V v T g attach hfinI hfinT hform hfibre hord0
  haveI : Finite {q : Σ y : reducedClosedSubscheme (ordAtlasSupport ζ p),
      cycleComponent (reducedClosedSubscheme (ordAtlasSupport ζ p)) y //
      closure {q.1} ∈ irreducibleComponents (reducedClosedSubscheme (ordAtlasSupport ζ p)) ∧
      cycleComponentι (reducedClosedSubscheme (ordAtlasSupport ζ p)) q.1 q.2 = z} := hfinI
  have key := @finsum_eq_sum_fibreDeg _ _ (fun i => {t : T i // g i t = i.val.2}) hfinT {D : IntegralClosedSubstack ν.source // D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} attach
    (fun D : {D : IntegralClosedSubstack ν.source // D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} => divisorialOrder K Y W k hW ν D.1 (by rw [if_pos D.2.2]; exact D.2.1)
      (Additive.ofMul f'))
    (fun i t => ((g i).residueDegree t.val : ℤ))
    (fun D : {D : IntegralClosedSubstack ν.source // D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} => (finitePointFiberDegree
      ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp
        ((ν.nu ≫ ClosedSubstack.inclusionOver Y W.W :
          ν.source.toOver ⟶ Y.toOver).left)) r : ℤ))
    (principalDivisor K Y k W hW ν f').support hord0 hfibre
    (fun i => @Scheme.ord (cycleComponent V i.val.1) _ _ (v i) i.val.2) hform
  exact key

end HodgeAtoms.Stack
