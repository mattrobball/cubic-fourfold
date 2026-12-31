module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal

/-!
# Finite support of the orders along divisors

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`divisorialOrder_finite_support` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a field `K`, a stack `X` over `K`, an integer `k`, an integral closed substack `W` of `X`
of dimension `k + 1` and a normalization datum `N` of `W` with source `S`, every
`g : Additive (κ(W)ˣ)` has finite support: the set of integral closed substacks `D` of `S` of
dimension `k` (integer dimensions read in `WithBot ℕ∞`: the natural value for nonnegative integers,
`⊥` for negative ones) with `ord_D(g) ≠ 0` is finite. -/
@[blueprint "def.stack_layer.users.dm_stacks.divisorial_order_finite_support"]
theorem divisorialOrder_finite_support (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (g : Additive (substackFunctionField X W)ˣ) :
    Set.Finite {D : IntegralClosedSubstack N.source |
      ∃ hD : D.dimension = (if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥),
        divisorialOrder K X W k hW N D hD g ≠ 0} := by
  classical
  by_cases hk : 0 ≤ k
  · obtain ⟨U0, p0, hEt0, hSurj0, hNo0⟩ :=
      divisorialOrderFiniteSupport_child1 K X W N
    obtain ⟨n, V, hI, hA, hNo, hh⟩ :=
      divisorialOrderFiniteSupport_child2 K X W k hW N g U0 p0 hEt0 hSurj0 hNo0
    obtain ⟨h, ψ, hψinj, hψeq⟩ := hh
    haveI : ∀ j, IsIntegral (V j) := hI
    haveI : ∀ j, IsNoetherian (V j) := hNo
    haveI : ∀ j, IsAffine (V j) := hA
    -- Finite scheme supports.
    have hfin : ∀ j, (Function.support fun x :
        TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j) =>
        TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt x (h j)).Finite := by
      intro j
      haveI : IsIntegral (V j) := hI j
      haveI : IsNoetherian (V j) := hNo j
      haveI : IsAffine (V j) := hA j
      exact TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finite_support_orderAt (h j)
    -- The sigma finite set as a finite union of the piece supports.
    have hfinSigma : Set.Finite (⋃ j : Fin n,
        (fun x : TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j) =>
          (⟨j, x⟩ : Σ j : Fin n, TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j))) ''
          {x : TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j) |
            TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt x (h j) ≠ 0}) := by
      apply Set.finite_iUnion
      intro j
      have hfib : Set.Finite {x : TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j) |
          TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt x (h j) ≠ 0} := by
        simpa [Function.support] using hfin j
      exact hfib.image _
    -- The support subtype injects into the finite sigma set.
    have hsupportFinite : Set.Finite {D : {D : IntegralClosedSubstack N.source //
          D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥} |
          divisorialOrder K X W k hW N D.1 D.2 g ≠ 0} := by
      let s : Set {D : IntegralClosedSubstack N.source //
          D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥} :=
        {D | divisorialOrder K X W k hW N D.1 D.2 g ≠ 0}
      have himage : Set.MapsTo ψ s (⋃ j : Fin n,
          (fun x : TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j) =>
            (⟨j, x⟩ : Σ j : Fin n, TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j))) ''
            {x : TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j) |
              TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt x (h j) ≠ 0}) := by
        intro D hD
        have heq : divisorialOrder K X W k hW N D.1 D.2 g =
            TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt (ψ D).2 (h (ψ D).1) :=
          hψeq D
        have hne : TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt
            (ψ D).2 (h (ψ D).1) ≠ 0 := by
          rw [← heq]
          exact hD
        apply Set.mem_iUnion.mpr
        exact ⟨(ψ D).1, ⟨(ψ D).2, hne, rfl⟩⟩
      exact Set.Finite.of_injOn himage (Set.injOn_of_injective hψinj) hfinSigma
    -- Transfer back to the base set.
    have hbase : {D : IntegralClosedSubstack N.source |
          ∃ hD : D.dimension = (if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥),
            divisorialOrder K X W k hW N D hD g ≠ 0} =
        Subtype.val '' {D : {D : IntegralClosedSubstack N.source //
          D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥} |
          divisorialOrder K X W k hW N D.1 D.2 g ≠ 0} := by
      ext D
      constructor
      · rintro ⟨hD, hne⟩
        exact ⟨⟨D, hD⟩, hne, rfl⟩
      · rintro ⟨⟨D, hD⟩, hne, rfl⟩
        exact ⟨hD, hne⟩
    rw [hbase]
    exact hsupportFinite.image Subtype.val
  · have hempty : {D : IntegralClosedSubstack N.source |
        ∃ hD : D.dimension = (if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥),
          divisorialOrder K X W k hW N D hD g ≠ 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro D ⟨hD, -⟩
      have hk' : 0 ≤ k :=
        (integerDimensionIndex X N.source W D k hW hD).1
      exact absurd hk' hk
    rw [hempty]
    exact Set.finite_empty

end HodgeAtoms.Stack.IntegralSubstack
