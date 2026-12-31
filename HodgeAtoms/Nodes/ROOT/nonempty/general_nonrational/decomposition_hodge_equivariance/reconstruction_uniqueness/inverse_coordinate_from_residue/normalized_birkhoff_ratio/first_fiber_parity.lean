module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import Mathlib.Data.Finsupp.Single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action

public section

namespace HodgeAtoms

set_option autoImplicit false

/-- The odd degree of the sum of parity-matching exponent vectors, cast to `ZMod 2`,
equals the odd degree of the multiplicity finsupp of their first components, cast to `ZMod 2`. -/
@[blueprint "HodgeAtoms.firstFiber_parity"]
theorem firstFiber_parity
    {K : Type} [LinearOrder K] (p : K → ZMod 2) (l : List (K × (K →₀ ℕ)))
    (h : ∀ x ∈ l, (TauCeti.oddDegree p x.2 : ZMod 2) = p x.1) :
    (TauCeti.oddDegree p (l.map Prod.snd).sum : ZMod 2) =
      (TauCeti.oddDegree p ((l.map Prod.fst : Multiset K).toFinsupp) : ZMod 2) := by
  revert h
  induction l with
  | nil =>
      intro _
      simp only [List.map_nil, List.sum_nil, map_zero, Nat.cast_zero, Multiset.coe_nil]
  | cons x xs ih =>
      intro h
      have hx : (TauCeti.oddDegree p x.2 : ZMod 2) = p x.1 := h x List.mem_cons_self
      have htail : ∀ y ∈ xs, (TauCeti.oddDegree p y.2 : ZMod 2) = p y.1 :=
        fun y hy => h y (List.mem_cons_of_mem x hy)
      have ihh := ih htail
      have hcons : (Multiset.cons x.1 (↑(xs.map Prod.fst) : Multiset K)).toFinsupp =
          Finsupp.single x.1 1 + ((↑(xs.map Prod.fst) : Multiset K).toFinsupp) := by
        rw [show Multiset.cons x.1 (↑(xs.map Prod.fst) : Multiset K)
              = {x.1} + (↑(xs.map Prod.fst) : Multiset K) from by
              rw [← Multiset.cons_zero, Multiset.cons_add, zero_add],
            Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      simp only [List.map_cons, List.sum_cons]
      rw [map_add, Nat.cast_add, hx, ← Multiset.cons_coe, hcons, map_add, Nat.cast_add,
        HodgeAtoms.inverseAction_oddDegree_single, ihh]

end HodgeAtoms

