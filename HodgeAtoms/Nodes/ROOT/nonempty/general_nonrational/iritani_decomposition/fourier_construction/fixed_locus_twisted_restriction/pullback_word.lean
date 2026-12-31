module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_power
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- A common scalar clearing the localized cycle still clears it after all
marked cotangent powers. The resulting operational word is the reverse of
the flattened list from the geometric stage, including repeated marks. -/
theorem bigJFixed_pullback_word
    (X F : AffineEquivariantDMStack k r)
    (f : F.action.action ⟶ X.action.action) {n : ℕ}
    (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (m : Fin n → ℕ) (a : Localization (equivariantChowDenominators.{u} r))
    (x : LocalizedEquivariantChow F) (y : equivariantChowTotalModule F)
    (h : a • x = LocalizedEquivariantChow.tmul F 1 y) :
    let p := (List.ofFn fun i => List.replicate (m i) i).flatten
    let c := fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
      Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
        (SetLike.mem_coe.mpr (equivariantChowChernClass X (L i) 1).property))⟩ :
          equivariantOperationalChowRing X)
    let cap := fun i => localizedEquivariantChernCap F (stackFiniteLocallyFree_pullback
      (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        F.stack X.stack F.action X.action f).left (L i)) 1
    a • (((List.ofFn fun i => cap i ^ m i).reverse.prod) x) =
      LocalizedEquivariantChow.tmul F 1
        (equivariantOpCap F (equivariantOpPullback f (p.reverse.map c).prod) y) := by
  intro p c cap
  unfold p
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  generalize List.finRange n = l
  induction l generalizing x y with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.flatten_nil, List.prod_nil, map_one]
    exact h
  | cons i l ih =>
    simp only [List.map_cons, List.flatten_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, List.reverse_append, List.reverse_replicate, List.map_append,
      List.map_replicate, List.prod_replicate, map_mul]
    exact ih _ _ (bigJFixed_pullback_power X F f (L i) 1 (m i) a x y h)

end HodgeAtoms
