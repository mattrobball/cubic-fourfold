module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_clear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_mixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clear_one
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_formula
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_coefficient
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.chern

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_word
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u
variable {k : Type u} [Field k]
local notation "CH" X:max => (equivariantChowTotalModule X : Type _)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))

local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- A cleared decomposition survives the ordered descendant insertions,
with unchanged exponent and explicit unlocalized representatives. -/
theorem bigJFixed_capped_decomposition {C : Type*} [Fintype C]
    (X : AffineEquivariantDMStack k 1) (F : C → AffineEquivariantDMStack k 1)
    (i : ∀ c, (F c).action.action ⟶ X.action.action)
    (hi : ∀ c, IsProperMorphismDMStacks (F c).isDM X.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1)))
        (F c).stack (F c).action X.stack X.action (i c)))
    (v : CH X) (x : ∀ c, LocalizedEquivariantChow (F c))
    (y : ∀ c, CH (F c)) (e : ℕ) (g : EquivariantChowCoefficients.{u} 1)
    (hy : ∀ c, algebraMap _ (Localization (equivariantChowDenominators.{u} 1)) (g ^ e) • x c =
      LocalizedEquivariantChow.tmul (F c) 1 (y c))
    (h : (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ e) v =
      ∑ c, equivariantChowTotalMap (F c) X id
        (equivariantChowPushforward (F c) X (i c) (hi c)) (y c))
    {n : ℕ} (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (m : Fin n → ℕ) :
    let p := (List.ofFn fun j => List.replicate (m j) j).flatten
    let ch := fun j => (⟨(equivariantChowChernClass X (L j) 1).val,
      Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
        (SetLike.mem_coe.mpr (equivariantChowChernClass X (L j) 1).property))⟩ :
          equivariantOperationalChowRing X)
    let α := (p.reverse.map ch).prod
    let cap := fun c j => localizedEquivariantChernCap (F c) (stackFiniteLocallyFree_pullback
      (stackActionQuotientMap Tgrp (F c).stack X.stack (F c).action X.action (i c)).left (L j)) 1
    let z := fun c => equivariantOpCap (F c) (equivariantOpPullback (i c) α) (y c)
    (∀ c, algebraMap _ (Localization (equivariantChowDenominators.{u} 1)) (g ^ e) •
      (((List.ofFn fun j => cap c j ^ m j).reverse.prod) (x c)) =
      LocalizedEquivariantChow.tmul (F c) 1 (z c)) ∧
    (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ e) (equivariantOpCap X α v) =
      ∑ c, equivariantChowTotalMap (F c) X id
        (equivariantChowPushforward (F c) X (i c) (hi c)) (z c) := by
  intro p ch α cap z
  refine ⟨fun c => bigJFixed_pullback_word X (F c) (i c) L m _ (x c) (y c) (hy c), ?_⟩
  have comm : Commute (equivariantOpCap X α)
      (equivariantOpCap X (equivariantChowCoefficientMap X g)) :=
    LinearMap.ext (equivariantOpCap_commute_coefficient X α g)
  have eq := DFunLike.congr_fun (comm.pow_right e).eq v
  simp only [mul_apply_eq_comp] at eq
  rw [← eq, h, map_sum]
  exact Finset.sum_congr rfl fun c _ => equivariantChowProperCap (F c) X (i c) (hi c) α (y c)

end HodgeAtoms
